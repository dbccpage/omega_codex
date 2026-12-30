import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.ArtinRees
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open RamanujanBound Variety Filter
variable {k : Type} [Field k] [IsAlgClosed k] [hp : Fact (ringChar k).Prime] {X : Variety k} [X.Projective]
  {I J : Ideal X.A} {a b m m' : X.A} {n n' e : ℕ} {x y : X.Point} {v : X.Coords k} {S T : Set X.Point} {g g' : X.G} {θ : X.A →+ X.A}

def thick (J : Ideal X.A) (n : ℕ) : Ideal X.A := J.map (X.frobenius (ringChar k) n).ring

instance [X.Homog J] : X.Homog (thick J n) := inferInstanceAs (X.Homog (J.map _))

theorem thick_le : thick J n ≤ I ↔ ∀ a ∈ J, a ^ ringChar k ^ n ∈ I := Ideal.map_le_iff_le_comap
theorem pow_mem_thick (h : a ∈ J) (n) : a ^ ringChar k ^ n ∈ thick J n := thick_le.1 le_rfl a h
@[simp] theorem thick_zero : thick J 0 = J := by simp [thick]
theorem thick_mono (h : I ≤ J) : thick I n ≤ thick J n := Ideal.map_mono h
theorem zeros_thick : X.zeros (thick J n) = X.zeros J := zeros_map_frobenius ..
theorem thick_le_pow : thick J n ≤ J ^ n := (map_frobenius_le ..).trans (Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le)

theorem thick_anti (l : n ≤ n') : thick J n' ≤ thick J n :=
  thick_le.2 fun _ h => Ideal.pow_mem_of_pow_mem _ (pow_mem_thick h n) (Nat.pow_le_pow_right hp.out.pos l)

theorem exists_pow_le_thick (J : Ideal X.A) (n) : ∃ N, J ^ N ≤ thick J n :=
  Ideal.exists_pow_le_of_le_radical_of_fg (le_radical_map_frobenius ..) J.fg_of_isNoetherianRing

theorem exists_mul_eq_pow (a : X.A) (n : ℕ) : ∃ c, c * a = a ^ ringChar k ^ n := ⟨_, pow_sub_one_mul (pow_ne_zero _ hp.out.ne_zero) a⟩

abbrev error (v : X.Coords k) (n : ℕ) : Ideal X.A := thick (RingHom.ker v.eval) n

theorem thick_le_error [X.Homog J] (h : v.pt ∈ X.zeros J) : thick J n ≤ error v n := thick_mono (v.mem_zeros.1 h)

theorem exists_inverse (h : v.eval a ≠ 0) (n) : ∃ c, c * a - 1 ∈ error v n := by
  obtain ⟨c, e⟩ := exists_mul_eq_pow (algebraMap k _ (v.eval a)⁻¹ * a) n
  refine ⟨c * algebraMap k _ (v.eval a)⁻¹, ?_⟩
  have := Ideal.mem_map_of_mem (X.frobenius (ringChar k) n).ring (show algebraMap k _ (v.eval a)⁻¹ * a - 1 ∈ RingHom.ker v.eval by simp [h])
  rwa [map_sub, map_one, frobenius_ring, ← e, ← mul_assoc] at this

theorem error_cancel (h : v.eval a ≠ 0) (z : a * m ∈ error v n) : m ∈ error v n := by
  obtain ⟨c, e⟩ := exists_inverse h n
  convert sub_mem (Ideal.mul_mem_left _ c z) (Ideal.mul_mem_left _ m e) using 1; ring

theorem error_of_near [X.Homog J] (z : v.pt ∈ X.zeros J) (h : m ∈ v.pt.near (thick J n)) : m ∈ error v n :=
  have ⟨s, ne, e⟩ := h; error_cancel ((v.mem_pt s.mem).not.1 ne) (thick_le_error z e)

def IsCartier (e : ℕ) (θ : X.A →+ X.A) : Prop := ∀ a m, θ (a ^ ringChar k ^ e * m) = a * θ m

theorem IsCartier.mem (c : IsCartier e θ) (h : m ∈ thick J (n + e)) : θ m ∈ thick J n := by
  suffices ∀ b, θ (m * b) ∈ thick J n by simpa using this 1
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, h, rfl⟩ := h
    intro b; rw [frobenius_ring, pow_add, pow_mul, c]; exact Ideal.mul_mem_right _ _ (pow_mem_thick h n)
  | zero => simp
  | add _ _ _ _ p q => intro b; rw [add_mul, map_add]; exact add_mem (p b) (q b)
  | smul a _ _ p => intro b; rw [smul_eq_mul, mul_comm a, mul_assoc]; exact p _

theorem IsCartier.mem_zero (c : IsCartier e θ) (h : m ∈ thick J e) : θ m ∈ J := by simpa using c.mem (n := 0) (J := J) (by simpa)

theorem near_of_cartier (reg : IsRegularLocalRing x.Ring) (h : ∀ θ, IsCartier n θ → θ m ∈ J) : m ∈ x.near (thick J n) := by
  obtain ⟨d, B, ne⟩ := x.exists_coneBasis (ringChar k) reg
  refine ⟨B.s ^ ringChar k ^ n, mt (x.isPrime.mem_of_pow_mem _) ne, ?_⟩
  rw [Form.val_pow, smul_eq_mul, ← (B.dual n).sum_θ]
  exact sum_mem fun α _ => Ideal.mul_mem_right _ _ (pow_mem_thick (h _ ((B.dual n).θ_mul α)) n)

theorem IsCartier.mem_point (c : IsCartier n θ) (h : ∀ v : X.Coords k, x ≤ v.pt → m ∈ error v n) : θ m ∈ x.ideal :=
  by_contra fun ne => have ⟨v, l, z⟩ := x.exists_coords_ne ne; z (c.mem_zero (h v l))

structure Nice (S : Set X.Point) : Prop where
  closed : IsClosed S
  regular : ∀ x ∈ S, IsRegularLocalRing x.Ring

theorem Nice.mono (h : Nice S) (c : IsClosed T) (l : T ⊆ S) : Nice T := ⟨c, fun x m => h.2 x (l m)⟩
theorem Nice.Ici (h : Nice S) (m : x ∈ S) : Nice (.Ici x) := h.mono isClosed_Ici fun _ => Point.mem_of_isClosed h.1 m

theorem exists_vanishing (c : IsClosed S) (h : x ∉ S) (n) : ∃ s : X.Form, s.val ∈ thick (X.vanishing S) n ∧ s.val ∉ x.ideal :=
  exists_form (by rwa [← mem_zeros, zeros_thick, zeros_vanishing c])

theorem Nice.near (nice : Nice S) (h : ∀ v : X.Coords k, v.pt ∈ S → m ∈ error v n) (x : X.Point) : m ∈ x.near (thick (X.vanishing S) n) := by
  by_cases z : x ∈ S
  · exact near_of_cartier (nice.2 x z) fun θ c => mem_vanishing.2 fun y m => c.mem_point fun v l => h v (Point.mem_of_isClosed nice.1 m l)
  · exact (exists_vanishing nice.1 z n).imp fun s p => ⟨p.2, Ideal.mul_mem_right _ _ p.1⟩

variable (X) in
abbrev Jets : Type := X.Coords k → ℕ → X.A

variable {f f' f'' : Jets X} {P P' : Submodule X.A (Jets X)}

def small (S : Set X.Point) (n : ℕ) : Submodule X.A (Jets X) where
  carrier := {f | ∀ v : X.Coords k, v.pt ∈ S → ∀ᶠ N in atTop, f v N ∈ error v n}
  zero_mem' _ _ := .of_forall fun _ => zero_mem _
  add_mem' p q v h := ((p v h).and (q v h)).mono fun _ h => add_mem h.1 h.2
  smul_mem' a _ p v h := (p v h).mono fun _ => Ideal.mul_mem_left _ a

def Near (S : Set X.Point) (f : Jets X) (n : ℕ) (a m : X.A) : Prop := ∀ v : X.Coords k, v.pt ∈ S → ∀ᶠ N in atTop, a * f v N - m ∈ error v n

def Same (S : Set X.Point) (f f' : Jets X) : Prop := ∀ n, f - f' ∈ small S n

namespace Same
theorem refl : Same S f f := by simp [Same]
theorem symm (h : Same S f f') : Same S f' f := fun n => sub_mem_comm_iff.1 (h n)
theorem trans (h : Same S f f') (h' : Same S f' f'') : Same S f f'' := fun n => by simpa using add_mem (h n) (h' n)
theorem mono (h : Same S f f') (l : T ⊆ S) : Same T f f' := fun n v m => h n v (l m)
theorem «at» (h : Same S f f') (m : x ∈ S) : Same {x} f f' := h.mono (by simpa)
theorem of_max (h : ∀ x ∈ S, IsMax x → Same {x} f f') : Same S f f' := fun n v m => h _ m v.isMax_pt n v rfl
theorem of_eq (h : ∀ v : X.Coords k, v.pt ∈ S → f v = f' v) : Same S f f' := fun n v m => .of_forall (by simp [h v m])
end Same

namespace Near
variable (h : Near S f n a m)
include h

theorem mono (l : T ⊆ S) : Near T f n a m := fun v z => h v (l z)
theorem of_le (l : n' ≤ n) : Near S f n' a m := fun v z => (h v z).mono fun _ e => thick_anti l e

theorem mul_left (b) : Near S f n (b * a) (b * m) := fun v z => (h v z).mono fun _ e => by convert Ideal.mul_mem_left _ b e using 1; ring

theorem compat (h' : Near S f n b m') (v : X.Coords k) (z : v.pt ∈ S) : b * m - a * m' ∈ error v n := by
  obtain ⟨N, p, q⟩ := ((h v z).and (h' v z)).exists
  convert sub_mem (Ideal.mul_mem_left _ a q) (Ideal.mul_mem_left _ b p) using 1; ring

theorem congr (e : m - m' ∈ thick (X.vanishing S) n) : Near S f n a m' := fun v z => (h v z).mono fun _ p => by
  simpa using add_mem p (thick_le_error (le_vanishing.1 le_rfl z) e)

theorem same (e : Same S f' f) : Near S f' n a m := fun v z => ((h v z).and (e n v z)).mono fun _ p => by
  convert add_mem p.1 (Ideal.mul_mem_left _ a p.2) using 1; simp only [Pi.sub_apply]; ring

theorem add (h' : Near S f' n b m') : Near S (f + f') n (a * b) (b * m + a * m') := fun v z => ((h v z).and (h' v z)).mono fun _ p => by
  convert add_mem (Ideal.mul_mem_left _ b p.1) (Ideal.mul_mem_left _ a p.2) using 1; simp only [Pi.add_apply]; ring

theorem mul (h' : Near S f' n b m') : Near S (f * f') n (a * b) (m * m') := fun v z => ((h v z).and (h' v z)).mono fun N p => by
  convert add_mem (Ideal.mul_mem_left _ (b * f' v N) p.1) (Ideal.mul_mem_left _ m p.2) using 1; simp only [Pi.mul_apply]; ring

end Near

theorem near_const (a : X.A) : Near S (algebraMap X.A _ a) n 1 a := fun _ _ => .of_forall (by simp)

def fractions (x : X.Point) (g : X.G) (P : Submodule X.A (Jets X)) : AddSubgroup (Jets X) where
  carrier := {f | ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ X.deg (s.deg + g), s.val • f - algebraMap _ _ m ∈ P}
  zero_mem' := ⟨1, x.ideal.one_notMem, 0, zero_mem _, by simp⟩
  neg_mem' := fun ⟨s, ne, m, d, h⟩ => ⟨s, ne, -m, neg_mem d, by convert neg_mem h using 1; rw [map_neg]; module⟩
  add_mem' := fun ⟨s, hs, m, d, p⟩ ⟨t, ht, m', d', q⟩ => ⟨s * t, x.isPrime.mul_notMem hs ht, t.val * m + s.val * m',
    add_mem (X.mul_mem t.mem d (by rw [Form.deg_mul]; abel)) (X.mul_mem s.mem d' (by rw [Form.deg_mul]; abel)), by
    convert add_mem (P.smul_mem t.val p) (P.smul_mem s.val q) using 1; simp only [Algebra.smul_def, Form.val_mul, map_mul, map_add]; ring⟩

def IsFormal (S : Set X.Point) (g : X.G) (f : Jets X) : Prop :=
  ∀ n (x : X.Point), ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ X.deg (s.deg + g), Near S f n s.val m

namespace IsFormal

theorem of_coords (c : IsClosed S) (h : ∀ n (v : X.Coords k), v.pt ∈ S → ∃ s : X.Form, s.val ∉ v.pt.ideal ∧ ∃ m ∈ X.deg (s.deg + g), Near S f n s.val m) :
    IsFormal S g f := fun n x => by
  obtain ⟨v, l, -⟩ := x.exists_coords_ne x.ideal.one_notMem
  by_cases z : v.pt ∈ S
  · exact (h n v z).imp fun _ => And.imp_left (mt (@l _))
  obtain ⟨s, m, ne⟩ := exists_vanishing c z n
  exact ⟨s, mt (@l _) ne, 0, zero_mem _, fun v z => .of_forall fun _ => by
    simpa using Ideal.mul_mem_right _ _ (thick_le_error (le_vanishing.1 le_rfl z) m)⟩

theorem empty : IsFormal ∅ g f := of_coords isClosed_empty (by simp)

variable (h : IsFormal S g f)
include h

theorem of_max (l : ∀ x ∈ T, IsMax x → x ∈ S) : IsFormal T g f := fun n x =>
  have ⟨s, a, m, b, c⟩ := h n x; ⟨s, a, m, b, fun v z => c v (l _ z v.isMax_pt)⟩

theorem mono (l : T ⊆ S) : IsFormal T g f := h.of_max fun _ m _ => l m
theorem same (e : Same S f' f) : IsFormal S g f' := fun n x => have ⟨s, a, m, b, c⟩ := h n x; ⟨s, a, m, b, c.same e⟩
theorem sub (h' : IsFormal S g f') : IsFormal S g (f - f') := fun n x => (fractions x g (small S n)).sub_mem (h n x) (h' n x)

theorem union (h' : IsFormal T g f) (p : Nice S) (q : IsClosed T) : IsFormal (S ∪ T) g f := fun n x => by
  obtain ⟨c, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ((zeros_subset_iff (I := thick (X.vanishing S) n ⊔ thick (X.vanishing T) n)
    (J := X.vanishing (S ∩ T))).1 (by simp only [zeros_sup, zeros_thick, zeros_vanishing, p.1, q, p.1.inter q, subset_refl])) (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨⟨s, hs, m, d, a⟩, t, ht, m', d', b⟩ := And.intro (h (n + c) x) (h' (n + c) x)
  obtain ⟨u, hu, e⟩ := (p.mono (p.1.inter q) Set.inter_subset_left).near ((a.mono Set.inter_subset_left).compat (b.mono Set.inter_subset_right)) x
  obtain ⟨r, irr, hr⟩ := x.exists_form
  rw [mul_pow] at le
  obtain ⟨i, hi, j, hj, e⟩ := Submodule.mem_sup.1 (le (Ideal.mul_mem_mul (thick_le_pow (thick_anti le_add_self e)) (Ideal.pow_mem_pow irr c)))
  have hz : (u * r ^ c).val ∉ x.ideal := x.isPrime.mul_notMem hu (mt (x.isPrime.mem_of_pow_mem _) hr)
  replace e : i + j = (u * r ^ c).val * (t.val * m) - (u * r ^ c).val * (s.val * m') := by rw [e]; simp; ring
  generalize u * r ^ c = z at e hz
  replace d : _ ∈ X.deg ((z * (t * s)).deg + g) := X.mul_mem z.mem (X.mul_mem t.mem d rfl) (by simp only [Form.deg_mul]; abel)
  replace d' : _ ∈ X.deg ((z * (t * s)).deg + g) := X.mul_mem z.mem (X.mul_mem s.mem d' rfl) (by simp only [Form.deg_mul]; abel)
  replace e := (congrArg _ e).trans (X.O.proj_of_mem (sub_mem d d'))
  rw [map_add] at e
  refine ⟨z * (t * s), x.isPrime.mul_notMem hz (x.isPrime.mul_notMem ht hs), _, sub_mem d (X.O.proj_mem _ i), fun v o => o.elim ?_ ?_⟩
  · exact ((a.of_le le_self_add).mul_left t.val |>.mul_left z.val).congr (by rw [sub_sub_cancel]; exact X.O.proj_mem_of_mem hi _) v
  · rw [Form.val_mul, Form.val_mul, mul_comm t.val s.val]
    refine ((b.of_le le_self_add).mul_left s.val |>.mul_left z.val).congr ?_ v
    convert X.O.proj_mem_of_mem hj ((z * (t * s)).deg + g) |> neg_mem using 1
    linear_combination e

theorem exists_formal (nice : Nice S) [X.Homog I] (e : X.vanishing S = I) :
    ∃ F ∈ X.O.formalDeg I g, ∀ n a m, Near S f n a m → X.Approx F n a m := by
  obtain ⟨F, H⟩ := Variety.exists_formal (I := I) (Near S f) (fun n x _ => have ⟨s, a, m, _, c⟩ := h n x; ⟨s, a, m, c⟩)
    fun n n' a b m m' l p q x _ => Point.near_mono (by simpa [e] using thick_le_pow) (nice.near (p.compat (q.of_le l)) x)
  exact ⟨F, Mod.mem_formalDeg fun n x _ => have ⟨s, a, m, b, c⟩ := h n x; ⟨s, a, m, b, H _ _ _ c⟩, H⟩

omit h in
theorem of_components (nice : Nice S) (h : ∀ x ∈ S, IsFormal (.Ici x) g f) : IsFormal S g f := by
  classical
  obtain ⟨t, e⟩ := exists_finset_generic nice.1
  have sub : ∀ x ∈ t, x ∈ S := fun x m => (e x).2 ⟨x, m, le_rfl⟩
  refine mono (S := ⋃ x ∈ t, .Ici x) ?_ fun y m => by simpa using (e y).1 m
  clear e
  induction t using Finset.induction with
  | empty => simpa using empty
  | insert x t _ ih =>
    rw [Finset.forall_mem_insert] at sub
    rw [Finset.set_biUnion_insert]
    exact (h x sub.1).union (ih sub.2) (nice.Ici sub.1) (isClosed_biUnion_finset fun _ _ => isClosed_Ici)

omit h in
theorem identity (p : IsFormal (.Ici x) g f) (q : IsFormal (.Ici x) g f') (nice : Nice (.Ici x)) (l : x ≤ y) (max : IsMax y) (e : Same {y} f f') :
    Same (.Ici x) f f' := fun n v z => by
  obtain ⟨s, hs, m, -, a⟩ := p.sub q n v.pt
  suffices m ∈ error v n from (a v z).mono fun N h => error_cancel ((v.mem_pt s.mem).not.1 hs) (by simpa using add_mem h this)
  refine error_of_near (J := x.ideal) z (near_of_cartier (nice.2 _ z) fun θ c => ?_)
  obtain ⟨u, hu, h⟩ := Lefschetz₂.krull (X := X) (I := y.ideal) (x := y) (S := x.ideal) (m := θ m) (le_refl y.ideal) fun N => by
    obtain ⟨t, ht, m', -, b⟩ := p.sub q (N + n) y
    obtain ⟨u, hu, h⟩ := (nice.mono (Point.isMax_iff_isClosed.1 max) (by simpa)).near (m := m') (n := N + n) (fun v z => by
      obtain ⟨_, i, j⟩ := ((b v (l.trans z.ge)).and (e (N + n) v z)).exists
      simpa using sub_mem (Ideal.mul_mem_left _ t.val j) i) y
    obtain ⟨r, eq⟩ := exists_mul_eq_pow (u.val * t.val) n
    have := c.mem_point (a.compat (((b.of_le le_add_self).mul_left u.val).mul_left r))
    rw [eq, map_sub, c] at this
    refine ⟨_, y.isPrime.mul_notMem hu ht, Submodule.mem_sup.2 ⟨_, this, _, ?_, sub_add_cancel ..⟩⟩
    simpa [vanishing] using thick_le_pow (c.mem (Ideal.mul_mem_left _ s.val (Ideal.mul_mem_left _ r h)))
  exact (x.isPrime.mem_or_mem h).resolve_left (mt (@l _) hu)

end IsFormal

theorem exists_limit (R : ℕ → X.A → X.A → Prop) (cover : ∀ n, ∃ s : X.Form, s.val ∉ v.pt.ideal ∧ ∃ m, R n s.val m)
    (compat : ∀ n n' a b m m', n ≤ n' → R n a m → R n' b m' → b * m - a * m' ∈ error v n) :
    ∃ f : ℕ → X.A, ∀ n a m, R n a m → ∀ᶠ N in atTop, a * f N - m ∈ error v n := by
  choose s ne m h using cover
  choose c e using fun n => exists_inverse ((v.mem_pt (s n).mem).not.1 (ne n)) n
  refine ⟨c * m, fun n a b r => (eventually_ge_atTop n).mono fun N l => ?_⟩
  convert sub_mem (Ideal.mul_mem_left _ b (thick_anti l (e N))) (Ideal.mul_mem_left _ (c N) (compat _ _ _ _ _ _ l r (h N))) using 1
  rw [Pi.mul_apply]; ring

end ArthurParameters.Carrier.Extend
