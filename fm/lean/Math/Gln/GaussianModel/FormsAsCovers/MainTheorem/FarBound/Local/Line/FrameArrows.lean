import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.MixedModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Sites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.KoszulExactness

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Finset
open Grand.Variety (Consts)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Limit (Divisors IsConvex)
open Diagonal (secs)

section
variable {V I K Φ 𝔽 : Type} [Fintype V] [Fintype I] [OpField K] [OpField Φ] [OpField 𝔽] [Consts K Φ] {Λ Λ' : Degrees K Φ} {sec : V → V → AddSubgroup 𝔽} (F : Λ.Frame sec) {v w : V}

abbrev localFrame (k : ∀ c, ∃ (d : ℕ) (s : Φˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d) : Λ'.Frame sec := { F with isRing := { F.isRing with tame := F.isRing.tame.localise k } }

def evenMap (J : Site ↪ Site) : Site ↪ Site := TestsBoundedBy.halves.symm.toEmbedding.trans ((J.sumMap (.refl _)).trans TestsBoundedBy.halves.toEmbedding)

@[simp] theorem evenMap_even (J t) : evenMap J (even t) = even (J t) := congrArg (TestsBoundedBy.halves <| Sum.map J id ·) (TestsBoundedBy.halves.symm_apply_apply (.inl t))

@[simp] theorem evenMap_odd (J t) : evenMap J (odd t) = odd t := congrArg (TestsBoundedBy.halves <| Sum.map J id ·) (TestsBoundedBy.halves.symm_apply_apply (.inr t))

theorem move_act {s} (m : s ∈ sec v w) (J) : move (evenMap J) (F.act v w s) = F.act v w (move J s) := by
  obtain ⟨⟨A, -, a, p⟩, B, -, b, q⟩ := And.intro ((inferInstance : Nominal 𝔽).1 s) ((inferInstance : Nominal Φ).1 (F.act v w s))
  obtain ⟨γ, e⟩ := _root_.GaussianFoundations.Site.exists_extend (a.union (b.preimage even.injective)) J.injective.injOn
  rw [move_eq (g := γ) J ⟨A, le_rfl, a, p⟩ fun t i => e t (.inl i), F.copy γ m]
  refine move_eq _ ⟨B, le_rfl, b, q⟩ fun t i => ?_
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := Degrees.even_or_odd t
  exacts [by simp [e t (.inr i)], by simp]

variable {sec' : I × V → I × V → AddSubgroup 𝔽} (G : Λ.Frame sec') {M : I → I → 𝔽}

def crossLetter (m : ∀ i j v, M i j ∈ sec' (i, v) (j, v)) : G.ring :=
  ⟨∑ v, ∑ i, ∑ j, G.act (i, v) (j, v) (M i j), sum_mem fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ => G.mem (m ..)⟩

theorem commute_cross (le : ∀ i v w, sec v w ≤ sec' (i, v) (i, w)) (m : ∀ i j v, M i j ∈ sec' (i, v) (j, v)) {t} (k : t ∈ sec v w) (comm : ∀ i j, Commute (M i j) t) :
    Commute (crossLetter G m).1 ((sumFrame G le).act v w t) := by
  classical
  have mul {u v' s} (m : s ∈ sec' u v') v w t : G.act v w t * G.act u v' s = if v = v' then G.act u w (t * s) else 0 := by
    split_ifs with e; exacts [e ▸ G.mul _ _ (e ▸ m), G.orth _ _ _ _ e]
  refine .trans (b := ∑ i, ∑ j, G.act (i, v) (j, w) (M i j * t)) ?_ ?_ <;> rw [sumFrame_act, crossLetter]
  · simp only [sum_mul]; simp [mul_sum, mul (le _ _ _ k), ite_and]
  simp only [mul_sum]; simp [sum_mul, mul (m ..), ite_and, (comm ..).eq]

end

variable {P P' ι I E V K Φ : Type} [Divisors P] {d d' n : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ}

theorem exists_ray_of [Fintype I] [Fintype V] {deg : V → Deg H} {D : I × V → P → ℝ} {g : Deg H} (eq : ∀ i v w, D (i, w) - D (i, v) = (deg w - deg v).1)
    (G : Λ.Frame fun p q => secs X (D q - D p)) (row : ℤ → V) (deg_row : ∀ {j : ℤ}, |j| ≤ n → deg (row j) = j • g) (last) (le : ∀ v, ((n : ℤ) • g - deg v).1 ≤ (deg last - (n : ℤ) • g).1)
    (convex : IsConvex g.1) (pos : 0 ≤ g.1) (le_norm : ∀ {v w s}, s ∈ secs X (D w - D v) → ‖s‖ * ‖G.act v v 1‖ ≤ ‖G.act v w s‖)
    (lies : ∀ {v w s T}, s ∈ secs X (D w - D v) → Lies T s → Lies (G.S ∪ even '' T) (G.act v w s))
    (regular : ∀ ⦃x u v w⦄, X.self.all.IsChart g.1 x → D v = D u + g.1 → D w = D v + g.1 → IsExactAt G (⟨_, Diagonal.PartialClassEmbedding.fn_central <| x ·⟩) u v w) :
    letI F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v) := sumFrame G fun i v w => (congrArg (secs X) (eq i v w)).ge
    ∃ ρ : Ray n deg g F, ρ.row = row ∧ ∀ ⦃u v w⦄, deg v - deg u = g → deg w - deg v = g → IsExactAt F ρ.coords u v w := by
  obtain ⟨x, chart, mem, -⟩ := X.self.all.params convex
  have sub i v w : sectionsOfDegree X H (deg w - deg v) ≤ secs X (D (i, w) - D (i, v)) := (congrArg (secs X) (eq i v w)).ge
  have next {i j : ℤ} (a : |i| ≤ n) (b : |j| ≤ n) (e : j - i = 1) : deg (row j) - deg (row i) = g := by rw [deg_row a, deg_row b, ← sub_smul, e, one_smul]
  have one (a : Deg H) : 1 ∈ sectionsOfDegree X H (a - a) := Diagonal.one_mem_secs_of_nonneg (sub_self a.1).ge
  have key ⦃a b c⦄ (u : deg b - deg a = g) (v : deg c - deg b = g) : IsExactAt (sumFrame G sub) (⟨_, Diagonal.PartialClassEmbedding.fn_central <| x ·⟩) a b c := by
    refine exact_sum G _ (fun _ => one _) (fun U T => ?_) fun i => regular chart (eq_add_of_sub_eq' (by rw [eq, u])) (eq_add_of_sub_eq' (by rw [eq, v]))
    rw [v, RamanujanBound.Koszul.coef, AddSubmonoidClass.coe_finsetSum]
    exact sum_mem fun i _ => by split; exacts [zsmul_mem (Diagonal.PartialClassEmbedding.fn_mem (mem i)) _, zero_mem _]
  refine ⟨{
    top := row n, last, row, x, mem, nonneg := pos, deg_row, high := deg_row (by simp), scalar := exists_central_unit_mem_secs, one := Diagonal.one_mem_secs_of_nonneg le_rfl
    mul := fun {a b c _ _} u v => sub_add_sub_cancel c b a ▸ Diagonal.mul_mem_sections₂ v u
    le := fun v => Diagonal.sections_mono₂ (by rw [deg_row (by simp)]; exact le v)
    left := fun m u => left_sum G _ m fun i => exists_left_of_rank ((G.mul _ _ (sub i _ _ (one _))).trans (by rw [mul_one]))
      (by simpa only [isUnit_iff_rank.1 u, one_mul] using le_norm (sub i _ _ m))
    lies := fun v w s m => ⟨G.S, le_rfl, G.isRing.countable, fun γ k => ?_⟩
    exact := fun l => key (next (by clear * - l; grind) l.le (by simp)) (next l.le (by clear * - l; grind) (by simp)) }, rfl, key⟩
  rw [sumFrame_act, smul_sum]
  exact sum_congr rfl fun i _ => (lies (sub i _ _ m) ⟨∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central s.2 γ⟩).fixed (by simpa using k)

section
variable [Fintype I] (D : I → P → ℝ) (n) (g : Deg H)

abbrev twists (p : I × Fin (4 * n + 1)) : P → ℝ := D p.1 + p.2.1 • g.1

abbrev centred (v : Fin (4 * n + 1)) : Deg H := (v.1 - n : ℤ) • g

theorem twists_sub (i v w) : twists n D g (i, w) - twists n D g (i, v) = (centred n g w - centred n g v).1 := by simp only [twists, centred]; push_cast; module

variable {D n g} (G : Λ.Frame fun p q => secs X (twists n D g q - twists n D g p))

abbrev rayFrame : Λ.Frame fun v w => sectionsOfDegree X H (centred n g w - centred n g v) := sumFrame G fun i v w => (congrArg (secs X) (twists_sub n D g i v w)).ge

theorem exists_ray (convex : IsConvex g.1) (pos : 0 ≤ g.1)
    (le_norm : ∀ {v w s}, s ∈ secs X (twists n D g w - twists n D g v) → ‖s‖ * ‖G.act v v 1‖ ≤ ‖G.act v w s‖)
    (lies : ∀ {v w s T}, s ∈ secs X (twists n D g w - twists n D g v) → Lies T s → Lies (G.S ∪ even '' T) (G.act v w s))
    (regular : ∀ ⦃x u v w⦄, X.self.all.IsChart g.1 x → twists n D g v = twists n D g u + g.1 → twists n D g w = twists n D g v + g.1 →
      IsExactAt G (⟨_, Diagonal.PartialClassEmbedding.fn_central <| x ·⟩) u v w) : ∃ ρ : Ray n (centred n g) g (rayFrame G), ∀ j : ℤ, |j| ≤ n → (ρ.row j).1 = j + n := by
  obtain ⟨row, val⟩ : ∃ row : ℤ → Fin (4 * n + 1), ∀ j : ℤ, |j| ≤ n → (row j).1 = j + n :=
    ⟨fun j => ⟨min (j + n).toNat (4 * n), by omega⟩, fun j l => by rw [abs_le] at l; dsimp only; omega⟩
  obtain ⟨ρ, rfl, -⟩ := exists_ray_of (n := n) (twists_sub n D g) G row (fun l => by rw [centred, val _ l, add_sub_cancel_right]) (.last _)
    (fun v => by rw [← sub_smul, ← sub_smul]; exact zsmul_le_zsmul_left pos (by rw [Fin.val_last]; omega)) convex pos le_norm lies regular
  exact ⟨ρ, val⟩

theorem exists_true_ray [Divisors P'] {X' : Summit.Model P' d'} {B : Diagonal.Fibration X} {B' : Diagonal.Fibration X'} {ℓ : BaseLink B B'} {Z : B'.Seed} {S : B'.Square}
    [Grand.Variety.Serves K Φ] {Λ₀ : Degrees K Φ} {δ : Descent (ℓ.under (Z.pairing S)) Λ₀} (regular : Regular.IsRegular Z S ℓ.old) {O}
    {c : ∀ v, IsConvex (twists n D g v + O)} (b : (δ.lattices c).Basis) {Λ}
    (k : ∀ c, ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ Λ₀.sec c, s.1 * x ∈ Degrees.sec Λ d) (convex : IsConvex g.1) (pos : 0 ≤ g.1)
    (high : ∀ i, ∃ A, IsConvex A ∧ 0 ≤ A ∧ D i + O = A + (d + 1) • g.1) :
    ∃ ρ : Ray n (centred n g) g (rayFrame (D := D) (localFrame b.frame k)), ∀ j : ℤ, |j| ≤ n → (ρ.row j).1 = j + n :=
  exists_ray _ convex pos b.le_norm b.lies fun _ _ v _ chart => (high v.1).elim fun A ⟨a, p, e⟩ =>
    isExactAt_frame (A := A + v.2.1 • g.1) regular b chart pos (Divisors.add_mem a (nsmul_mem (S := (Summit.convex P).Convex) convex _)) (add_nonneg p (nsmul_nonneg pos _))
      (by rw [twists, add_right_comm, e, add_right_comm])

end

variable [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {X' : Summit.Model P' d'} {f : Product ι X X'} {H' : (Summit.convex P').Convex} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {T : ℕ+}

abbrev Ray.cast {g g'} (ρ : Ray n deg g F) (e : g = g') : Ray n deg g' F := { ρ with nonneg := e ▸ ρ.nonneg, deg_row := e ▸ ρ.deg_row, high := e ▸ ρ.high, mem := e ▸ ρ.mem }

theorem Levels.Late.isLong {L : Levels f.lines H H'} {z j} (l : L.Late z j) (le : ((n + 2) * (3 * 4 ^ j) : ℝ) ≤ (T : ℕ)) : IsLong n L.fits (L.pol j) T (12 * 2 ^ j) := by
  have pos : (0 : ℝ) ≤ n * 4 ^ j := by positivity
  have floor := Nat.floor_le (a := (4 ^ j - 2 ^ j : ℝ) / 8) (by linarith only [l.two_le])
  refine ⟨L.ample_pol j, L.pol_nonneg j, ⟨by positivity, by linarith only [le, pos, l.two_le]⟩, ⟨⌊(4 ^ j - 2 ^ j : ℝ) / 8⌋₊, fun p => ?_, fun i => ?_⟩,
    fun i => by grw [(l.breadth i).2, ← le]; simp⟩
  · have a := l.up_le p; have b := mul_le_mul_of_nonneg_right floor (L.ends_nonneg p)
    rw [L.mid_pol, pol]
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a ⊢
    linarith only [a, b]
  refine ⟨by linarith only [floor, (l.breadth i).1, l.two_le], ?_⟩
  rw [pol, map_add, map_smul, L.fits.breadth_ends, smul_eq_mul, f.lines.breadth_eq]
  linarith only [l.slope (i, true), l.slope (i, false), l.two_le, Nat.lt_floor_add_one ((4 ^ j - 2 ^ j : ℝ) / 8)]

theorem exists_longPoints (k : f.lines.Fits H H') {g} (am : Transport.IsAmple (X.self.all.rich H) g) (pos : 0 ≤ g.1) {j : ℕ} (lt : n * (16 * j) < (T : ℕ)) :
    ∃ (e : Deg H') (s : ℝ), k.mid e = 0 ∧ 0 ≤ e.1 ∧ ∀ᶠ ε : ℝ in nhdsWithin 0 (.Ioi 0), IsLong n k (k.up g + (8 * j : ℝ) • k.ends + ε • e) T (ε * s) := by
  obtain ⟨a, big⟩ : ∃ a, Transport.IsAmple (X'.self.all.rich H') a := ⟨_, .polar⟩
  obtain ⟨⟨x, dom⟩, s, s0, slope⟩ := And.intro (Lift.exists_dom am (k.mid a))
    ((Filter.eventually_ge_atTop (0 : ℝ)).and (Filter.eventually_all.2 fun e => Filter.eventually_ge_atTop (f.lines.slope a e))).exists
  have tips : k.ends.1 = ∑ e, (k.tip e).1 := Submodule.coe_sum ..
  obtain ⟨e, eq⟩ : ∃ e, e = a + s • k.ends - k.up (k.mid a) := ⟨_, rfl⟩
  have mid : k.mid e = 0 := by simp [eq]
  have e0 : 0 ≤ e.1 := eq ▸ sub_nonneg.2 ((f.lines.prod_le big.nef).trans (add_le_add le_rfl (by
    rw [Submodule.coe_smul, tips, smul_sum]; exact sum_le_sum fun e _ => smul_le_smul_of_nonneg_right (slope _) le_sup_right)))
  have wide i : f.lines.breadth i e ∈ Set.Icc 0 (4 * s) := by
    have : 0 ≤ f.lines.breadth i a := f.lines.width i big.nef
    rw [eq, map_sub, map_add, LinearMap.map_smul, k.breadth_up, k.breadth_ends, smul_eq_mul]
    constructor <;> linarith only [this, s0, f.lines.breadth_eq i a, slope (i, true), slope (i, false)]
  have small (A : ℝ) {y} (p : 0 < y) := (((continuous_mul_const A).tendsto' 0 0 (zero_mul _)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).eventually_le_const p
  refine ⟨e, 4 * s, mid, e0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, small x one_pos, small (4 * s) one_pos, small (4 * s * n) one_pos] with ε (z : 0 < ε) u v w
  have breadth i : f.lines.breadth i (k.up g + (8 * j : ℝ) • k.ends + ε • e) = 16 * j + ε * f.lines.breadth i e := by
    simp only [map_add, LinearMap.map_smul, k.breadth_up, k.breadth_ends, smul_eq_mul]; ring
  refine ⟨?_, add_nonneg (add_nonneg (fun _ => pos _) (smul_nonneg (by simp) (tips ▸ sum_nonneg fun _ _ => le_sup_right))) (smul_nonneg z.le e0),
    ⟨by positivity, v.trans (mod_cast T.pos)⟩, ⟨j, by simpa [mid] using smul_nonneg z.le e0, fun i => ?_⟩, fun i => ?_⟩
  · convert ((big.smul z).add (g := k.up (g - ε • k.mid a)) (f.hom.isPull.convex ((((dom.smul z.le).congr (smul_smul ..) rfl).of_le am.nef u).congr (one_smul ..) rfl).2)).add
      ((X'.self.all.rich H').nef.smul_mem (r := 8 * j + ε * s) (x := k.ends) (by positivity) k.convex_ends) using 1
    rw [eq, map_sub, LinearMap.map_smul]; module
  · rw [breadth]; exact ⟨le_add_of_nonneg_right (mul_nonneg z.le (wide i).1), by grw [(wide i).2]⟩
  grw [breadth, (wide i).2, ← Nat.add_one_le_of_lt lt]; push_cast; linarith only [w]

theorem ratio_of {s u : X'.self.all.Alg H'} {y} {ξ : Submonoid.center Φ} (cen : y ∈ Subring.center X.self.Fn)
    (e : X'.self.fn (X'.self.all.value s) = f.pull y * X'.self.fn (X'.self.all.value u)) (base : ∀ v w t, F.act v w (t * y) = F.act v w t * ξ) (v w t t') :
    F.act v w (t * f.low H' s * t') = ξ * F.act v w (t * f.low H' u * t') := by
  have fixed : f.lower (f.pull y) = y := let ⟨γ, e⟩ := exists_move_eq even y; (f.lower_ultraPower_map_eq_ev y).trans (e.trans (FormsAsCovers.Near.Lift.fixed_of_central cen γ))
  have low : f.low H' s = y * f.low H' u := (congrArg f.lower e).trans ((f.lower.map_mul ..).trans (congrArg (· * _) fixed))
  rw [← Submonoid.mem_center_iff.1 ξ.2, ← base, low, Subring.mem_center_iff.1 cen (_ * t'), ← mul_assoc, Subring.mem_center_iff.1 cen t]
  simp only [mul_assoc]

variable [NeZero d'] {k : f.lines.Fits H H'} {h : Deg H'} (ρ : Ray n deg (k.mid h) F) {ξ : Lift.Frac (X'.self.all.rich H') → Submonoid.center Φ}

theorem Ray.arrow_cases (far : d' + 1 ≤ n ∧ (Lift.numbers d').b ≤ n) :
    ∀ a, (∃ v w, ∃ s ∈ sectionsOfDegree X H (deg w - deg v), ρ.arrow T ξ a = F.act v w s) ∨ ∃ q, ρ.arrow T ξ a = ξ q
  | .row => .inl ⟨_, _, _, cellOf_mem f T _ _, rfl⟩
  | .sec _ => .inl ⟨_, _, _, ρ.act_mem (Ray.isAt far.1) (Ray.isAt far.2) (ρ.mul (cellOf_mem f T _ _) (low_mem k (Subtype.prop _))), rfl⟩
  | .frac q => .inr ⟨q, rfl⟩

variable (T) in
def Ray.letters (far : d' + 1 ≤ n ∧ (Lift.numbers d').b ≤ n) (mem : ∀ q, ∃ c, (ξ q).1 ∈ Λ.sec c) (J : Site ↪ Site) {Q} (aside : Disjoint Q (Set.range J))
    (letter : I ⊕ E → F.ring) (comm : ∀ i v w t, move J t ∈ sectionsOfDegree X H (deg w - deg v) → Commute (letter i).1 (F.act v w (move J t)))
    (own : ∀ i, Lies (even '' Q)ᶜ (letter (.inl i)).1) : Words.Letters (Lift.Sym (X'.self.all.rich H')) I E Λ (even '' Q) where
  __ := F
  arrow := ρ.arrow T ξ
  central a := (ρ.arrow_cases far a).imp (fun ⟨_, _, _, m, e⟩ => e ▸ F.mem m) fun ⟨q, e⟩ =>
    e ▸ ⟨mem q, ∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central (ξ q).2 γ⟩
  J := evenMap J
  fix _ m := by obtain ⟨_, rfl⟩ := F.isRing.subset m; simp
  keeps := by rintro _ ⟨_, rfl⟩; simp
  aside := Set.disjoint_right.2 <| by
    rintro _ ⟨t, rfl⟩ ⟨s, m, e⟩
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := Degrees.even_or_odd t
    exacts [Set.disjoint_left.1 aside m ⟨t, by simpa using e.symm⟩, TestsBoundedBy.even_ne_odd _ _ (e.trans (evenMap_odd ..))]
  subset := Set.image_subset_range ..
  letter := letter
  comm i a := by
    obtain ⟨v, w, s, m, e⟩ | ⟨q, e⟩ := ρ.arrow_cases (T := T) (ξ := ξ) far a <;> rw [e]
    · obtain ⟨γ, e⟩ := exists_move_eq J s
      rw [move_act F m]; exact comm i v w s (e ▸ Diagonal.smul_mem_sections₃ γ m)
    obtain ⟨γ, e⟩ := exists_move_eq (evenMap J) (ξ q).1
    rw [e, FormsAsCovers.Near.Lift.fixed_of_central (ξ q).2]; exact Submonoid.mem_center_iff.1 (ξ q).2 _
  own := own

end FormsAsCovers.Summit.Far.Line
