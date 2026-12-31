import Gln.GaussianModel.Arakelov.RootRings.ToricVarieties
import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.NarrowPresentations
import Gln.GaussianModel.Arakelov.GradedModules.SegreProducts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Round.Toric
open GaussianVarieties Ground RamanujanBound Finset Filter Topology Function Motive Digit Theta AddMonoidAlgebra
open scoped Classical

theorem monomial_exact {A σ : Type} [CommRing A] [DecidableEq σ] {n} [Nonempty (Fin n)] {x : Fin n → σ} (inj : Injective x) {ε : ℚ≥0} {c : _ → AddMonoidAlgebra A (σ → ℚ≥0)}
    (big : ∀ {U m}, (c U).coeff m ≠ 0 → ∃ j, ε ≤ (m + ∑ j ∈ Uᶜ, Pi.single (x j) ε : σ → ℚ≥0) (x j)) (z : Koszul.d (fun j => single (Pi.single (x j) ε : σ → ℚ≥0) (1 : A)) c = 0) :
    ∃ b : Fin n → _, Koszul.d (fun j => single (Pi.single (x j) ε : σ → ℚ≥0) (1 : A)) (∑ j, b j) = c ∧
      ∀ j U m, (b j U).coeff m = 0 ∨ j ∉ U ∧ (b j U).coeff m = Koszul.sign j U • (c (insert j U)).coeff (Pi.single (x j) ε + m) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → σ → ℚ≥0, ∀ j, Pi.single (x j) ε = δ j := ⟨_, fun _ => rfl⟩
  simp only [hδ] at big z ⊢
  choose! J spec using fun (m : σ → ℚ≥0) (h : ∃ j, ε ≤ m (x j)) => h
  have this (j U) : ∃ f : AddMonoidAlgebra A (σ → ℚ≥0) →+ AddMonoidAlgebra A _, ∀ c m, (f c).coeff m = if J (m + ∑ j ∈ Uᶜ, δ j) = j then c.coeff m else 0 :=
    ⟨.mk' (fun c => .ofCoeff (c.coeff.filter fun m => J (m + ∑ j ∈ Uᶜ, δ j) = j)) fun _ _ => congrArg ofCoeff Finsupp.filter_add, fun _ _ => Finsupp.filter_apply ..⟩
  choose part coeff using this
  have mul (j c m) : (single (δ j) (1 : A) * c).coeff m = if δ j ≤ m then c.coeff (m - δ j) else 0 := by
    split_ifs with l
    · obtain ⟨m, rfl⟩ := exists_add_of_le l; rw [add_tsub_cancel_left, coeff_single_mul_add, one_mul]
    exact coeff_single_mul_of_forall_add_ne _ _ fun _ e => l (e ▸ le_self_add)
  have cycle (j) : Koszul.d (fun j => single (δ j) (1 : A)) (fun U => part j U (c U)) = 0 := funext fun U => by
    refine .trans ?_ ((congrArg (part j U <| · U) z).trans (map_zero _))
    simp only [Koszul.d_apply, map_sum, map_zsmul]
    refine sum_congr rfl fun l i => congrArg _ ?_
    ext m; simp only [smul_eq_mul, coeff, mul]
    by_cases le : δ l ≤ m
    · simp only [le, ite_true, compl_erase, sum_insert (notMem_compl.2 i), ← add_assoc, tsub_add_cancel_of_le le]
    simp only [le, ite_false, ite_self]
  let b (j U) := (Koszul.contract j (fun U => part j U (c U)) U).divOf (δ j)
  have val (j U m) : (Koszul.contract j (fun U => part j U (c U)) U).coeff m = if j ∈ U then 0 else Koszul.sign j U • (part j _ (c (insert j U))).coeff m :=
    apply_ite (AddMonoidAlgebra.coeff · m) ..
  have eq (j U) : single (δ j) 1 * b j U = Koszul.contract j (fun U => part j U (c U)) U := by
    ext m; rw [mul]; split_ifs with l; rw [coeff_divOf, add_tsub_cancel_of_le l]
    rw [val, coeff]; split_ifs with i eq; rfl; swap; rw [smul_zero]
    rw [show (c _).coeff m = 0 from by_contra fun n => l fun s => ?_, smul_zero]
    have := spec _ (big n)
    rw [eq, Pi.add_apply, Finset.sum_apply, sum_eq_zero fun l m => hδ l ▸ Pi.single_eq_of_ne (inj.ne (by rintro rfl; simp at m)) _, add_zero] at this
    by_cases e : s = x j <;> simp [← hδ, e, this]
  refine ⟨b, ?_, fun j U m => by rw [coeff_divOf, val, coeff]; split_ifs with i; exacts [.inl rfl, .inr ⟨i, rfl⟩, .inl (smul_zero _)]⟩
  have this (j U m) : (Koszul.d (fun j => single (δ j) (1 : A)) (b j) U).coeff m = (part j U (c U)).coeff m := by
    have := Koszul.d_contract (fun j => single (δ j) (1 : A)) j (fun U => part j U (c U)) U
    rw [cycle, ← show single (δ j) (1 : A) • b j = _ from funext (eq j), map_smul] at this
    simpa only [Koszul.contract, Pi.zero_apply, smul_zero, ite_self, add_zero, Pi.smul_apply, smul_eq_mul, coeff_single_mul_add, one_mul] using congrArg (·.coeff (δ j + m)) this
  ext U m; simp only [map_sum, Finset.sum_apply, coeff_sum, Finsupp.finsetSum_apply, this, coeff, Fintype.sum_ite_eq]

variable [Ground] (𝓧 : Based) [t : Toric 𝓧]

abbrev Var := t.standard.σ
abbrev Block := t.standard.ι
instance : Fintype (Var 𝓧) := Classical.choice (nonempty_fintype _)

abbrev Roots := AddMonoidAlgebra 𝓧.X.A (Var 𝓧 → ℚ≥0)

variable {𝓧} {a b : 𝓧.G} {k : Block 𝓧} {m m' : Var 𝓧 → ℚ≥0} {f f' : 𝓧.X.A} {ε : ℚ≥0}

abbrev var (s : Var 𝓧) := t.standard.reduce (.X s)
abbrev hyper (k : Block 𝓧) := t.standard.degree.symm (Pi.single k 1)

theorem var_mem (s : Var 𝓧) : var s ∈ 𝓧.X.deg (hyper (t.standard.block s)) := Standard.reduce_mem (e := t.standard) (MvPolynomial.isWeightedHomogeneous_X ..)

def weight : (Var 𝓧 → ℚ≥0) →+ Block 𝓧 → ℚ := .mk' (fun m k => ∑ s with t.standard.block s = k, m s) fun _ _ => by ext; simp [sum_add_distrib]

@[simp] theorem weight_single (s : Var 𝓧) : weight (Pi.single s ε) = Pi.single (t.standard.block s) (ε : ℚ) := by
  ext; simp [weight, Pi.single_apply, apply_ite NNRat.cast, eq_comm]

attribute [irreducible] weight

theorem weight_apply : weight m k = ∑ s with t.standard.block s = k, (m s : ℚ) := by unfold weight; rfl

structure Fits (a : 𝓧.G) (m : Var 𝓧 → ℚ≥0) (g : 𝓧.X.G) : Prop where
  roots (s) : t.moving (t.standard.block s) = false → m s = 0
  fixed : ∀ k, t.moving k → t.standard.degree g k = 0
  eq : ∀ k, t.standard.degree g k + weight m k = t.rate a k

def piece (a : 𝓧.G) (m : Var 𝓧 → ℚ≥0) := ⨆ (g) (_ : Fits a m g), 𝓧.X.deg g

theorem Fits.piece {g} (h : Fits a m g) : piece a m = 𝓧.X.deg g := le_antisymm (iSup₂_le fun g' k => by
  rw [t.standard.degree.injective (a₁ := g) (a₂ := g') (funext fun l => by simpa using (h.3 l).trans (k.3 l).symm)]) (le_iSup₂ (f := fun g _ => 𝓧.X.deg g) g h)

theorem mem_piece (h : f ∈ piece a m) : f = 0 ∨ ∃ g, Fits a m g ∧ f ∈ 𝓧.X.deg g := by
  by_cases! k : ∃ g, Fits a m g
  exacts [.inr (k.imp fun _ k => ⟨k, k.piece ▸ h⟩), .inl (by simpa [piece, k] using h)]

def forms (a : 𝓧.G) : AddSubgroup (Roots 𝓧) where
  carrier := {c | ∀ m, c.coeff m ∈ piece a m}
  zero_mem' := by simp
  add_mem' h k m := add_mem (h m) (k m)
  neg_mem' h m := neg_mem (h m)

theorem single_mem (h : f ∈ piece a m) : single m f ∈ forms a := fun n => by by_cases e : m = n <;> simp_all

@[elab_as_elim] theorem forms_induction {p : Roots 𝓧 → Prop} {c} (h : c ∈ forms a) (zero : p 0) (add : ∀ c d, p c → p d → p (c + d))
    (single : ∀ m g, Fits a m g → ∀ f ∈ 𝓧.X.deg g, p (single m f)) : p c :=
  sum_coeff_single c ▸ sum_induction _ p add zero fun m _ => (mem_piece (h m)).elim (by simp +contextual [zero]) fun ⟨g, h, k⟩ => single m g h _ k

variable (𝓧) in
def graded : Graded 𝓧.G (Roots 𝓧) := ⟨forms, single_mem ((Fits.piece (g := 0) ⟨by simp, by simp, by simp⟩).ge 𝓧.X.one_mem), fun h k =>
  forms_induction h (by simp) (by simp +contextual [add_mul, add_mem]) fun m g p f i => forms_induction k (by simp) (by simp +contextual [mul_add, add_mem]) fun m' g' q f' j =>
    single_mul_single m m' f f' ▸ single_mem ((Fits.piece (g := g + g') ⟨by simp +contextual [p.1, q.1], by simp +contextual [p.2, q.2],
      by simp [← p.3, ← q.3, add_add_add_comm]⟩).ge (𝓧.X.mul_mem i j rfl))⟩

theorem eventually_floor (q : ℚ≥0) : ∀ᶠ i in τ.𝒰, (⌊(q * τ.N i : ℚ)⌋₊ : ℚ) = q * τ.N i := (dvd ⟨q.den, q.den_pos⟩).mono fun i ⟨n, e⟩ => by
  rw [show (q * τ.N i : ℚ) = (q.num * n : ℕ) by simp [e, ← mul_assoc, show (q * q.den : ℚ) = q.num from mod_cast q.mul_den_eq_num], Nat.floor_natCast]

omit t in
theorem short_floor (q : ℚ≥0) : Short τ.N fun i => ⌊(q * τ.N i : ℚ)⌋₊ :=
  (Short.times ⌈(q : ℚ)⌉₊).mono fun _ => Nat.floor_le_of_le (by push_cast; gcongr; exact Nat.le_ceil _)

def power (m : Var 𝓧 → ℚ≥0) (i : τ) : 𝓧.X.A := ∏ s, var s ^ ⌊(m s * τ.N i : ℚ)⌋₊

variable (𝓧) in
def toForms : Roots 𝓧 →+* Legs τ 𝓧.X.A := liftNCRingHom (Legs.const.comp (Pi.constRingHom ..))
  ⟨⟨fun m => .const (power m.toAdd), (Legs.const_congr (by simp [power])).trans (map_one _)⟩, fun m n => .trans (Legs.const_congr <| by
    filter_upwards [eventually_all.2 fun s => (eventually_floor (m.toAdd s + n.toAdd s)).and ((eventually_floor (m.toAdd s)).and (eventually_floor (n.toAdd s)))] with i h
    simp only [power, Pi.mul_apply, ← prod_mul_distrib, ← pow_add]
    exact prod_congr rfl fun s _ => congrArg _ (Nat.cast_injective ((h s).1.trans (by simp [h, add_mul])))) (map_mul ..)⟩ fun _ _ => Legs.commute_const ..

theorem toForms_single : toForms 𝓧 (single m f) = .const (f * power m ·) := (liftNCRingHom_single ..).trans (map_mul Legs.const ..).symm

theorem Fits.val {g} (h : Fits a m g) : ∀ᶠ i in τ.𝒰, g + ∑ s, ⌊(m s * τ.N i : ℚ)⌋₊ • hyper (t.standard.block s) = 𝓧.D.val a i := by
  filter_upwards [eventually_all.2 (t.val a), eventually_all.2 (eventually_floor <| m ·)] with i p q
  refine t.standard.degree.injective (funext fun k => Int.cast_injective (α := ℚ) (.trans (b := t.standard.degree g k + weight m k * τ.N i) ?_ ?_))
  · simp [Pi.single_apply, q, weight, sum_filter, sum_mul, eq_comm]
  rw [p, ← h.3]; cases e : t.moving k
  exacts [by simp [show weight m k = 0 from weight_apply.trans <| sum_eq_zero fun s i => by simp [h.1 s ((mem_filter.1 i).2 ▸ e)]], by simp [h.2 k e]]

theorem Fits.mem {g} (h : Fits a m g) (k : f ∈ 𝓧.X.deg g) : 𝓧.C.deg a (f * power m ·) :=
  ⟨((Digits.const f).mul (.finset_prod fun s _ => .power _ (short_floor _))).admissible .refl,
    h.val.mono fun _ e => 𝓧.X.mul_mem k (SetLike.prod_mem_graded _ _ _ fun s _ => SetLike.pow_mem_graded _ (var_mem s)) e⟩

variable (𝓧) in
def into (S) : graded 𝓧 →ᵍ 𝓧.C.graded S := ⟨toForms 𝓧, fun h => forms_induction h (by simp) (by simp +contextual [add_mem]) fun _ _ p _ k =>
  toForms_single (𝓧 := 𝓧) ▸ Legs.const_mem (p.mem k)⟩

def root (k : Block 𝓧) (ε : ℚ≥0) (s : Var 𝓧) : Roots 𝓧 := bif t.moving k then single (Pi.single s ε) 1 else single 0 (var s)

structure IsStep (k : Block 𝓧) (ε : ℚ≥0) (u : 𝓧.G) : Prop where
  eq : t.rate u = Pi.single k (ε : ℚ)
  one : t.moving k = false → ε = 1

theorem exists_step (h : t.moving k = false → ε = 1) : ∃ u, IsStep k ε u :=
  ((t.range _).2 fun l m => by by_cases e : l = k; exacts [⟨1, by simp [e, h (e ▸ m)]⟩, ⟨0, by simp [e]⟩]).imp fun _ => (⟨·, h⟩)

namespace IsStep
variable {u : 𝓧.G} (h : IsStep k ε u)
include h

theorem mem {s} (e : t.standard.block s = k) : root k ε s ∈ (graded 𝓧).deg u := by
  cases m : t.moving k <;> simp only [root, m, cond]
  · exact single_mem ((Fits.piece (g := hyper k) ⟨by simp, by simp; grind, by simp [h.1, h.2 m, Pi.single_apply]⟩).ge (e ▸ var_mem s))
  exact single_mem ((Fits.piece (g := 0) ⟨by grind, by simp, by simp [h.1, e]⟩).ge 𝓧.X.one_mem)

theorem toForms (s) : toForms 𝓧 (root k ε s) = .const fun i => var s ^ ⌊(ε * (bif t.moving k then τ.N i else 1 : ℕ) : ℚ)⌋₊ := by
  cases m : t.moving k <;> simp only [root, m, cond, toForms_single, power]
  · simp [h.2 m]
  congr 1; ext; rw [Fintype.prod_eq_single s] <;> simp +contextual

theorem val : ∀ᶠ i in τ.𝒰, 𝓧.D.val u i = ⌊(ε * (bif t.moving k then τ.N i else 1 : ℕ) : ℚ)⌋₊ • hyper k := by
  filter_upwards [eventually_all.2 (t.val u), eventually_floor ε] with i p q
  refine t.standard.degree.injective (funext fun l => Int.cast_injective ((p l).trans ?_))
  obtain rfl | n := eq_or_ne l k
  · cases m : t.moving l <;> simp [h.1, q, h.2, m]
  simp [h.1, n]

theorem exact (pos : bif t.moving k then 0 ≤ t.rate a k else 0 < t.rate a k) {c} (mem : ∀ U, c U ∈ forms (a + #U • u)) (z : Koszul.d (root k ε <| t.pick k ·) c = 0) :
    ∃ b, (∀ U, b U ∈ forms (a + #U • u)) ∧ Koszul.d (root k ε <| t.pick k ·) b = c := by
  cases e : t.moving k <;> simp only [root, e, cond] at z pos ⊢
  · have fits {m g} (n : ℕ) : Fits (a + n • u) m (g + n • hyper k) ↔ Fits a m g := by
      constructor <;> refine fun ⟨p, q, r⟩ => ⟨p, fun l i => by simpa [show l ≠ k by grind] using q l i, fun l => ?_⟩ <;> specialize r l <;>
        simp [h.1, h.2 e, Pi.single_apply] at r ⊢ <;> linarith
    have this (m) : ∃ b, (∀ U, b U ∈ piece (a + #U • u) m) ∧ Koszul.d (var <| t.pick k ·) b = (c · |>.coeff m) := by
      by_cases! ex : ∃ g, Fits a m g
      · obtain ⟨g, p⟩ := ex
        simp only [((fits _).2 p).piece]
        exact (t.splits e).koszul (by simpa [← p.3, show weight m k = 0 from weight_apply.trans <| sum_eq_zero fun s i => by simp [p.1 s ((mem_filter.1 i).2 ▸ e)]] using pos)
          (fun U => ((fits _).2 p).piece.le (mem U m)) ((koszul_map (x := (single 0 <| var <| t.pick k ·)) (y := (var <| t.pick k ·))
            (.mk' (fun c : Roots 𝓧 => c.coeff m) fun _ _ => rfl) (fun _ _ => coeff_single_zero_mul ..) c).trans (by rw [z]; rfl))
      exact ⟨0, by simp, (map_zero _).trans (funext fun U => .symm ((mem_piece (mem U m)).resolve_right fun ⟨g, p, _⟩ => ex (g - #U • hyper k) ((fits #U).1 (by simpa))))⟩
    choose b i eq using this
    refine ⟨∑ m ∈ univ.biUnion (c · |>.coeff.support), (single m <| b m ·), fun U => by rw [Finset.sum_apply]; exact sum_mem fun m _ => single_mem (i m U), ?_⟩
    erw [map_sum, sum_congr rfl fun m _ => koszul_map (x := (var <| t.pick k ·)) (y := (single 0 <| var <| t.pick k ·)) (.mk' (single m) (single_add m)) (by simp) (b m)]
    ext U m; simp +contextual [eq, Finsupp.single_apply]
  have : Nonempty (Fin (t.n k)) := ⟨t.corner 0 k⟩
  refine (monomial_exact (t.distinct k) (fun {U m} n => ?_) z).elim fun b ⟨e, p⟩ =>
    ⟨_, fun U => by rw [Finset.sum_apply]; exact sum_mem fun j _ m => (p j U m).elim (· ▸ zero_mem _) fun ⟨i, e⟩ => e ▸ zsmul_mem (by
      obtain z | ⟨g, p, q⟩ := mem_piece (mem (insert j U) (Pi.single (t.pick k j) ε + m)); exact z ▸ zero_mem _
      refine (Fits.piece ⟨fun s i => (add_eq_zero.1 (p.1 s i)).2, p.2, fun l => ?_⟩).ge q
      have := p.3 l; simp [t.block, i, h.1] at this ⊢; linarith) _, e⟩
  obtain ⟨g, p, -⟩ := (mem_piece (mem U m)).resolve_left n
  have w : weight (m + ∑ j ∈ Uᶜ, Pi.single (t.pick k j) ε) k = t.rate a k + t.n k * ε := by
    have := p.3 k
    simp only [p.2 k e, map_add, map_sum, map_nsmul, h.1, weight_single, t.block, sum_const, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Int.cast_zero, zero_add] at this ⊢
    rw [this, add_assoc, ← add_smul, card_add_card_compl, Fintype.card_fin, nsmul_eq_mul]
  generalize m + _ = m at w ⊢
  refine (exists_le_of_sum_le (f := fun _ => (ε : ℚ)) (g := fun j => m (t.pick k j)) univ_nonempty ?_).imp fun _ h => NNRat.cast_le.1 h.2
  exact le_trans (by simpa) ((w.symm.trans weight_apply).le.trans ((sum_le_sum_of_subset_of_nonneg (fun s i => by simpa using t.all e (mem_filter.1 i).2)
    (by intros; positivity)).trans (sum_image_le_of_nonneg (g := t.pick k) (by intros; positivity))))

theorem solves (e : t.moving k) (pos : 0 < t.rate a k) : 𝓧.C.Solves (fun j i => var (t.pick k j) ^ ⌊(ε * τ.N i : ℚ)⌋₊) (a + #· • u) := by
  let := t.standard
  obtain ⟨m, H⟩ := (eventually_comes (b := t.standard.block) t.standard.reduce.toRingHom {k} (s := (.X <| t.pick k ·)) (d := fun _ => Pi.single k 1)
    (fun j => by simpa [t.block] using MvPolynomial.isWeightedHomogeneous_X Qbar (fun s => Pi.single (M := fun _ => ℤ) (t.standard.block s) 1) (t.pick k j)) (by simp)
    ((prod_singleton ..).trans_le (le_trans (le_sup_of_le_left (Ideal.span_mono (by rintro _ ⟨s, i, rfl⟩; exact (t.all e i).imp fun _ => congrArg MvPolynomial.X))) Ideal.le_radical))).exists
  intro V _ c mem z
  let d (U : Finset (Fin (t.n k))) (i : τ) := 𝓧.D.val a i + #U • ⌊(ε * τ.N i : ℚ)⌋₊ • hyper k
  have deg (U) : ∀ᶠ i in τ.𝒰, 𝓧.D.val (a + #U • u) i = d U i := by
    suffices ∀ n : ℕ, ∀ᶠ i in τ.𝒰, 𝓧.D.val (a + n • u) i = 𝓧.D.val a i + n • 𝓧.D.val u i from ((this #U).and h.val).mono fun i h => by simp only [h, e, d, cond]
    intro n; induction n with
    | zero => simp
    | succ n p => filter_upwards [p, 𝓧.D.add (a + n • u) u] with i p q using by rw [succ_nsmul, ← add_assoc, q, p, succ_nsmul, add_assoc]
  choose G dig sub using fun U => Admissible.uniform (fun i => Set.finite_range (c i · U)) fun x e => (mem U _ e).1
  let I := {p : Σ i, V i // m ≤ t.standard.degree (𝓧.D.val a p.1) k ∧ (∀ U, c _ p.2 U ∈ G U p.1 ∧ c _ p.2 U ∈ 𝓧.X.deg (d U p.1)) ∧
    Koszul.d (fun j => var (t.pick k j) ^ ⌊(ε * τ.N p.1 : ℚ)⌋₊) (c _ p.2) = 0}
  have iff (U f) : Comes (τ.N ·.1.1) t.standard.block t.standard.reduce.toRingHom (fun p : I => t.standard.degree (𝓧.D.val a p.1.1) + ∑ _ ∈ U, ⌊(ε * τ.N p.1.1 : ℚ)⌋₊ • Pi.single k 1) f ↔
      Digits (τ.N ·.1.1) f ∧ ∀ p, f p ∈ 𝓧.X.deg (d U p.1.1) := by rw [← Standard.comes_iff]; simp [d]
  obtain ⟨x, p, q⟩ := H I (τ.N ·.1.1) (fun _ p => ⌊(ε * τ.N p.1.1 : ℚ)⌋₊) (t.standard.degree <| 𝓧.D.val a ·.1.1) (c _ ·.1.2)
    (fun _ => (short_floor ε).comp _) (by simpa using fun p : I => p.2.1)
    (fun U => (iff ..).2 ⟨(dig U).seq (J := I) (·.1.1) (·.2.2.1 U |>.1), (·.2.2.1 U |>.2)⟩) (·.2.2.2)
  simp only [iff] at p
  have good : ∀ᶠ i in τ.𝒰, ∀ v, ∃ p : I, p.1 = ⟨i, v⟩ := by
    filter_upwards [z, t.val a k, (tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_mul_atTop pos |>.eventually_ge_atTop m, eventually_all.2 deg, eventually_all.2 sub,
      eventually_all.2 fun U => eventually_forall (a := (c · · U)) (p := fun i x => x ∈ 𝓧.X.deg (𝓧.D.val (a + #U • u) i)) fun _ e => (mem U _ e).2] with i z l r a b c v
    exact ⟨⟨⟨i, v⟩, by qify; simpa [l, e] using r, fun U => ⟨b U ⟨v, rfl⟩, a U ▸ c U v⟩, z v⟩, rfl⟩
  refine ⟨fun i v => extend Subtype.val x 0 ⟨i, v⟩, fun U y s => ?_, good.mono fun i h v => ?_⟩
  · have : ∀ᶠ i in τ.𝒰, ∃ p : I, p.1.1 = i ∧ x p U = y i := (good.and s).mono fun i ⟨h, v, e⟩ => (h v).imp fun p k =>
      ⟨congrArg Sigma.fst k, by simpa only [← k, Subtype.val_injective.extend_apply] using e⟩
    obtain ⟨S, C, cost⟩ := (p U).1
    refine ⟨⟨fun i => if HasGeneratedWeightLeCost S (y i) (C ^ (τ.N i + 1)) then y i else 0, ⟨S, C, ?_⟩, this.mono ?_⟩, (this.and (deg U)).mono ?_⟩
    · rintro i _ rfl; beta_reduce; split_ifs with h; exacts [h, .le .zero (by simp)]
    · rintro _ ⟨j, rfl, e⟩; simp [cost j _ e.symm]
    rintro _ ⟨⟨j, rfl, e⟩, k⟩; exact k ▸ e ▸ (p U).2 j
  obtain ⟨⟨_, m⟩, rfl⟩ := h v
  exact (congrArg _ (Subtype.val_injective.extend_apply x 0 ⟨_, m⟩)).trans (q ⟨_, m⟩)

end IsStep
end Arakelov.Round.Toric
