import Gln.AnabelianGeometry.SectionConjecture.GoodReduction.RegularDifferentials

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
open scoped IntermediateField Classical
open Filter Polynomial KaehlerDifferential Module

section ord
variable {F : Type} [Field F] {w : ValuationSubring F} (hw : IsDiscreteValuationRing w)
include hw

theorem ord_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ord w (x * y) = ord w x + ord w y := by
  simp only [ord, dite_eq_left hw, map_mul]
  rw [WithZero.log_mul (by simpa using hx) (by simpa using hy), neg_add]

theorem ord_pow (x : F) (n : ℕ) : ord w (x ^ n) = n * ord w x := by
  simp [ord, dite_eq_left hw]

theorem ord_inv (x : F) : ord w x⁻¹ = -ord w x := by
  simp [ord, dite_eq_left hw]

theorem mem_iff (x : F) : x ∈ w ↔ 0 ≤ ord w x := by
  by_cases hx : x = 0
  · simp [hx, ord]
  simp only [ord, dite_eq_left hw, neg_nonneg]
  rw [WithZero.log_le_iff_le_exp (by simpa using hx), WithZero.exp_zero]
  constructor
  · intro h
    exact (IsDiscreteValuationRing.maximalIdeal w).valuation_le_one (K := F) (⟨x, h⟩ : w)
  · intro h
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact a.2

theorem ord_quot {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (m n : ℕ) : ord w (x ^ m * y⁻¹ ^ n) = m * ord w x - n * ord w y := by
  rw [ord_mul hw (pow_ne_zero _ hx) (pow_ne_zero _ (inv_ne_zero hy)), ord_pow hw, ord_pow hw, ord_inv hw]
  ring
end ord

section degree
variable {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsCurve k F) (rr : RiemannRochForCurve k F)

include hF in
theorem transcendental_of_pole {f : F} (w : Place k F) (h : f ∉ w.1) : Transcendental k f := fun hf => by
  obtain ⟨a, rfl⟩ := hF.const f hf
  exact h (w.2.mem a)

include rr in
theorem pole_le {f : F} (hf : Transcendental k f) (w : Place k F) : -ord w.1 f ≤ finrank k⟮f⟯ F := by
  obtain ⟨-, D, hD, hs⟩ := rr.poles f hf
  rw [← hs]
  refine ((le_max_right 0 _).trans (hD w).ge).trans ?_
  by_cases h : w ∈ D.support
  · exact Finset.single_le_sum (f := fun v => D v) (fun v _ => (le_max_left 0 _).trans (hD v).ge) h
  · rw [Finsupp.notMem_support_iff.mp h]
    exact Finset.sum_nonneg fun v _ => (le_max_left 0 _).trans (hD v).ge

include rr in
theorem exists_pole {f : F} (hf : Transcendental k f) : ∃ w : Place k F, f ∉ w.1 := by
  obtain ⟨_, D, hD, hs⟩ := rr.poles f hf
  by_contra h
  push Not at h
  have : D = 0 := Finsupp.ext fun w => by
    rw [hD]; exact max_eq_left (neg_nonpos.mpr ((mem_iff (rr.isDiscreteValuationRingPlace w) f).mp (h w)))
  rw [this, Finsupp.sum_zero_index] at hs
  have := finrank_pos (R := k⟮f⟯) (M := F)
  omega

include rr in
theorem finrank_of_one_pole {f : F} (hf : Transcendental k f) (P : Place k F) (n : ℕ) (h : ord P.1 f = -n)
    (h' : ∀ v : Place k F, v ≠ P → f ∈ v.1) : finrank k⟮f⟯ F = n := by
  obtain ⟨_, D, hD, hs⟩ := rr.poles f hf
  have : D = Finsupp.single P (n : ℤ) := Finsupp.ext fun w => by
    rw [hD]
    by_cases hw : w = P
    · simp [hw, h]
    · rw [Finsupp.single_eq_of_ne hw]
      exact max_eq_left (neg_nonpos.mpr ((mem_iff (rr.isDiscreteValuationRingPlace w) f).mp (h' w hw)))
  rw [this, Finsupp.sum_single_index rfl] at hs
  exact_mod_cast hs.symm

include hF rr in
theorem degree_ge {t y : F} (ht : Transcendental k t) (N : ℕ) (h1 : ∀ w : Place k F, y ∈ w.1 → t ∈ w.1)
    (h2 : ∀ w : Place k F, t⁻¹ ∈ w.1 → y ^ N * t⁻¹ ^ (N + 1) ∈ w.1)
    (h3 : ∀ w : Place k F, y⁻¹ ∈ w.1 → t ^ (N + 1) * y⁻¹ ^ N ∈ w.1) :
    Transcendental k y ∧ N ≤ finrank k⟮t⟯ F ∧ N + 1 ≤ finrank k⟮y⟯ F := by
  obtain ⟨w, hw⟩ := exists_pole rr ht
  have hy : y ∉ w.1 := fun h => hw (h1 w h)
  have t0 : t ≠ 0 := fun h => hw (h ▸ zero_mem _)
  have y0 : y ≠ 0 := fun h => hy (h ▸ zero_mem _)
  have hy' := transcendental_of_pole hF w hy
  have a1 := h2 w ((w.1.mem_or_inv_mem t).resolve_left hw)
  have a2 := h3 w ((w.1.mem_or_inv_mem y).resolve_left hy)
  have a3 := pole_le rr ht w
  have a4 := pole_le rr hy' w
  rw [mem_iff (rr.isDiscreteValuationRingPlace w)] at a1 a2 hw hy
  rw [ord_quot (rr.isDiscreteValuationRingPlace w) y0 t0] at a1
  rw [ord_quot (rr.isDiscreteValuationRingPlace w) t0 y0] at a2
  push_cast at a1 a2
  generalize ord w.1 t = a at *
  generalize ord w.1 y = b at *
  have hN : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  have a5 : a = N * (b - a) := by linarith
  have a6 : b - a ≤ -1 := by
    by_contra h
    exact hw (a5 ▸ mul_nonneg hN (by omega))
  have a7 : a ≤ -N := by nlinarith
  exact ⟨hy', by omega, by omega⟩
end degree

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (t : F)

structure Idx : Type 1 where
  κ : Type
  E : Type
  [fκ : Field κ]
  [fE : Field E]
  [alg : Algebra κ E]
  R : Red F E
  curve : IsCurve κ E
  rr : RiemannRochForCurve κ E
  mem : t ∈ R.W
  tr : Transcendental κ (R.r ⟨t, mem⟩)
  const (a : k) (h : algebraMap k F a ∈ R.W) : ∃ b, algebraMap κ E b = R.r ⟨_, h⟩

attribute [instance] Idx.fκ Idx.fE Idx.alg

def flt : Filter (Idx k t) where
  sets := {S | ∃ A : Finset k, ∀ j : Idx k t, (∀ a ∈ A, algebraMap k F a ∈ j.R.W) → j ∈ S}
  univ_sets := ⟨∅, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨A, h⟩ hs => ⟨A, fun j hj => hs (h j hj)⟩
  inter_sets := fun ⟨A, h⟩ ⟨B, h'⟩ => ⟨A ∪ B, fun j hj =>
    ⟨h j fun a ha => hj a (Finset.mem_union_left _ ha), h' j fun a ha => hj a (Finset.mem_union_right _ ha)⟩⟩

variable {k t}
def red (j : Idx k t) (x : F) : j.E := if h : x ∈ j.R.W then j.R.r ⟨x, h⟩ else 0

theorem ev_const (a : k) : ∀ᶠ j in flt k t, algebraMap k F a ∈ j.R.W := ⟨{a}, fun _ hj => hj a (by simp)⟩

theorem ev_mem [IsAlgClosed k] [FiniteDimensional k⟮t⟯ F] (x : F) : ∀ᶠ j in flt k t, x ∈ j.R.W := by
  have h1 : ∀ p : k[X], ∀ᶠ j in flt k t, aeval t p ∈ j.R.W ∧ (aeval t p)⁻¹ ∈ j.R.W := by
    intro p
    have hp : p.Splits := IsAlgClosed.splits p
    induction hp using Submonoid.closure_induction with
    | mem p hp =>
      rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · filter_upwards [ev_const a, ev_const a⁻¹] with j h1 h2
        simpa using And.intro h1 h2
      · filter_upwards [ev_const a] with j h1
        simp only [map_add, aeval_X, aeval_C]
        refine ⟨add_mem j.mem h1, ?_⟩
        by_contra h2
        have h3 : j.R.r (⟨t, j.mem⟩ + ⟨_, h1⟩) = 0 := by
          rw [j.R.ker, ← inv_inv (Subtype.val _), ValuationSubring.inv_mem_nonunits_iff]
          exact .inr h2
        obtain ⟨b, hb⟩ := j.const a h1
        rw [map_add, ← hb, add_eq_zero_iff_eq_neg, ← map_neg] at h3
        exact j.tr (h3 ▸ isAlgebraic_algebraMap _)
    | one => exact .of_forall fun j => by simp
    | mul p q _ _ hp hq =>
      filter_upwards [hp, hq] with j h1 h2
      rw [map_mul, mul_inv]
      exact ⟨mul_mem h1.1 h2.1, mul_mem h1.2 h2.2⟩
  have h2 : ∀ z : k⟮t⟯, ∀ᶠ j in flt k t, (z : F) ∈ j.R.W := by
    rintro ⟨z, hz⟩
    obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k z).mp hz
    filter_upwards [h1 p, h1 q] with j h1 h2
    simpa [div_eq_mul_inv] using mul_mem h1.1 h2.2
  obtain ⟨n, c, hc⟩ := eq_of_integral (Algebra.IsIntegral.isIntegral (R := k⟮t⟯) x)
  filter_upwards [(eventually_all_finset (Finset.range n)).mpr fun i _ => h2 (c i)] with j hj
  exact mem_of_eq _ x n (fun i => c i) hj hc

theorem approx [IsAlgClosed k] [FiniteDimensional k⟮t⟯ F] : Approx k (flt k t) Idx.κ (red (k := k) (t := t)) where
  add x y := by
    filter_upwards [ev_mem x, ev_mem y] with j h1 h2
    simp only [red, dite_eq_left h1, dite_eq_left h2, dite_eq_left (add_mem h1 h2), ← map_add]
    rfl
  mul x y := by
    filter_upwards [ev_mem x, ev_mem y] with j h1 h2
    simp only [red, dite_eq_left h1, dite_eq_left h2, dite_eq_left (mul_mem h1 h2), ← map_mul]
    rfl
  one := .of_forall fun j => by
    simp only [red, dite_eq_left (one_mem j.R.W)]
    exact map_one j.R.r
  const a := by
    filter_upwards [ev_const a] with j h1
    simpa only [red, dite_eq_left h1] using j.const a h1

theorem spread [IsAlgClosed k] [CharZero k] (hF : IsCurve k F) (rr : RiemannRochForCurve k F) (g : ℕ) (hg : genus k F = g)
    (P : Place k F) (N : ℕ) (hN : 0 < N) {y : F} (ht : ord P.1 t = -N) (ht' : ∀ v : Place k F, v ≠ P → t ∈ v.1)
    (hy : ord P.1 y = -(N + 1 : ℕ)) (hy' : ∀ v : Place k F, v ≠ P → y ∈ v.1) :
    ∀ᶠ j in flt k t, y ∈ j.R.W ∧ Transcendental j.κ (red j y) ∧ N ≤ finrank j.κ⟮red j t⟯ j.E ∧
      N + 1 ≤ finrank j.κ⟮red j y⟯ j.E ∧ (j.κ⟮red j t, red j y⟯ = ⊤ → g ≤ genus j.κ j.E) := by
  have tP : t ∉ P.1 := by rw [mem_iff (rr.isDiscreteValuationRingPlace P)]; omega
  have yP : y ∉ P.1 := by rw [mem_iff (rr.isDiscreteValuationRingPlace P)]; omega
  have t0 : t ≠ 0 := fun h => tP (h ▸ zero_mem _)
  have y0 : y ≠ 0 := fun h => yP (h ▸ zero_mem _)
  have tr := transcendental_of_pole hF P tP
  have := (rr.poles t tr).1
  have h := approx (k := k) (t := t)
  obtain ⟨c, hc⟩ := exists_coord hF t
  have h1 : ∀ w : Place k F, y ∈ w.1 → t ∈ w.1 := fun w hw => ht' w (by rintro rfl; exact yP hw)
  have h2 : ∀ w : Place k F, t⁻¹ ∈ w.1 → y ^ N * t⁻¹ ^ (N + 1) ∈ w.1 := fun w hw => by
    by_cases e : w = P
    · rw [e, mem_iff (rr.isDiscreteValuationRingPlace P), ord_quot (rr.isDiscreteValuationRingPlace P) y0 t0, ht, hy]; linarith
    · exact mul_mem (pow_mem (hy' w e) _) (pow_mem hw _)
  have h3 : ∀ w : Place k F, y⁻¹ ∈ w.1 → t ^ (N + 1) * y⁻¹ ^ N ∈ w.1 := fun w hw => by
    by_cases e : w = P
    · rw [e, mem_iff (rr.isDiscreteValuationRingPlace P), ord_quot (rr.isDiscreteValuationRingPlace P) t0 y0, ht, hy]; linarith
    · exact mul_mem (pow_mem (ht' w e) _) (pow_mem hw _)
  have hker : ∀ x : F, D k F x = 0 → x ∈ (algebraMap k F).range := fun x hx => hF.const x (by
    by_contra hx'
    have := (rr.poles x hx').1
    exact D_ne hF x hx)
  have h4 := (h.mono (𝓖 := flt k t ⊓ 𝓟 {j | j.κ⟮red j t, red j y⟯ = ⊤}) inf_le_left).genus_le c hc tr hker (by
    rw [eventually_inf_principal]
    filter_upwards [h.D_eq c hc y] with j h1 h2
    exact D_ne_of_top j.curve h2 h1) g hg
  rw [eventually_inf_principal] at h4
  filter_upwards [ev_mem y, h4, h.places h1, h.places h2, h.places h3, h.inv t, h.inv y, h.pow y N, h.pow t (N + 1),
    h.pow y⁻¹ N, h.pow t⁻¹ (N + 1), h.mul (y ^ N) (t⁻¹ ^ (N + 1)), h.mul (t ^ (N + 1)) (y⁻¹ ^ N)]
    with j a0 a4 a1 a2 a3 e1 e2 e3 e4 e5 e6 e7 e8
  rw [e7, e3, e6, e1] at a2
  rw [e8, e4, e5, e2] at a3
  obtain ⟨b1, b2, b3⟩ := degree_ge j.curve j.rr (t := red j t) (by simpa only [red, dite_eq_left j.mem] using j.tr) N a1 a2 a3
  exact ⟨a0, b1, b2, b3, a4⟩

end SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
