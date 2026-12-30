import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G

open UltralimitFunctionField

variable {U : Ultrafilter ℕ}

theorem ultraproduct_mk_eq_mk_iff₂ {R : ℕ → Type} [∀ i, CommRing (R i)] {f g : ∀ i, R i} :
    mk U f = mk U g ↔ ∀ᶠ i in (U : Filter ℕ), f i = g i := by
  rw [Ideal.Quotient.eq]
  show (∀ᶠ i in (U : Filter ℕ), (f - g) i = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

theorem ultraproduct_exists_mk_eq {R : ℕ → Type} [∀ i, CommRing (R i)] (x : UP U R) :
    ∃ f : ∀ i, R i, mk U f = x :=
  Ideal.Quotient.mk_surjective x

theorem ultraproduct_mk_inv {R : ℕ → Type} [∀ i, Field (R i)] (f : ∀ i, R i) :
    mk U (fun i => (f i)⁻¹) = (mk U f)⁻¹ := by
  rcases Ultrafilter.eventually_or.1 (Filter.Eventually.of_forall (f := (U : Filter ℕ))
    fun i => em (f i = 0)) with h | h
  · have h1 : mk U f = 0 := by
      rw [← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U R))]
      exact ultraproduct_mk_eq_mk_iff₂.2 h
    have h2 : mk U (fun i => (f i)⁻¹) = 0 := by
      rw [← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U R))]
      refine ultraproduct_mk_eq_mk_iff₂.2 ?_
      filter_upwards [h] with i hi
      simp [hi]
    rw [h1, h2, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (eventuallyZeroIdeal U R))]
    refine ultraproduct_mk_eq_mk_iff₂.2 ?_
    filter_upwards [h] with i hi
    simp [hi]

theorem ultraproduct_mk_zpow {R : ℕ → Type} [∀ i, Field (R i)] (f : ∀ i, R i) (m : ℤ) :
    mk U (fun i => f i ^ m) = (mk U f) ^ m := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp only [zpow_natCast]
    rw [← map_pow]; rfl
  · simp only [zpow_neg, zpow_natCast]
    rw [ultraproduct_mk_inv (fun i => f i ^ n)]
    congr 1

theorem ultraproduct_mk_mul₂ {R : ℕ → Type} [∀ i, CommRing (R i)] (f g : ∀ i, R i) :
    mk U (fun i => f i * g i) = mk U f * mk U g :=
  (map_mul (Ideal.Quotient.mk (eventuallyZeroIdeal U R)) f g).symm

theorem ultraproduct_algebraMap_mk {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
    [∀ i, Algebra (k i) (L i)] (c : ∀ i, k i) :
    algebraMap (UP U k) (UP U L) (mk U c) = mk U (fun i => algebraMap (k i) (L i) (c i)) := by
  rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]; rfl

theorem eventually_forall_of_forall_eventually_apply {X : ℕ → Type} [∀ i, Nonempty (X i)] (p : ∀ i, X i → Prop)
    (h : ∀ Q : ∀ i, X i, ∀ᶠ i in (U : Filter ℕ), p i (Q i)) :
    ∀ᶠ i in (U : Filter ℕ), ∀ q, p i q := by
  classical
  by_contra hn
  rw [← Ultrafilter.eventually_not] at hn
  let Q : ∀ i, X i := fun i =>
    if hq : ∃ q, ¬ p i q then hq.choose else Classical.arbitrary (X i)
  obtain ⟨i, hi1, hi2⟩ := ((h Q).and hn).exists
  have hq : ∃ q, ¬ p i q := by
    by_contra hc; push Not at hc; exact hi2 hc
  have : Q i = hq.choose := dif_pos hq
  exact hq.choose_spec (this ▸ hi1)

end G
end PadicSections
