import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.PrimitiveMultiplicativeCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.PrimitiveAdditiveCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.FiniteRing
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem card_divisorQuotientRing_eq_pow_deg {l : ℕ} [Fact l.Prime] [Finite ka] (hB : FunctionFieldBasicProperties ka K) {f : B.HDiv ka K} (hf : 0 ≤ f)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) :
    (Nat.card (divisorQuotientRing f) : EllAdicAlgClosure l) = (Nat.card ka : EllAdicAlgClosure l) ^ f.deg := by
  rw [card_divisorQuotientRing_eq_prod f hu]
  have hc : ∀ w : f.support, Nat.card (PlaceResidueField ka K w.1) ^ (f w.1).toNat = Nat.card ka ^ (w.1.deg * (f w.1).toNat) := by
    intro w; rw [(hB.2.2.2.2.2.2.1 w.1).2, ← pow_mul]
  simp only [hc]
  rw [Finset.prod_pow_eq_pow_sum, Nat.cast_pow, ← zpow_natCast]
  congr 1
  unfold B.HDiv.deg Finsupp.sum
  push_cast
  rw [← Finset.sum_coe_sort f.support]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Int.toNat_of_nonneg (by have := hf w.1; rwa [Finsupp.zero_apply] at this)]
  ring

theorem finsum_gaussSum_mul_gaussSum_inv_eq_card {R Ω : Type} [CommRing R] [Finite R] [Field Ω] (ψ : AddChar R Ω) (χ : Rˣ →* Ωˣ)
    (hψ : ∀ c : R, c ≠ 0 → ∃ b, ψ (b * c) ≠ 1)
    (hχ : ∀ y : R, ¬ IsUnit y → ∃ h : Rˣ, χ h ≠ 1 ∧ y * h = y)
    (hm : χ (-1) = 1) :
    (∑ᶠ u : Rˣ, (χ u : Ω) * ψ u) * (∑ᶠ u : Rˣ, (χ⁻¹ u : Ω) * ψ u) = Nat.card R := by
  have := Fintype.ofFinite R
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact gaussSum_mul_gaussSum_inv_eq_card ψ χ hψ hχ hm

theorem gaussSumProductFormula_holds : GaussSumProductFormula := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi henv f ch hP
  obtain ⟨hF, hW, hψ, hpi⟩ := henv
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hF
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  have hf := hP.1.1
  have hres : ∀ w : B.HPlace ka K, Finite (PlaceResidueField ka K w) := fun w =>
    Nat.finite_of_card_ne_zero (by rw [(hB.2.2.2.2.2.2.1 w).2]; exact pow_ne_zero _ Nat.card_pos.ne')
  have hch : ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1 := hP.1.2.2.2
  have hch' : ∀ x ∈ UnitIdelesOneModDivisor f, ch⁻¹ x = 1 := fun x hx => by rw [MonoidHom.inv_apply, hch x hx, inv_one]
  rw [gaussSum_eq_mul_finsum_divisorQuotientRing_units hW ψ hpi hf hres ch hch, gaussSum_eq_mul_finsum_divisorQuotientRing_units hW ψ hpi hf hres ch⁻¹ hch']
  have hχinv : divisorQuotientUnitChar hf hu ch⁻¹ hch' = (divisorQuotientUnitChar hf hu ch hch)⁻¹ := by
    refine MonoidHom.ext fun r => ?_
    obtain ⟨x, rfl⟩ := unitIdeleReduction_surjective hf r
    rw [divisorQuotientUnitChar_U, MonoidHom.inv_apply, MonoidHom.inv_apply, divisorQuotientUnitChar_U]
  rw [hχinv]
  have hfin := finite_divisorQuotientRing f hu hres
  have hmain := finsum_gaussSum_mul_gaussSum_inv_eq_card (divisorQuotientAddChar hW ψ hpi hf) (divisorQuotientUnitChar hf hu ch hch) (divisorQuotientAddChar_primitive hW hψ hpi hf)
    (exists_unitChar_ne_one_of_not_isUnit hu hP) (divisorQuotientUnitChar_neg_one hu hP)
  have hx : (ch (piE pi (-K0 - f)) : EllAdicAlgClosure l) * (ch⁻¹ (piE pi (-K0 - f)) : EllAdicAlgClosure l) = 1 := by
    rw [MonoidHom.inv_apply, Units.mul_inv]
  calc (ch (piE pi (-K0 - f)) : EllAdicAlgClosure l) * (∑ᶠ r : (divisorQuotientRing f)ˣ, (divisorQuotientUnitChar hf hu ch hch r : EllAdicAlgClosure l) * divisorQuotientAddChar hW ψ hpi hf r) *
        ((ch⁻¹ (piE pi (-K0 - f)) : EllAdicAlgClosure l) * ∑ᶠ r : (divisorQuotientRing f)ˣ, ((divisorQuotientUnitChar hf hu ch hch)⁻¹ r : EllAdicAlgClosure l) * divisorQuotientAddChar hW ψ hpi hf r)
      = ((ch (piE pi (-K0 - f)) : EllAdicAlgClosure l) * (ch⁻¹ (piE pi (-K0 - f)) : EllAdicAlgClosure l)) *
        ((∑ᶠ r : (divisorQuotientRing f)ˣ, (divisorQuotientUnitChar hf hu ch hch r : EllAdicAlgClosure l) * divisorQuotientAddChar hW ψ hpi hf r) *
        (∑ᶠ r : (divisorQuotientRing f)ˣ, ((divisorQuotientUnitChar hf hu ch hch)⁻¹ r : EllAdicAlgClosure l) * divisorQuotientAddChar hW ψ hpi hf r)) := by ring
    _ = (Nat.card ka : EllAdicAlgClosure l) ^ f.deg := by
        rw [hx, one_mul, hmain, card_divisorQuotientRing_eq_pow_deg hB hf hu]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
