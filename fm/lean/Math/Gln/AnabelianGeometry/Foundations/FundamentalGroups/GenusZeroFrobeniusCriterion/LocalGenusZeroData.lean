import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.HypothesisReduction
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.ResidueMatchingWeakStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroTypeResidueChar

theorem int_mem {K : Type} [Field K] (u : ValuationSubring (HE.Cl K)) (x : HE.Cl K)
    (hx : IsIntegral ℤ x) : x ∈ u := by
  have hx' : IsIntegral u x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  rw [← hy]; exact y.2

theorem char_prime (K : Type) [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K))
    (hu : u ≠ ⊤) : (ringChar (GenusZeroSpecialisation.ClosureResidueField u)).Prime := by
  rcases CharP.char_is_prime_or_zero (GenusZeroSpecialisation.ClosureResidueField u) (ringChar (GenusZeroSpecialisation.ClosureResidueField u)) with h | h
  · exact h
  exfalso; apply hu
  have hcz : CharZero (GenusZeroSpecialisation.ClosureResidueField u) := (CharP.ringChar_zero_iff_CharZero _).mp h
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  have hK : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  have hQ : IsAlgebraic ℚ x := hK.restrictScalars ℚ
  have hZ : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ (HE.Cl K)).mpr hQ
  obtain ⟨d, hd, hint⟩ := hZ.exists_integral_multiple
  have h1 : d • x ∈ u := int_mem u _ hint
  have hres : IsLocalRing.residue u (d : u) ≠ 0 := by
    rw [map_intCast]; exact_mod_cast hd
  have hun : IsUnit (d : u) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres
  have hv : u.valuation ((d : u) : HE.Cl K) = 1 := (u.valuation_eq_one_iff _).mp hun
  have hdc : ((d : u) : HE.Cl K) = (d : HE.Cl K) := by simp
  rw [hdc] at hv
  have h2 : (d : HE.Cl K)⁻¹ ∈ u := by
    rw [← u.valuation_le_one_iff, map_inv₀, hv, inv_one]
  have hd' : (d : HE.Cl K) ≠ 0 := by exact_mod_cast hd
  have hx : x = (d : HE.Cl K)⁻¹ * (d • x) := by
    rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd', one_mul]
  rw [hx]; exact mul_mem h2 h1

end GenusZeroTypeResidueChar

theorem kernelHasGenusZeroType_of (hA : ResidueFieldAlgebraicOverPrime) (hC : ClosureResidueFieldIsAlgClosed) : KernelHasGenusZeroType := by
  intro l n hl hn K _ _ E' _ _ _ π' c' ze u b' hu hl0 hF
  obtain ⟨hN, -, al, hM, -⟩ := hF
  have hp := GenusZeroTypeResidueChar.char_prime K u hu
  have : CharP (GenusZeroSpecialisation.ClosureResidueField u) (ringChar (GenusZeroSpecialisation.ClosureResidueField u)) := ringChar.charP _
  refine ⟨ringChar (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroSpecialisation.ClosureResidueField u, inferInstance, hp, ?_, inferInstance, hC K u,
    hA K _ u hu hp inferInstance, b', hN, al, hM⟩
  intro h
  apply hl0
  rw [← h]
  exact ringChar.Nat.cast_ringChar
end G
end PadicSections
