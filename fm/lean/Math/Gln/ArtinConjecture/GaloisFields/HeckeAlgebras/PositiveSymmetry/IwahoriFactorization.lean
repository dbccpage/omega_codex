import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.LeviUnipotent
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K} (p : Fin D.N → Prop)

lemma exp_lt_one : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)

theorem exists_iwahori_factorization₃ (J : Subgroup (LocalGeneralLinear D w)) (hJ : ∀ g, g ∈ J ↔ g ∈ ParahoricSideSet p) (g : LocalGeneralLinear D w) (hg : g ∈ J) :
    ∃ n ∈ NKs p ⊓ GOs D w, ∃ m ∈ LKs p ⊓ GOs D w, (n * m)⁻¹ * g ∈ NKm p := by
  have hI := isComplementaryIdempotents_coordinateProjection (D := D) (w := w) p
  obtain ⟨hgO, hsmall⟩ := (hJ g).1 hg
  have hjj : g.val * (g⁻¹).val = 1 := Units.mul_inv g
  have hsm : EntriesValuationLtOne (ComplementProjectionMatrix D w p * g.val * CoordinateProjection D w p) := by
    intro i k
    rw [mul_coordinateProjection_apply, Pmul_apply]
    by_cases hi : p i
    · rw [if_pos hi, zero_mul, zero_mul, Valuation.map_zero]; exact zero_lt_one
    · by_cases hk : p k
      · rw [if_neg hi, if_pos hk, one_mul, mul_one]
        exact lt_of_le_of_lt (hsmall i k hi hk) exp_lt_one
      · rw [if_neg hk, mul_zero, Valuation.map_zero]; exact zero_lt_one
  obtain ⟨F, hF, hFi⟩ := exists_integral_inverse_one_sub (entriesValuationLtOne_mul_of_integral hsm (hasIntegralValuedEntries_mul hgO.2 (hasIntegralValuedEntries_complementProjectionMatrix p)))
  have hDG := hI.block_mul_block_eq_one_sub hjj
  set Q := (CoordinateProjection D w p + ComplementProjectionMatrix D w p * (g⁻¹).val * ComplementProjectionMatrix D w p) * F with hQ
  have hDQ : (CoordinateProjection D w p + ComplementProjectionMatrix D w p * g.val * ComplementProjectionMatrix D w p) * Q = 1 := by rw [hQ, ← mul_assoc, hDG, hF]
  have hQD : Q * (CoordinateProjection D w p + ComplementProjectionMatrix D w p * g.val * ComplementProjectionMatrix D w p) = 1 := mul_eq_one_comm.1 hDQ
  have intQ : HasIntegralValuedEntries Q :=
    hasIntegralValuedEntries_mul (hasIntegralValuedEntries_add (hasIntegralValuedEntries_coordinateProjection p) (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_complementProjectionMatrix p) hgO.2) (hasIntegralValuedEntries_complementProjectionMatrix p))) hFi
  have hf := hI.fact hDQ hQD
  simp only at hf
  obtain ⟨hXX, hYY, hPX, hXE, hEY, hYP, hmE⟩ := hf
  set X := CoordinateProjection D w p * g.val * (ComplementProjectionMatrix D w p * Q * ComplementProjectionMatrix D w p) with hX
  set Y := ComplementProjectionMatrix D w p * Q * ComplementProjectionMatrix D w p * g.val * CoordinateProjection D w p with hY
  have intX : HasIntegralValuedEntries X := hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_coordinateProjection p) hgO.1) (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_complementProjectionMatrix p) intQ) (hasIntegralValuedEntries_complementProjectionMatrix p))
  have intY : HasIntegralValuedEntries Y := hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_mul (hasIntegralValuedEntries_complementProjectionMatrix p) intQ) (hasIntegralValuedEntries_complementProjectionMatrix p)) hgO.1) (hasIntegralValuedEntries_coordinateProjection p)
  let n : LocalGeneralLinear D w := ⟨1 + X, 1 - X, by rw [add_mul, one_mul, mul_sub, mul_one, hXX, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, hXX, add_zero, add_sub_cancel_right]⟩
  let u : LocalGeneralLinear D w := ⟨1 + Y, 1 - Y, by rw [add_mul, one_mul, mul_sub, mul_one, hYY, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, hYY, add_zero, add_sub_cancel_right]⟩
  have hnO : n ∈ GOs D w := ⟨hasIntegralValuedEntries_add hasIntegralValuedEntries_one intX, hasIntegralValuedEntries_sub hasIntegralValuedEntries_one intX⟩
  have huO : u ∈ GOs D w := ⟨hasIntegralValuedEntries_add hasIntegralValuedEntries_one intY, hasIntegralValuedEntries_sub hasIntegralValuedEntries_one intY⟩
  have hmv : (n⁻¹ * g * u⁻¹).val = (1 - X) * g.val * (1 - Y) := by
    rw [Units.val_mul, Units.val_mul]; rfl
  refine ⟨n, ⟨⟨?_, ?_⟩, hnO⟩, n⁻¹ * g * u⁻¹, ⟨?_, ?_⟩, ?_⟩
  · show ComplementProjectionMatrix D w p * (1 + X) = ComplementProjectionMatrix D w p; rw [mul_add, mul_one, hPX, add_zero]
  · show (1 + X) * CoordinateProjection D w p = CoordinateProjection D w p; rw [add_mul, one_mul, hXE, add_zero]
  · show (n⁻¹ * g * u⁻¹).val * CoordinateProjection D w p = CoordinateProjection D w p * (n⁻¹ * g * u⁻¹).val
    rw [hmv]; exact hmE
  · exact (GOs D w).mul_mem ((GOs D w).mul_mem ((GOs D w).inv_mem hnO) hgO) ((GOs D w).inv_mem huO)
  · have e : (n * (n⁻¹ * g * u⁻¹))⁻¹ * g = u := by group
    rw [e]
    exact ⟨by show CoordinateProjection D w p * (1 + Y) = CoordinateProjection D w p; rw [mul_add, mul_one, hEY, add_zero],
      by show (1 + Y) * ComplementProjectionMatrix D w p = ComplementProjectionMatrix D w p; rw [add_mul, one_mul, hYP, add_zero]⟩

end ArtinGaloisProofs.PositiveMonoidSymmetry
