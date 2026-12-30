import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.AdicAbsoluteValue
set_option autoImplicit false

open HilbertianFields.HilbertianProofs.AdicAbsoluteValue₂

theorem HilbertianFields.HilbertianProofs.adic_absolute_value_exists : HilbertianFields.AdicAbsoluteValueExists := by
  intro R _ _ x hp h
  refine ⟨adicAbsoluteValue₃ hp h, ?_, fun z n => ?_, fun y hy => halfPowMultiplicity_eq_one_of_not_dvd h hy⟩
  · show halfPowMultiplicity x x < 1
    rw [halfPowMultiplicity_self hp h]
    norm_num
  · show x ^ n ∣ z ↔ halfPowMultiplicity x z ≤ halfPowMultiplicity x x ^ n
    rw [halfPowMultiplicity_self hp h]
    exact pow_dvd_iff_halfPowMultiplicity_le_key h z n
