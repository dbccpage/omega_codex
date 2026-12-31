import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FrobeniusSumTorsion
open ArtinSoluble ArtinAllFields

theorem conj_trans {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {g a b x y : F.G}
    (hx : ↑(g⁻¹ * (x * a * x⁻¹)) ∈ EisensteinLadder.pKer S) (hy : ↑(g⁻¹ * (y * b * y⁻¹)) ∈ EisensteinLadder.pKer S) :
    ↑(b⁻¹ * (y⁻¹ * x * a * (y⁻¹ * x)⁻¹)) ∈ EisensteinLadder.pKer S := by
  convert EisensteinLadder.conj_mem_pKer (g := ((y⁻¹ : F.G) : 𝔾 p)) (y⁻¹).2 (mul_mem (inv_mem hy) hx) using 1
  simp [mul_assoc]

end ArtinAllFieldsProofs.FrobeniusSumTorsion
