import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DatumSpecialisation
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mapDat {E E' E'' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    [FiniteDimensional ℚ_[p] E''] {lam : Sg E → Fin n → ℕ} (h : E ≤ E') (h' : E' ≤ E'')
    (δ : Dat lam (inc h)) : ∃ d : Dat lam (inc (h.trans h')), Over (inc h') δ d := by
  obtain ⟨d, b, -⟩ := ((bas p).L _ E n lam _ δ ((bas p).N.fin E' inferInstance).1).map _ (inc h')
    (inc (h.trans h')) ((bas p).N.fin E'' inferInstance).1 rfl
  exact ⟨d, b⟩
end ArtinAllFieldsProofs.DatumSpecialisation
