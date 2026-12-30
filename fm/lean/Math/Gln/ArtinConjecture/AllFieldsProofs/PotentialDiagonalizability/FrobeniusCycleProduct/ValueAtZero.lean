import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]


theorem a0_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (δ : Dat lam (inc (le_refl E)))
    (hD : IsDatOf (𝒜.map (toR (inc (le_refl E)))) δ) :
    (δ.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) =
      (𝒜.map (phiPi E)).map ((rB p (OE E)).comp (toR (inc (le_refl E)))) := by
  obtain ⟨X, H, -, h0, -⟩ := hD
  refine h0.trans ?_
  ext i j
  simp only [Matrix.map_apply, RingHom.comp_apply]
  congr 1
  rw [show mπ p (OE E) = ⟨AlgHom.id _ _, piA p, pi_J⟩ from dif_pos pi_J]
  generalize 𝒜 i j = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp [toR, phiPi, Mor.R_tmul, mx, mφ]
  | add x y hx hy => simp only [map_add, hx, hy]
end ThetaMeasures.Left
