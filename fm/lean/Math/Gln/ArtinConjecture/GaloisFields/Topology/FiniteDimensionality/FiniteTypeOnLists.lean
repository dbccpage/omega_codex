import Gln.ArtinConjecture.GaloisFields.Topology.FiniteDimensionality.AnyRepresentation
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.FiniteTypeOnLists
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListCochainFiniteType
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem rho_eq (g : GL (Fin N) K) : X.ρ false g = X.tensorRepMatrix fun σ => g.val.map σ := rfl

theorem rho_mul (g h : GL (Fin N) K) : X.ρ false (g * h) = X.ρ false g * X.ρ false h := by
  rw [rho_eq, rho_eq, rho_eq]; exact ArtinGaloisProofs.CapProductCycle.tensorRep_mul X g h

theorem rho_one : X.ρ false 1 = 1 := by
  rw [rho_eq]; exact ArtinGaloisProofs.CapProductCycle.tensorRep_one X

def InverseTransposeRepresentation : GL (Fin N) K →* Matrix X.δ X.δ ℂ where
  toFun g := (X.ρ false g⁻¹)ᵀ
  map_one' := by simp [rho_one]
  map_mul' g h := by rw [_root_.mul_inv_rev, rho_mul, Matrix.transpose_mul]

theorem inv_mul_self (g : GL (Fin N) K) : X.ρ false g⁻¹ * X.ρ false g = 1 := by
  rw [← rho_mul, inv_mul_cancel, rho_one]

theorem mul_inv_self (g : GL (Fin N) K) : X.ρ false g * X.ρ false g⁻¹ = 1 := by
  rw [← rho_mul, mul_inv_cancel, rho_one]

theorem isCochain_of_invariantCochain (θ : ArtinGalois.DeRhamListComparison.Coc X) (h : ArtinGalois.DeRhamListComparison.IsInvariantCochain X θ) : ArtinSoluble.L.Op.IsComplexCochain (InverseTransposeRepresentation X) X.U θ := by
  refine ⟨h.nil, fun γ s a => ?_, h.right⟩
  show θ _ _ ᵥ* (X.ρ false γ⁻¹)ᵀ = θ s a
  rw [Matrix.vecMul_transpose, h.left, Matrix.mulVec_mulVec, inv_mul_self, Matrix.one_mulVec]

theorem invariantCochain_of_isCochain (θ : ArtinGalois.DeRhamListComparison.Coc X) (h : ArtinSoluble.L.Op.IsComplexCochain (InverseTransposeRepresentation X) X.U θ) : ArtinGalois.DeRhamListComparison.IsInvariantCochain X θ := by
  refine ⟨h.nil, fun γ s a => ?_, h.right⟩
  have e := h.left γ s a
  change θ _ _ ᵥ* (X.ρ false γ⁻¹)ᵀ = θ s a at e
  rw [Matrix.vecMul_transpose] at e
  rw [← e, Matrix.mulVec_mulVec, mul_inv_self, Matrix.one_mulVec]
end

theorem listFinG_of_arithRes (hR : ArtinGalois.ArithmeticFiniteResolution.ArithRes) : ArtinGalois.DeRhamListComparison.ListFinG := by
  unfold ArtinGalois.DeRhamListComparison.ListFinG
  intro K _ _ N X hS
  obtain ⟨m, b, hb⟩ := finDimV hR K N X hS (InverseTransposeRepresentation X)
  refine ⟨m, b, fun θ h1 h2 h3 => ?_⟩
  obtain ⟨c, β, hβ, e⟩ := hb θ (isCochain_of_invariantCochain X θ h1) h2 h3
  exact ⟨c, β, invariantCochain_of_isCochain X β hβ, e⟩

end ArtinGaloisProofs.ListCochainFiniteType

theorem ArtinGalois.ListCohomologyFiniteness.listFinitenessOfArithResolution_holds : ArtinGalois.ListCohomologyFiniteness.ListFinitenessOfArithResolution := by
  unfold ArtinGalois.ListCohomologyFiniteness.ListFinitenessOfArithResolution
  exact ArtinGaloisProofs.ListCochainFiniteType.listFinG_of_arithRes
