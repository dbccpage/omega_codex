import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.CrystallineDatum
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.Chain
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem l8fact (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (hst : ∀ i j, i < j → (st i).1 = (st j).1 → (st j).2 ≤ (st i).2)
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hS : HasBreuilKisinEntries B 𝒜)
    (hd : ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M)
    (hx : Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _))) :
    ∃ h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E),
      (∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) ∧ X.mat st h = 𝒜 := by
  obtain ⟨H, H', e⟩ := hx
  have e' : 𝒜.map tD = H.val * Del (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) * H'.val := by
    rw [← e, Matrix.map_map]; rfl
  have hu : ((PreTilt.untilt X.u : PadicComplexIntegers₃ p) : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] B.π := by
    rw [hX]; exact B.h5.untilt
  have hS' : ∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun i j => by rw [hX]; exact hS i j
  have hd' : ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M := by
    rw [hX]; exact hd
  obtain ⟨h, h1, h2⟩ := ArtinAllFieldsProofs.BreuilKisinMatrixChain.chain (bdRPlusProperties_holds p) deRham_component_decomposition hE.split B.unif.1 B.unif.2.2.1 X hu N st hst 𝒜 hS'
    H H' e' hd'
  exact ⟨h, fun i a b => by rw [← hX]; exact h1 i a b, h2⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
