import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.FrobeniusMatrix
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.Factorisation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.ReductionIsSolution
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lemma8b (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) (hcl : ∀ z : Fl p, (∀ D : ℕ, ∃ s ∈ X.S, X.u ^ D ∣ z - s) → z ∈ X.S) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hst : ∀ i j, i < j → (st i).1 = (st j).1 → (st j).2 ≤ (st i).2) (hS : HasBreuilKisinEntries B 𝒜)
    (hd : ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M)
    (hx : Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)))
    (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) (hY : Y.val.map (coeffTensorMap _ φW) = Y.val * 𝒜.map (coeffTensorMap _ ainfToWittTilt))
    (ρ : LRep p n) (ρV : Γ p → GL (Fin n) (OE E)) (hρV : ∀ g ∈ B.𝒦.fixingSubgroup, toL ρV g = ρ g)
    (hYg : ∀ g ∈ B.𝒦.fixingSubgroup, σF g B.x = B.x →
      (ρV g).val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) = Y.val) (lρ : ResLiftQ B.𝒦 ρ) :
    ∃ h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E), X.ExactPositionPoint st h ∧ X.mat st h = 𝒜 := by
  obtain ⟨h, hh, hm⟩ := l8fact B ϖ hE X hX st hst 𝒜 hS hd hx
  have hx' : Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E))
      ((X.mat st h).map (algebraMap _ _)) := by rw [hm]; exact hx
  have hY' : Y.val.map (coeffTensorMap _ φW) = Y.val * (X.mat st h).map (coeffTensorMap _ ainfToWittTilt) := by rw [hm]; exact hY
  refine ⟨h, ⟨fun i a b => ?_,
    reduction_isSolution B ϖ hE X hX hcl st h (fun i a b => (hh i a b).1) hx' Y hY' ρ ρV hρV hYg lρ, hx'⟩, hm⟩
  rw [hX]
  exact hh i a b
end ArtinAllFieldsProofs.PotentialDiagonalisability
