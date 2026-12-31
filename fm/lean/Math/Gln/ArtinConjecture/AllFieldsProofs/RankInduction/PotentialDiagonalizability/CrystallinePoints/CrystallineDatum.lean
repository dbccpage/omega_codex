import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineDatumExistence.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def HasBreuilKisinEntries (B : Base p) {E : PadicCoeffField p} (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) : Prop := ∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x

def HasSteps (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {N : ℕ} (V : LRep p n) (st : Fin N → SgK B.𝒦 E × ℕ) : Prop :=
  ∀ (γ : Γ p) (τ : SgK B.𝒦 E), (∀ b : B.𝒦, γ (b : Qp p) = (τ b : Qp p)) →
    HasHT B.𝒦.fixingSubgroup V γ (Finset.univ.val.map fun l => ((lamOfK n st τ l : ℕ) : ℤ))

theorem exists_datum_of_crystalline (B : Base p) (V : LRep p n) (hc : Crys B.𝒦.fixingSubgroup V)
    (lV : ResLiftQ B.𝒦 V) :
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ϖ : OE E), IsSplittingCoefficientField B E ϖ →
      (∀ g ∈ B.𝒦.fixingSubgroup, ∀ i j, (V g : Matrix (Fin n) (Fin n) (Qp p)) i j ∈ E) →
      ∀ (X : DistinguishedElementData B.𝒦 E), X.u = B.x → ∀ {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ), HasSteps B V st →
        ∃ (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (δ : Dat (liftLam (lamOfK n st)) (inc (le_refl E)))
          (ρV : Γ p → GL (Fin n) (OE E)), HasBreuilKisinEntries B 𝒜 ∧
          (∃ (ℬ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hh : ℕ), 𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ hh)) • (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))) ∧
          Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)) ∧
          IsDatOf (𝒜.map (toR (inc (le_refl E)))) δ ∧ (∀ g ∈ B.𝒦.fixingSubgroup, toL ρV g = V g) ∧
          (∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P) ∧
          (∀ g ∈ B.𝒦.fixingSubgroup, δ.A0.val.map (mσ _ g).B = δ.A0.val) ∧
          ∃ Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p), Y.val.map (coeffTensorMap _ φW) = Y.val * 𝒜.map (coeffTensorMap _ ainfToWittTilt) ∧
            (∀ g ∈ B.𝒦.fixingSubgroup, σF g B.x = B.x →
            (ρV g).val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) = Y.val) := ArtinAllFieldsProofs.IntegralRepresentationDatum.main B V hc lV
end ArtinAllFieldsProofs.PotentialDiagonalisability
