import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistProportionality.DistributionGluing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped TensorProduct
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec

variable {p : ℕ} [Fact p.Prime] {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]
  [CommRing B] [Algebra (Z2 p) B]

def twSum₂ (Z' : OpenSubgroup Z) (χ : Z →* ℂ_[p]ˣ) (m : (X → B) → ι → B) (f : X → B) (i : ι) : B ⊗[Z2 p] ℂ_[p] :=
  ∑ᶠ c : Z ⧸ (Z' : Subgroup Z), m (fun x => f ((Quotient.out c : Z) • x)) i ⊗ₜ[Z2 p] ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val

theorem proportion₂ [Module.Flat (Z2 p) B] [ArtinSoluble.PComplete p B] [ArtinAllFields.EF.Op.IsCentre p Z] [T2Space X]
    [TotallyDisconnectedSpace X] [LocallyCompactSpace X]
    (free : ∀ (z : Z) (x : X), z • x = x → z = 1) (m m' : (X → B) → ι → B)
    (add : ∀ f g : X → B, IsCc f → IsCc g → m (f + g) = m f + m g)
    (smul : ∀ (w : Z2 p) (f : X → B), IsCc f → m (w • f) = w • m f)
    (prop : ∀ (Z' : OpenSubgroup Z) (χ : Z →* ℂ_[p]ˣ), (Z' : Subgroup Z) ≤ χ.ker → ∀ f g : X → B, IsCc f → IsCc g →
      (∀ z ∈ Z', ∀ x, f (z • x) = f x) → (∀ z ∈ Z', ∀ x, g (z • x) = g x) → ∀ i j,
        twSum₂ Z' χ m f i * twSum₂ Z' χ m' g j = twSum₂ Z' χ m' f i * twSum₂ Z' χ m g j)
    (unit : ∀ χ : Z →* (Z2 p)ˣ, IsLocallyConstant χ → χ ^ (p ^ 2 - 1) = 1 →
      ∃ f : X → B, IsCc f ∧ (∀ z x, f (z • x) = (χ z : Z2 p) • f x) ∧ ∃ i, IsUnit (m f i)) :
    ∃! κ : Set Z → B, ArtinAllFields.Kron.IsDist .univ κ ∧ (∀ U, ¬ IsClopen U → κ U = 0) ∧
      ∀ f : X → B, IsCc f → ∀ i, m' f i = ArtinAllFields.Cx.integ κ fun z => m (fun x => f (z • x)) i := by
  have hgood : ∀ W : OpenSubgroup Z, ∃! k, ArtinAllFieldsProofs.GroupRingCharacterSeparation.IsGood W m m' k := fun W =>
    ArtinAllFieldsProofs.GroupRingCharacterSeparation.existsUnique_good free m m' add smul prop unit W
  obtain ⟨κ, ⟨hadd, hyp431, hform⟩, huniq⟩ := ArtinAllFieldsProofs.GroupRingCharacterSeparation.dist_of_good m m' hgood
  refine ⟨κ, ⟨fun U U' hU hU' hd => hadd U U' hU.compact hU.isOpen hU'.compact hU'.isOpen hd, hyp431, hform⟩, ?_⟩
  rintro κ2 ⟨hd2, hj2, hf2⟩
  exact huniq κ2 ⟨fun U U' hUc hUo hU'c hU'o hd => hd2 U U' ⟨hUc, hUo, Set.subset_univ _⟩ ⟨hU'c, hU'o, Set.subset_univ _⟩ hd, hj2, hf2⟩

end ArtinAllFieldsProofs.CentralActionTwist
