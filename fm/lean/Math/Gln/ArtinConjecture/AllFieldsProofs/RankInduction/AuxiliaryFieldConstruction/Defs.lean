import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
noncomputable section
namespace ArtinAllFieldsProofs.AuxiliaryFieldChoice
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

structure PlainI (M : PField p) : Prop where
  mu : ∀ s ∈ M.fixingSubgroup, (p : ℤ_[p]) ∣ epsL s - 1
  ex : ∃ s ∈ M.fixingSubgroup, HasDeg s 0 ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1

def IsUnifL (𝒦 : PField p) (π : PadicAlgCl p) : Prop :=
  π ∈ 𝒦 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ y ∈ 𝒦, ‖y‖ < 1 → ‖y‖ ≤ ‖π‖

structure KPlainAt (𝒦 : PField p) (x : PadicHodge.Fl p) : Prop extends Plain 𝒦 where
  kummer : ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s 0 ∧ PadicHodge.σF s x = x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1

def ExInt (M : PField p) : Prop := ∀ (κ : ℕ) (α : PadicAlgCl p), α ∈ M → ‖α‖ ≤ 1 →
  ∃ β ∈ M, ∃ (r : PadicHodge.Ainf p) (d : PadicHodge.BdRPlus p), ‖β - α‖ ≤ ‖(p : PadicAlgCl p)‖ ∧ PadicHodge.G.fD p β = PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d

structure CompatibleRootsHypotheses (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) : Prop where
  unif : π = p ∨ IsUnifL 𝒦 π
  untilt : ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])
  plain : KPlainAt 𝒦 x

structure IsPlainTowerUnion (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (M : PField p) : Prop where
  le : 𝒦 ≤ M
  plain : PlainI M
  towers : ∀ y ∈ M, ∃ 𝒦' : PField p, IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ 𝒦' ≤ M ∧ y ∈ 𝒦'
  fix : ∀ s ∈ M.fixingSubgroup, PadicHodge.σF s x = x
  roots : ∃ r : ℕ → PadicAlgCl p, r 1 = π ∧ (∀ m, 0 < m → r m ∈ M) ∧ ∀ m d, 0 < m → 0 < d → r (m * d) ^ d = r m

structure Dense5 (x : PadicHodge.Fl p) (M : PField p) : Prop where
  DenseInCoefficientPoints : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], PadicHodge.Coef p A → ∀ y : PadicHodge.BdRPlusWithCoefficients p A,
    (∀ s ∈ M.fixingSubgroup, PadicHodge.gD A s y = y) → ∀ κ m : ℕ, ∃ y' : PadicHodge.BdRPlusWithCoefficients p A,
      PadicHodge.Smooth (fun g => PadicHodge.gD A g) y' ∧ (∀ s ∈ M.fixingSubgroup, PadicHodge.gD A s y' = y') ∧ PadicHodge.IsSmallInDeRham p A κ m (y - y')
  tm : ∀ κ m : ℕ, ∃ a ∈ M, ∃ (r : PadicHodge.Ainf p) (d : PadicHodge.BdRPlus p),
    PadicHodge.aD p (PadicHodge.tm x) - PadicHodge.G.fD p a = (p : PadicHodge.BdRPlus p) ^ m * PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d

def Lemma5 : Prop := ∀ (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p), CompatibleRootsHypotheses 𝒦 π x →
  ∃ M : PField p, IsPlainTowerUnion 𝒦 π x M ∧ Dense5 x M

end ArtinAllFieldsProofs.AuxiliaryFieldChoice
