import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.ChainDecomposition.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p n M Q q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {N : ℕ} (X : Side p K) {S : Set (Pl K)}

theorem isSum [IsSt p R] {B : Blk n M K} (le : B.V ⊆ S) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (h : IsChar p S δ) (pos : n ≠ 0) :
    IsSum S B (lowChainFunctor X S B (Fin.init δ)) ∧ IsSum S B (highChainRestrictionKernel X S B δ) ∧ ∀ 𝔈, IsSum S B (highChainFunctor X S B δ 𝔈) :=
  have high := ArtinAllFieldsProofs.CoefficientDirectSum.isRel_tor (X := X) (B := B) (C := ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩) (ι := Fin.castSucc) h.lev.finite h.nil h.smooth le
  have low := ArtinAllFieldsProofs.CoefficientDirectSum.isRel_tor (X := X) (B := B) (C := B) (δ := Fin.init δ) (ι := id) h.lev.finite h.nil (fun i => h.smooth i.castSucc) le
  ⟨ArtinAllFieldsProofs.CoefficientDirectSum.isSum_chains low _, ArtinAllFieldsProofs.CoefficientDirectSum.isSum_ker high _, fun _ => ArtinAllFieldsProofs.CoefficientDirectSum.isSum_chains high _⟩

end ArtinAllFields.EF.BlockStep₂
