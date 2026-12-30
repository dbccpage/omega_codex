import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.ArchimedeanDual
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityUnderTwist

theorem cast_dualP {p q : WeilDeligneTheory.Pt} (h : p = q) (y : WeilDeligneTheory.Par p) :
    h ▸ SymmetricPowerDeduction.Loc.dualP y = SymmetricPowerDeduction.Loc.dualP (h ▸ y) := by subst h; rfl

theorem finPar_dual {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K)
    (v : RamanujanSelberg.Pl K) {n : ℕ} (V U : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)) (h : WeilDeligneDictionary.FinPar σ v V φ)
    (hd : V.IsDual U) : WeilDeligneDictionary.FinPar σ v U (SymmetricPowerDeduction.Loc.dualP φ) := by
  intro M hM hE
  rw [(WeilDeligneDictionary.Fin1.pDual _ M n V U).1 hd, cast_dualP, h M hM hE]

theorem famPar_dual (hW : ArchimedeanWeilGroup.W4a) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
    (σ : k ≃+* K) {n : ℕ} (π' : AutomorphicRepresentationsGL.Cusp k (Fin n)) (ψ ψd : AutomorphicRepresentation.Fam K n)
    (h : AutomorphicRepComparison.FamPar σ ψ (AutomorphicRepComparison.famC π')) (hd : CompletedLFunctionResults.IsDualParameterFamily ψ ψd) : AutomorphicRepComparison.FamPar σ ψd (AutomorphicRepComparison.famC π'.dual) := by
  refine ⟨fun v => ?_, fun τ => ?_⟩
  · have e : π'.dual.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) = SymmetricPowerDeduction.Loc.dualP (π'.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v))) :=
      (LocalCoefficients.Det.parOps S n (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) π').1
    show WeilDeligneDictionary.FinPar σ v (ψd.fin v) (π'.dual.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)))
    rw [e]
    exact finPar_dual σ v _ _ _ (h.1 v) (hd.1 v)
  · have hL := LocalCoefficients.locInf k n π'
    exact infPar_dual hW σ τ (ψ.inf τ) (ψd.inf τ) _ _ (h.2 τ) (hd.2 τ) (fun w => (hL.1 w).2.1) (fun w => (hL.2 w).2.1)
end ArtinGaloisProofs.CompatibilityUnderTwist
