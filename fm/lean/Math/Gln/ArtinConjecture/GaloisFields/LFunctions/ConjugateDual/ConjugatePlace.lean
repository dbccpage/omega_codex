import Gln.ArtinConjecture.GaloisFields.LFunctions.ConjugateDual.WeilDeligneDeterminant
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.DualRoots
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DualFrobeniusRoots₂
open LocalCorrespondence LocalCorrespondence.LF Matrix

def extOf {x y : LocalCorrespondence.LF} (e : x.K ≃+* y.K) (hc : Continuous e) : LocalCorrespondence.Ext x y where
  f := e.toRingHom
  cont := hc
  b := IsAlgClosure.equivOfEquiv x.Kb y.Kb e
  comm := fun a => IsAlgClosure.equivOfEquiv_algebraMap x.Kb y.Kb e a

theorem extOf_deg {x y : LocalCorrespondence.LF} (e : x.K ≃+* y.K) (hc : Continuous e) : (extOf e hc).deg = 1 := by
  unfold LocalCorrespondence.Ext.deg
  let _ := (extOf e hc).f.toAlgebra
  let L : x.K ≃ₗ[x.K] y.K :=
    { e.toAddEquiv with
      map_smul' := fun a b => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        show e (a * b) = _
        rw [map_mul]; rfl }
  rw [← L.finrank_eq, Module.finrank_self]

theorem claimC (hLLC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] {w : RamanujanSelberg.Pl k} {n : ℕ}
    (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) n) (hd : σ.IsDual τ)
    (ht : ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σ' τ) (Vd : LocalCorrespondence.WD (LocalCorrespondence.lf w) n) (hVd : (rr (LocalCorrespondence.lf w) n σ).IsDual Vd)
    (Φ : (LocalCorrespondence.lf w).W) (hΦ : deg Φ = -1) (Φ' : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W) (hΦ' : deg Φ' = -1) (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • (rr _ n σ').ρ Φ') (rr _ n σ').inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - c • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy := by
  obtain ⟨e, Tr, hc, -, hπ⟩ := ht
  set E := extOf e hc with hE
  have hdeg : E.deg = 1 := extOf_deg e hc
  have hq : (LocalCorrespondence.lf w).q = (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).q := (ArtinGaloisProofs.g1true.absNorm_conjOf w).symm
  have hres : LocalCorrespondence.WD.IsRes E (rr _ n σ') (rr _ n τ) :=
    (((hLLC.2.2.2.2.2.2 a ε rr hL).2 _ _ E).2 hdeg).2 n σ' τ Tr hπ
  obtain ⟨X, hN, hρ⟩ := hres
  have huniq := hLLC.2.1.2.1 _ _ E
  obtain ⟨f, hf, hex⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex E
  have hf1 : f = 1 := by
    have h2 : 2 ≤ (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).q := q_gt _
    have : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).q ^ f = (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).q ^ 1 := by rw [pow_one, ← hf, hq]
    exact Nat.pow_right_injective h2 this
  subst hf1
  have hex1 : ∀ w' : (LocalCorrespondence.lf w).W, ∃ w0 : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W, E.Im w' w0 ∧ deg w0 = deg w' := fun w' => by
    obtain ⟨w0, h0, hd0⟩ := hex w'
    exact ⟨w0, h0, by rw [hd0]; simp⟩
  obtain ⟨w0, hi0, hd0⟩ := hex1 Φ
  have h1 : ∀ w' : (LocalCorrespondence.lf w).W, deg w' = 0 → ∃ w0 : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W, deg w0 = 0 ∧
      (rr _ n τ).ρ w' * X.val = X.val * (rr _ n σ').ρ w0 := fun w' hw' => by
    obtain ⟨w0, h0, hd⟩ := hex1 w'
    exact ⟨w0, hd.trans hw', hρ w' w0 h0⟩
  have h2 : ∀ w0 : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W, deg w0 = 0 → ∃ w' : (LocalCorrespondence.lf w).W, deg w' = 0 ∧
      (rr _ n τ).ρ w' * X.val = X.val * (rr _ n σ').ρ w0 := fun w0 hw0 => by
    obtain ⟨w', hi⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj E hdeg hq w0
    obtain ⟨w1, hi1, hd1⟩ := hex1 w'
    have : w1 = w0 := (huniq w').unique hi1 hi
    subst this
    exact ⟨w', hd1.symm.trans hw0, hρ w' w1 hi⟩
  have step1 := transfer (rr _ n σ') (rr _ n τ) X hN h1 h2 Φ w0 (hρ Φ w0 hi0) c
  have step2 := frob_indep (rr _ n σ') (show deg w0 = deg Φ' by rw [hd0, hΦ, hΦ']) c
  have hdual : (rr _ n σ).IsDual (rr _ n τ) := hL.2.2.dual _ n σ τ hd
  have step3 := iso_detOn (ArtinGaloisProofs.LocalParameterResInd.dual_uniq hdual hVd) Φ c
  rw [step3, step1, step2]

end ArtinGaloisProofs.DualFrobeniusRoots₂
