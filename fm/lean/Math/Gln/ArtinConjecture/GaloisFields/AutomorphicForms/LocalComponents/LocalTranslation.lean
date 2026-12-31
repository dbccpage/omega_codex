import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalInvarianceHypotheses
import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalPeriods.RightTranslates
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.IrreducibleTensor
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain DworkFamily.St
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalRightTranslateFactorization
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a12_lift ArtinGaloisProofs.ConjugateCompletionIso

variable {k : Fld} [NumberField k] [IsCMField k]

theorem sig_eq (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (hcw : conjOf (g.Qi v h).w = (g.Qi v h).w)
    (q : (g.Qi v h).w.adicCompletion k) : (g.Qi v h).σ q = E (g.Qi v h).w (cst hcw.symm q) := by
  have := ext_cont (K := k) (a := (g.Qi v h).w) (b := (g.Qi v h).w) (g.Qi v h).σ.toRingHom
    ((E (g.Qi v h).w).toRingHom.comp (cst hcw.symm).toRingHom) (g.Qi v h).cont
    ((E_cont _).comp (cst_cont _)) (fun a => by
      simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.coe_comp, Function.comp_apply]
      rw [(g.Qi v h).ext, g.hG, cst_alg, E_alg])
  exact congrArg (fun f : _ →+* _ => f q) this

theorem localInclusion_map_mem_baseFieldSubgroup (g : GlobalChoices k) {N : ℕ} (v : (places k).V) (h : ¬ (places k).split v) (a : (g.Qi v h).y.G N) :
    RamanujanSelberg.finitePlaceEmbedding (g.Qi v h).w (Matrix.GeneralLinearGroup.map (g.Qi v h).e.f a) ∈ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g N := by
  have hcw : conjOf (g.Qi v h).w = (g.Qi v h).w := by
    rw [(g.hi v h).1]; by_contra hh; exact h hh
  apply mem_fixedGroup_of_bar_eq
  rw [bar_jFin, jFin_cast hcw]
  congr 1
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hij : (g.Qi v h).σ ((g.Qi v h).e.f (a.val i j)) = (g.Qi v h).e.f (a.val i j) :=
    ((g.Qi v h).fix _).2 ⟨_, rfl⟩
  rw [sig_eq g v h hcw] at hij
  change cst hcw ((E (g.Qi v h).w).symm ((g.Qi v h).e.f (a.val i j))) = _
  rw [(RingEquiv.symm_apply_eq _).mpr hij.symm, cst_cst]
  rfl

theorem whittakerCoefficient_rightTranslate_apply (g : GlobalChoices k) {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (y x : RamanujanSelberg.G k N) :
    (g.Z N).WhittakerCoefficientAt (ArtinGalois.AutomorphicHeckeAnalysis.Lo.rt φ y) x = (g.Z N).WhittakerCoefficientAt φ (x * y) := by
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.Fix.WhittakerCoefficientAt ArtinGalois.AutomorphicHeckeAnalysis.Lo.rt
  simp only [mul_assoc]

theorem whittakerFactorization_rightTranslate (g : GlobalChoices k) {N : ℕ} {φ : RamanujanSelberg.G k N → ℂ} {Wi : ArtinGalois.AutomorphicHeckeAnalysis.Mz.ArF k N}
    {Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ} (hF : ArtinGalois.AutomorphicHeckeAnalysis.Mz.WhittakerFactorsOverFinitePlaces g φ Wi Wf)
    (w : RamanujanSelberg.Pl k) (b : GL (Fin N) (w.adicCompletion k)) :
    ArtinGalois.AutomorphicHeckeAnalysis.Mz.WhittakerFactorsOverFinitePlaces g (ArtinGalois.AutomorphicHeckeAnalysis.Lo.rt φ (RamanujanSelberg.finitePlaceEmbedding w b)) Wi (Function.update Wf w (fun z => Wf w (z * b))) := by
  intro x
  rw [whittakerCoefficient_rightTranslate_apply, hF (x * RamanujanSelberg.finitePlaceEmbedding w b)]
  congr 1
  · congr 1
    funext u
    rw [ArtinGaloisProofs.WhittakerRightTranslates₂.archimedeanComponent_mul, ArtinGaloisProofs.a12_lift.infiniteComponent_eq_one_of_trivial (trivialInfinitePart_jFin w b), mul_one]
  · refine finprod_congr fun t => ?_
    rw [map_mul]
    by_cases ht : t = w
    · subst ht
      rw [Function.update_self, cpt_jFin_self]
    · rw [Function.update_of_ne ht, cpt_jFin_ne ht, mul_one]

end ArtinGaloisProofs.LocalRightTranslateFactorization

open ArtinGaloisProofs.LocalRightTranslateFactorization in
theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.trLoc_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.TrLoc := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.TrLoc
  intro k _ _ g n E₀ Tw i τ φ Wi Wf v h a hI _ hF
  exact ⟨_, localInclusion_map_mem_baseFieldSubgroup g v h a, ArtinGaloisProofs.WhittakerRightTranslates₂.inSp_rightTranslate ArtinGalois.BaseChangeLemmaOfInputs.sphericalCuspFormTranslateClaim_holds hI _,
    whittakerFactorization_rightTranslate g hF _ _⟩
