import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertGlobalPointDensity
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ConjugateCompletionIso ArtinGaloisProofs.a12_lift

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem global_point (g : GlobalChoices k) (N : ℕ) (v : (places k).V) (hs : ¬ (places k).split v)
    (y : Matrix (Fin N) (Fin N) (g.Qi v hs).x.K) (hy : (g.Qi v hs).InLocalSymmetricSpace y) :
    ∃ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s ∧ (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w s).val = y ∧
      (∀ w : RamanujanSelberg.Pl k, w ≠ (g.Qi v hs).w → ArtinGalois.AutomorphicAnalyticInputs.cpt w s = 1) ∧ ∀ w, ArtinGalois.SliceCentralCharacter.cI w s = 1 := by
  have hw : (g.Qi v hs).w = v.1 := (g.hi v hs).1
  have hcw : conjOf (g.Qi v hs).w = (g.Qi v hs).w := by
    rw [hw]; by_contra h; exact hs h
  have hσ : ∀ q : (g.Qi v hs).w.adicCompletion k,
      (g.Qi v hs).σ q = E (g.Qi v hs).w (cst hcw.symm q) := by
    intro q
    have := ext_cont (K := k) (a := (g.Qi v hs).w) (b := (g.Qi v hs).w) (g.Qi v hs).σ.toRingHom
      ((E (g.Qi v hs).w).toRingHom.comp (cst hcw.symm).toRingHom) (g.Qi v hs).cont
      ((E_cont _).comp (cst_cont _)) (fun a => by
        simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.coe_comp, Function.comp_apply]
        rw [(g.Qi v hs).ext, g.hG, cst_alg, E_alg])
    exact congrArg (fun f : _ →+* _ => f q) this
  have hy' : y * (g.Qi v hs).entrywiseConjugate y = 1 := hy
  set z : GL (Fin N) ((g.Qi v hs).w.adicCompletion k) :=
    ⟨y, (g.Qi v hs).entrywiseConjugate y, hy', mul_eq_one_comm.mp hy'⟩ with hz
  have hbar : ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w (g.bar (RamanujanSelberg.finitePlaceEmbedding (g.Qi v hs).w z)) =
      Matrix.GeneralLinearGroup.map (g.Qi v hs).σ.toRingHom z := by
    rw [cpt_bar]
    refine Units.ext (Matrix.ext fun i j => ?_)
    change E (g.Qi v hs).w (((RamanujanSelberg.finitePlaceEmbedding (g.Qi v hs).w z).val i j).2 (conjOf (g.Qi v hs).w)) =
      (g.Qi v hs).σ (z.val i j)
    rw [finiteAdele_apply_eq_cast hcw.symm, ← cpt_val, cpt_jFin_self, hσ]
  refine ⟨RamanujanSelberg.finitePlaceEmbedding (g.Qi v hs).w z, ?_, ?_, fun w h => cpt_jFin_ne h z, fun w => infiniteComponent_eq_one_of_trivial (trivialInfinitePart_jFin _ _) w⟩
  · change _ * g.bar _ = 1
    apply G_ext
    · have h2 : PI (g.bar (RamanujanSelberg.finitePlaceEmbedding (g.Qi v hs).w z)) := by rw [bar_jFin]; exact trivialInfinitePart_jFin _ _
      exact (trivialInfinitePart_mul (trivialInfinitePart_jFin _ _) h2).trans trivialInfinitePart_one.symm
    · intro t
      rw [map_mul, map_one]
      by_cases ht : t = (g.Qi v hs).w
      · subst ht
        rw [cpt_jFin_self, hbar]
        exact Units.ext hy'
      · rw [cpt_jFin_ne ht, one_mul, bar_jFin, cpt_jFin_ne (by rwa [hcw])]
  · rw [cpt_jFin_self]

end ArtinGaloisProofs.InertGlobalPointDensity

theorem ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.inSDense_holds : ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.InSDense := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.InSDense
  intro k _ _ g N v h y hy
  exact ArtinGaloisProofs.InertGlobalPointDensity.global_point g N v h y hy
