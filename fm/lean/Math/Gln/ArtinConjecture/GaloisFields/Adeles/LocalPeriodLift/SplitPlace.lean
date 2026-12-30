import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.PlaceEmbedding
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_lift
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ConjugateCompletionIso

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def HasLocalLiftAt (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (y : RamanujanSelberg.G k (2 * n + 1)) (H : RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  H ∈ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g (2 * n + 1) ∧ PI H ∧ (∀ t, t ≠ v.1 → t ≠ conjOf v.1 → ArtinGalois.AutomorphicAnalyticInputs.cpt t H = 1) ∧
    ∀ x : RamanujanSelberg.G k (2 * n + 1), ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 x = ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (H * y) →
      ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf v.1) x = ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf v.1) (H * y) →
      ∀ Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
        ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.locPer g v (ArtinGalois.AutomorphicHeckeAnalysis.Lo.shF Wf x) = ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.locPhi g v Wf (g.act 1 y)

theorem local_split (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (hs : (places k).split v) (y : RamanujanSelberg.G k (2 * n + 1)) :
    ∃ H, HasLocalLiftAt g n v y H := by
  have hw : (g.Qs v hs).w = v.1 := (g.hs v hs).1
  have hs' : conjOf v.1 ≠ v.1 := hs
  have hne : (g.Qs v hs).w ≠ conjOf (g.Qs v hs).w := by rw [hw]; exact fun e => hs' e.symm
  have hbX : g.bar (RamanujanSelberg.finitePlaceEmbedding (g.Qs v hs).w (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w y)⁻¹) =
      RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v hs).w)
        (Matrix.GeneralLinearGroup.map (E (g.Qs v hs).w).symm.toRingHom (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w y)⁻¹) :=
    bar_jFin g _ _
  refine ⟨RamanujanSelberg.finitePlaceEmbedding (g.Qs v hs).w (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w y)⁻¹ *
    g.bar (RamanujanSelberg.finitePlaceEmbedding (g.Qs v hs).w (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w y)⁻¹), ?_, ?_, ?_, ?_⟩
  · apply mem_fixedGroup_of_bar_eq; rw [bar_mul, bar_bar, hbX]; exact (jFin_comm hne _ _).symm
  · rw [hbX]; exact trivialInfinitePart_mul (trivialInfinitePart_jFin _ _) (trivialInfinitePart_jFin _ _)
  · intro t h1 h2
    rw [hbX, map_mul, cpt_jFin_ne (by rwa [hw]), cpt_jFin_ne (by rwa [hw]), one_mul]
  · intro x hx1 hx2 Wf
    rw [← hw] at hx1 hx2
    have c1 : ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w x = 1 := by
      rw [hx1, map_mul, map_mul, hbX, cpt_jFin_self, cpt_jFin_ne hne, mul_one, inv_mul_cancel]
    have c2 : ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf (g.Qs v hs).w) x =
        Matrix.GeneralLinearGroup.map (E (g.Qs v hs).w).symm.toRingHom (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w y)⁻¹ *
          ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf (g.Qs v hs).w) y := by
      rw [hx2, map_mul, map_mul, hbX, cpt_jFin_self, cpt_jFin_ne (Ne.symm hne), one_mul]
    unfold ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.locPer ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.locPhi
    rw [dif_pos hs, dif_pos hs]
    unfold ArtinGalois.EllipticWhittakerLocal.QS.SplitTestFunctionOfWhittaker
    congr 1
    · funext a
      change Wf _ (a * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w x) = Wf _ a
      rw [c1, mul_one]
    · funext a
      rw [ev_mul, conjugateWhittakerFunction_eq, conjugateWhittakerFunction_eq]
      change Wf _ (_ * ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf (g.Qs v hs).w) x) = _
      rw [c2]
      congr 1
      change _ = Matrix.GeneralLinearGroup.map (E (g.Qs v hs).w).symm.toRingHom
        (a * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v hs).w (y⁻¹ * 1 * g.bar y))
      rw [mul_one]
      simp only [map_mul, map_inv, cpt_bar, map_symm_map_completionEquiv]

end ArtinGaloisProofs.a12_lift
