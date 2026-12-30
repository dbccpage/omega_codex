import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.SplitPlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_lift
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ConjugateCompletionIso

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem local_inert (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (hs : ¬ (places k).split v) (y : RamanujanSelberg.G k (2 * n + 1)) :
    ∃ H, HasLocalLiftAt g n v y H := by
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
  have hbarY : ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w (g.bar y) =
      Matrix.GeneralLinearGroup.map (g.Qi v hs).σ.toRingHom (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y) := by
    rw [cpt_bar]
    refine Units.ext (Matrix.ext fun i j => ?_)
    change E (g.Qi v hs).w ((y.val i j).2 (conjOf (g.Qi v hs).w)) = (g.Qi v hs).σ ((y.val i j).2 (g.Qi v hs).w)
    rw [finiteAdele_apply_eq_cast hcw.symm, hσ]
  have hact : (g.Qi v hs).act 1 (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y).val =
      (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w (g.act 1 y)).val := by
    unfold ArtinGalois.EllipticWhittakerLocal.QL.act GlobalChoices.act
    rw [map_mul, map_mul, map_inv, map_one, hbarY, Units.val_mul, Units.val_mul, Units.val_one, Matrix.coe_units_inv]
    rfl
  have hex : ∃ g0 : (g.Qi v hs).x.G (2 * n + 1), (g.Qi v hs).act 1 g0.val =
      (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w (g.act 1 y)).val := ⟨_, hact⟩
  have e0 : (g.Qi v hs).act 1 hex.choose.val = (g.Qi v hs).act 1 (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y).val :=
    hex.choose_spec.trans hact.symm
  have hG : hex.choose⁻¹ * Matrix.GeneralLinearGroup.map (g.Qi v hs).σ.toRingHom hex.choose =
      (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y)⁻¹ *
        Matrix.GeneralLinearGroup.map (g.Qi v hs).σ.toRingHom (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.coe_units_inv]
    unfold ArtinGalois.EllipticWhittakerLocal.QL.act at e0
    rw [Matrix.mul_one, Matrix.mul_one] at e0
    exact e0
  have hm : Matrix.GeneralLinearGroup.map (g.Qi v hs).σ.toRingHom (hex.choose * (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y)⁻¹) =
      hex.choose * (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y)⁻¹ := by
    have h1 : Matrix.GeneralLinearGroup.map (g.Qi v hs).σ.toRingHom hex.choose = hex.choose *
        ((ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y)⁻¹ *
          Matrix.GeneralLinearGroup.map (g.Qi v hs).σ.toRingHom (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y)) := by
      rw [← hG, mul_inv_cancel_left]
    rw [map_mul, map_inv, h1]; group
  refine ⟨RamanujanSelberg.finitePlaceEmbedding (g.Qi v hs).w (hex.choose * (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w y)⁻¹), ?_, trivialInfinitePart_jFin _ _, ?_, ?_⟩
  · apply mem_fixedGroup_of_bar_eq
    rw [bar_jFin, jFin_cast hcw]
    congr 1
    refine Units.ext (Matrix.ext fun i j => ?_)
    have hij := congrArg (fun z : GL (Fin (2 * n + 1)) ((g.Qi v hs).w.adicCompletion k) => z.val i j) hm
    change (g.Qi v hs).σ _ = _ at hij
    rw [hσ] at hij
    change cst hcw ((E (g.Qi v hs).w).symm _) = _
    rw [(RingEquiv.symm_apply_eq _).mpr hij.symm, cst_cst]
  · intro t h1 h2
    exact cpt_jFin_ne (show t ≠ (g.Qi v hs).w by rwa [hw]) _
  · intro x hx1 hx2 Wf
    rw [← hw] at hx1
    have c1 : ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w x = hex.choose := by
      rw [hx1, map_mul, cpt_jFin_self, inv_mul_cancel_right]
    unfold ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.locPer ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.locPhi
    rw [dif_neg hs, dif_neg hs]
    unfold ArtinGalois.EllipticWhittakerLocal.QL.InertTestFunctionOfWhittaker
    rw [dif_pos hex]
    unfold ArtinGalois.EllipticWhittakerLocal.QL.tr
    congr 1
    funext a
    change Wf _ (a * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v hs).w x) = _
    rw [c1]

end ArtinGaloisProofs.a12_lift
