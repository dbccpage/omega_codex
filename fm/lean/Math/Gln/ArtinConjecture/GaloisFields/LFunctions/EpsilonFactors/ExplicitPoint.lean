import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.UnitaryTwistComponents
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedLocalComponents

theorem gen_of (hG : ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.GenPt) {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]
    {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    {r : ℕ} (c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r) (i : Fin c.1) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec}
    (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr) (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (c.2.1 i).out.1.n)
    (hσ : ArtinGalois.Aut.Loc w (c.2.1 i).out.1.φ σ) : σ.Generic := by
  have hf : ArtinGalois.Aut.Sph (c.2.1 i).out.1.φ := (c.2.1 i).out.2.1
  have hpos := (c.2.1 i).out.1.pos
  let c' : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) (c.2.1 i).out.1.n :=
    ⟨⟨1, by omega⟩, ⟨fun _ => c.2.1 i, by
      show ∑ _a : Fin 1, (c.2.1 i).out.1.n = (c.2.1 i).out.1.n
      simp⟩⟩
  have hP := ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.pt_S0 T c' (fun _ => 0)
  have hL : ArtinGalois.Aut.Loc w (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist (c.2.1 i).out.1 (-0)).φ σ := localComponent_trivialTwist _ hf hσ
  refine (hG k k' L K hS T _ c' (fun _ => 0) _ hP a ε rr hr w σ
    ⟨fun _ => rr _ _ σ, fun _ => ⟨σ, hL, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_refl _⟩, ?_⟩).1
  refine ⟨by show (c.2.1 i).out.1.n = ∑ _a : Fin 1, (c.2.1 i).out.1.n; simp,
    fun _ => (1 : Matrix (Fin (c.2.1 i).out.1.n) (Fin (c.2.1 i).out.1.n) ℂ), ?_, fun _ => ⟨?_, fun g => ?_⟩⟩
  · refine eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem ⟨0, Nat.one_pos⟩ ⟨v, ?_⟩
    show Matrix.mulVec (1 : Matrix (Fin (c.2.1 i).out.1.n) (Fin (c.2.1 i).out.1.n) ℂ) v = v
    simp
  · show (rr (LocalCorrespondence.lf w) _ σ).N * 1 = 1 * (rr (LocalCorrespondence.lf w) _ σ).N
    rw [Matrix.mul_one, Matrix.one_mul]
  · have h1 : ∀ j, LocalCorrespondence.LF.nrm ((((ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.S0 T c' (fun _ => 0)).x j : ℝ)) : ℂ) g = 1 := fun j => by
      simp [LocalCorrespondence.LF.nrm, ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.S0]
    rw [h1]
    show (rr (LocalCorrespondence.lf w) _ σ).ρ g * 1 = (1 : ℂ) • (1 * (rr (LocalCorrespondence.lf w) _ σ).ρ g)
    rw [Matrix.mul_one, Matrix.one_mul, one_smul]

end ArtinGaloisProofs.TwistedLocalComponents

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.explPt_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.ExplPt := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.ExplPt
  intro hG k _ _ k' L K _ _ hS T r c w a ε rr hr
  have hf : ∀ i, ArtinGalois.Aut.Sph (c.2.1 i).out.1.φ := fun i => (c.2.1 i).out.2.1
  choose σ hσ using fun i => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex (c.2.1 i).out.1 (hf i) w
  refine ⟨Complex.I, fun i => (c.2.1 i).out.1.n, σ,
    fun i => ⟨(c.2.1 i).out.1.pos, ArtinGaloisProofs.TwistedLocalComponents.gen_of hG T c i hr w (σ i) (hσ i)⟩, fun t => ?_⟩
  let τ : ∀ i, LocalCorrespondence.Irr (LocalCorrespondence.lf w) (c.2.1 i).out.1.n := fun i => ArtinGaloisProofs.F8B_tw.twIrr (σ i)
    (ArtinGaloisProofs.CuspFormCharacterTwist.cw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-(t i))) w)
    (ArtinGaloisProofs.CuspFormCharacterTwist.isOpen_setOf_cw_det_eq_one (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-(t i))) w _)
  have hn : r = ∑ i, (c.2.1 i).out.1.n := c.2.2.symm
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.LocalParameterResInd.sum_ex (x := LocalCorrespondence.lf w) (fun i => rr (LocalCorrespondence.lf w) _ (τ i)) hn
  choose Y hY1 hY2 using fun i => hr.2.2.tw (LocalCorrespondence.lf w) _ (σ i) (τ i) _
    (ArtinGaloisProofs.CuspFormCharacterTwist.continuous_localCharacter₂ (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-(t i))) w) ⟨LinearEquiv.refl ℂ (σ i).V, fun g y => rfl⟩
  refine ⟨ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.S0 T c t, V, ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.pt_S0 T c t,
    ⟨fun i => rr (LocalCorrespondence.lf w) _ (τ i), fun i => ⟨τ i, ArtinGaloisProofs.TwistedLocalComponents.localComponent_unitaryTwist _ (hf i) (t i) (hσ i),
      ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_refl _⟩, ?_⟩, ?_⟩
  · have h0 : (fun i => (((ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.S0 T c t).x i : ℝ) : ℂ)) = 0 := by
      funext i
      simp [ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.S0]
    rw [h0]
    exact hV
  · refine ArtinGaloisProofs.TwistedLocalComponents.sum_tw _ _ _ V hV Y hY1 fun i g => ?_
    rw [hY2 i g, ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.normCharacter_localComponent_artin hr.1 (t i) w g]
