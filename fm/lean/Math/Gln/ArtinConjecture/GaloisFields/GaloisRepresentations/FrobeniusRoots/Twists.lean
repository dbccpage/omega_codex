import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.InertiaInvariants
import Gln.ArtinConjecture.GaloisFields.LFunctions.KatzComparison.CuspFormTwist
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.TwistExistence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.RootsOfSum
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.a12_b41 (InertiaInvariantFrobeniusRoots RF_eq_of_iso frobenius_RF_eq_of_deg_eq_neg_one RF_eq_charpoly_roots_of_unramified RF_eq_sum_of_isSum)

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem loc_transfer {n : ℕ} {φ ψ : RamanujanSelberg.G k n → ℂ} (hψ : ArtinGalois.Aut.Sph ψ)
    (h : ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u ψ a → RamanujanSelberg.Sat u φ a) {w : RamanujanSelberg.Pl k} {σ : LocalCorrespondence.Irr (lf w) n}
    (hL : ArtinGalois.Aut.Loc w φ σ) : ArtinGalois.Aut.Loc w ψ σ := by
  obtain ⟨-, T, hT, heq, him⟩ := hL
  refine ⟨hψ, T, hT, heq, fun y hy => ⟨(him y hy).1, ?_⟩⟩
  filter_upwards [(him y hy).2, h] with u h1 h2 a ha
  exact h1 a (h2 a ha)

theorem cpow_real_zpow {q : ℝ} (hq : 0 < q) (d : ℤ) (s : ℂ) :
    (((q ^ d : ℝ)) : ℂ) ^ s = (q : ℂ) ^ ((d : ℂ) * s) := by
  rw [Complex.ofReal_zpow, ← Complex.cpow_intCast, ← Complex.cpow_mul] <;>
    rw [← Complex.ofReal_log hq.le] <;> simp [Real.pi_pos.le]
  exact Real.pi_pos

theorem normCharacter_localComponent_artin {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (t : ℝ) (w : RamanujanSelberg.Pl k) (g : (lf w).W) :
    ((ArtinGaloisProofs.CuspFormCharacterTwist.cw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w (a (lf w) g) : ℂˣ) : ℂ) =
      LocalCorrespondence.LF.nrm ((t : ℂ) * I) g := by
  rw [ArtinGaloisProofs.CuspFormCharacterTwist.coe_localCharacter_apply]
  erw [ArtinGaloisProofs.IdeleNormCharacters₂.chi_local_unit_eq_norm_cpow]
  have hn : ‖((a (lf w) g : (lf w).Kˣ) : (lf w).K)‖ = ((lf w).q : ℝ) ^ LocalCorrespondence.LF.deg g := (ha (lf w)).2.1 g
  erw [hn]
  have hq : (0 : ℝ) < ((lf w).q : ℝ) := by exact_mod_cast (ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt (lf w)).bot_lt
  rw [cpow_real_zpow hq]
  unfold LocalCorrespondence.LF.nrm
  push_cast
  ring_nf

theorem frobeniusRoots_twist {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr) (t : ℝ) {w : RamanujanSelberg.Pl k} {n : ℕ}
    (σ : LocalCorrespondence.Irr (lf w) n) (Φ : (lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    InertiaInvariantFrobeniusRoots (rr _ n (ArtinGaloisProofs.F8B_tw.twIrr σ (ArtinGaloisProofs.CuspFormCharacterTwist.cw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w)
      (ArtinGaloisProofs.CuspFormCharacterTwist.isOpen_setOf_cw_det_eq_one (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w n))) Φ =
      (InertiaInvariantFrobeniusRoots (rr _ n σ) Φ).map (fun α => α * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-((t : ℂ) * I))) := by
  obtain ⟨Y, hY1, hY2⟩ := hr.2.2.tw (lf w) n σ (ArtinGaloisProofs.F8B_tw.twIrr σ _ _) _
    (ArtinGaloisProofs.CuspFormCharacterTwist.continuous_localCharacter₂ (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w) ⟨LinearEquiv.refl ℂ σ.V, fun g y => rfl⟩
  have hsum : LocalCorrespondence.WD.IsSum (fun _ : Fin 1 => rr _ n σ) (fun _ => (t : ℂ) * I)
      (rr _ n (ArtinGaloisProofs.F8B_tw.twIrr σ (ArtinGaloisProofs.CuspFormCharacterTwist.cw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w)
        (ArtinGaloisProofs.CuspFormCharacterTwist.isOpen_setOf_cw_det_eq_one (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w n))) := by
    refine ⟨by simp, fun _ => Y.val, ?_, fun _ => ⟨hY1, fun g => ?_⟩⟩
    · rw [iSup_const]
      exact LinearMap.range_eq_top.2 fun v => ⟨Matrix.mulVec (Y⁻¹).val v, by simp [Matrix.mulVec_mulVec]⟩
    · rw [hY2, normCharacter_localComponent_artin hr.1 t w g]
  rw [RF_eq_sum_of_isSum hsum Φ, Fin.sum_univ_one]
  refine Multiset.map_congr rfl fun α _ => ?_
  have hq : ((RamanujanSelberg.q w : ℝ) : ℂ) = ((lf w).q : ℂ) := by simp [RamanujanSelberg.q, LocalCorrespondence.LF.q]
  rw [hq, mul_comm]
  unfold LocalCorrespondence.LF.nrm
  rw [hΦ]
  congr 2
  push_cast
  ring

theorem near_n (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) (h : ArtinGalois.Pair.Near f g) :
    f.n = g.n := by
  have : Infinite (RamanujanSelberg.Pl k) := SymplecticTransfer.infPl
  have H : ∀ᶠ u : RamanujanSelberg.Pl k in Filter.cofinite, f.n = g.n := by
    filter_upwards [(h : ∀ᶠ u in Filter.cofinite, _), hf, hg] with u hu ⟨a, ha⟩ ⟨b, hb⟩
    have e : a = b := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hb)
      fun m hm => by
        have := hu m hm
        simp only [ArtinGalois.Pair.cuspFormDatum] at this
        rwa [ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne ha, ArtinGaloisProofs.e_tw.sat_eq g.cusp.ne hb] at this
    rw [← ha.1, ← hb.1, e]
  obtain ⟨u, hu⟩ := H.exists
  exact hu

theorem cw_normCharacter_uniformizer (t : ℝ) (u : RamanujanSelberg.Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif u ϖ) :
    ((ArtinGaloisProofs.CuspFormCharacterTwist.cw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) u ϖ : ℂˣ) : ℂ) =
      ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (((-t : ℝ) : ℂ) * I) := by
  rw [ArtinGaloisProofs.CuspFormCharacterTwist.coe_localCharacter_apply, ArtinGaloisProofs.IdeleNormCharacters₂.chi_local_unit_eq_norm_cpow, SymplecticTransfer.norm_of_val u hϖ]
  have hq : (0 : ℝ) < SymplecticTransfer.qv u := by
    have := ArtinGaloisProofs.WeakTransferDataEquality.q_pos u
    simpa [SymplecticTransfer.qv, RamanujanSelberg.q] using this
  rw [cpow_real_zpow hq]
  have e : (SymplecticTransfer.qv u : ℂ) = ((RamanujanSelberg.q u : ℝ) : ℂ) := by simp [SymplecticTransfer.qv, RamanujanSelberg.q]
  rw [e]
  congr 1
  push_cast
  ring

theorem block (X2 : ArtinGalois.TopN2.X2) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (t : ℝ) (g : RamanujanSelberg.Form k) (hg : ArtinGalois.Aut.Sph g.φ)
    (hN : ArtinGalois.Pair.Near g (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-t))) (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (lf w) g.n)
    (hL : ArtinGalois.Aut.Loc w g.φ σ) (Φ : (lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    InertiaInvariantFrobeniusRoots (rr _ _ σ) Φ = (ArtinGalois.PW.roots f w).map (fun α => α * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-((t : ℂ) * I))) := by
  have hn : g.n = f.n := near_n g (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-t)) hg (ArtinGaloisProofs.AdmissiblePointExistence.spherical_twist₂ f (-t) hf) hN
  obtain ⟨gn, gpos, gφ, gc⟩ := g
  simp only at hn hg hL σ
  subst hn
  obtain ⟨σf, hσf⟩ := ArtinGalois.TopN3.nLocEx2_holds X2 L2 k f.n f.φ w f.cusp hf
  have hτ := ArtinGaloisProofs.CuspFormCharacterTwist.tw_loc (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) f.cusp hσf
  have hrel : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u gφ b →
      RamanujanSelberg.Sat u (ArtinGaloisProofs.CuspFormCharacterTwist.tw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) f.φ) b := by
    filter_upwards [(hN : ∀ᶠ u in Filter.cofinite, _), hf, ArtinGaloisProofs.AdmissiblePointExistence.eventually_satake_twist₂ f (-t),
      ArtinGaloisProofs.CuspFormCharacterTwist.sat_tw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) f.φ] with u hu ⟨b0, hb0⟩ htw hst b hb
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif u
    have h1 := htw b0 hb0
    have h2 := hst ϖ hϖ b0 hb0
    have e : b = b0.map fun z => ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (((-t : ℝ) : ℂ) * I) * z :=
      ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero gc.ne hb)
        (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-t)).cusp.ne h1) fun m hm => by
          have := hu m hm
          simp only [ArtinGalois.Pair.cuspFormDatum] at this
          rwa [ArtinGaloisProofs.e_tw.sat_eq gc.ne hb, ArtinGaloisProofs.e_tw.sat_eq (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-t)).cusp.ne h1] at this
    rw [e]
    simp only [cw_normCharacter_uniformizer t u hϖ] at h2
    exact h2
  have hτg := loc_transfer hg hrel hτ
  have hiso := ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq f.pos hL hτg
  rw [RF_eq_of_iso ((hr.2.2.inj _ _ _ _).1 hiso) Φ, frobeniusRoots_twist hr t σf Φ hΦ, ← roots_rec X2 L2 f hf w hr hσf hΦ]

end ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
