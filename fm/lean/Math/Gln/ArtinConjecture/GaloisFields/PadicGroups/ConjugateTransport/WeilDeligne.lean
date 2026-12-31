import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WhittakerModels
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WeilGroup
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ConjugateCompletionIso

section wd
variable {x y : LocalCorrespondence.LF} (φ : y.W →* x.W) (hc : Continuous φ) (hs : Function.Surjective φ)
  (hn : ∀ s w, LocalCorrespondence.LF.nrm s (φ w) = LocalCorrespondence.LF.nrm s w)

def cm {n : ℕ} (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD y n where
  ρ := V.ρ.comp φ
  N := V.N
  smooth := V.smooth.preimage hc
  nil := V.nil
  rel w := by
    have := V.rel (φ w)
    rw [hn] at this
    exact this
  ss w := V.ss (φ w)

theorem cm_rho {n : ℕ} (V : LocalCorrespondence.WD x n) (w : y.W) : (cm φ hc hn V).ρ w = V.ρ (φ w) := rfl
theorem cm_N {n : ℕ} (V : LocalCorrespondence.WD x n) : (cm φ hc hn V).N = V.N := rfl

include hs in
theorem cm_irr {n : ℕ} (V : LocalCorrespondence.WD x n) (h : V.Irr) : (cm φ hc hn V).Irr := by
  refine ⟨h.1, fun S hS => h.2 S fun w a ha => ?_⟩
  obtain ⟨w', rfl⟩ := hs w
  exact hS w' a ha

theorem isSp_comap {m n k : ℕ} (V : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x n) (h : V.IsSpecialTwist k U) : (cm φ hc hn V).IsSpecialTwist k (cm φ hc hn U) := by
  obtain ⟨h1, j, h2, h3⟩ := h
  refine ⟨h1, j, h2, fun w => ?_⟩
  have := h3 (φ w)
  rw [hn] at this
  exact this

include hs in
theorem cm_ess {n : ℕ} (U : LocalCorrespondence.WD x n) (t : ℝ) (h : U.IsEssentiallyDiscreteParameter t) : (cm φ hc hn U).IsEssentiallyDiscreteParameter t := by
  obtain ⟨⟨m, k, V, hV, hsp⟩, hd⟩ := h
  refine ⟨⟨m, k, cm φ hc hn V, cm_irr φ hc hs hn V hV, isSp_comap φ hc hn V U hsp⟩, fun w => ?_⟩
  have := hd (φ w)
  rw [hn] at this
  exact this

theorem cm_sum {n k : ℕ} {d : Fin k → ℕ} (V : ∀ i, LocalCorrespondence.WD x (d i)) (t : Fin k → ℂ) (V₀ : LocalCorrespondence.WD x n) (U₀ : LocalCorrespondence.WD y n)
    (X : GL (Fin n) ℂ) (hN : U₀.N * X.val = X.val * V₀.N) (hρ : ∀ w, U₀.ρ w * X.val = X.val * V₀.ρ (φ w))
    (h : LocalCorrespondence.WD.IsSum V t V₀) : LocalCorrespondence.WD.IsSum (fun i => cm φ hc hn (V i)) t U₀ := by
  obtain ⟨h1, j, h2, h3⟩ := h
  refine ⟨h1, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have hX : LinearMap.range X.val.mulVecLin = ⊤ := by
      refine LinearMap.range_eq_top.2 fun v => ⟨Matrix.mulVec X⁻¹.val v, ?_⟩
      simp [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [← Submodule.map_iSup, h2, Submodule.map_top, hX]
  · change U₀.N * (X.val * j i) = X.val * j i * (V i).N
    rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (h3 i).1, Matrix.mul_assoc]
  · change U₀.ρ w * (X.val * j i) = LocalCorrespondence.LF.nrm (t i) w • (X.val * j i * (V i).ρ (φ w))
    rw [← Matrix.mul_assoc, hρ, Matrix.mul_assoc, (h3 i).2, ← hn, Matrix.mul_smul, Matrix.mul_assoc]
end wd

section ext
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def bE (w : RamanujanSelberg.Pl k) : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).Kb ≃+* (LocalCorrespondence.lf w).Kb :=
  IsAlgClosure.equivOfEquiv (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).Kb (LocalCorrespondence.lf w).Kb (E w)

theorem bE_algebraMap (w : RamanujanSelberg.Pl k) (a : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).K) :
    bE w (algebraMap _ _ a) = algebraMap _ _ (E w a) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ a

def ext (w : RamanujanSelberg.Pl k) : LocalCorrespondence.Ext (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (LocalCorrespondence.lf w) := ⟨(E w).toRingHom, E_cont w, bE w, bE_algebraMap w⟩

theorem ext_deg (w : RamanujanSelberg.Pl k) : (ext w).deg = 1 := by
  unfold LocalCorrespondence.Ext.deg
  let _ : Algebra (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).K (LocalCorrespondence.lf w).K := (ext w).f.toAlgebra
  let l : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).K ≃ₗ[(LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).K] (LocalCorrespondence.lf w).K :=
    { toFun := E w
      invFun := (E w).symm
      map_add' := map_add _
      map_smul' := fun c a => by
        change E w (c * a) = E w c * E w a
        exact map_mul _ _ _
      left_inv := (E w).symm_apply_apply
      right_inv := (E w).apply_symm_apply }
  exact l.finrank_eq.symm.trans (Module.finrank_self _)

theorem q_eq (w : RamanujanSelberg.Pl k) : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).q = (LocalCorrespondence.lf w).q := ArtinGaloisProofs.g1true.absNorm_conjOf w

abbrev conjPlaceWeilHom (w : RamanujanSelberg.Pl k) : (LocalCorrespondence.lf w).W →* (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W :=
  phi (x := LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (y := LocalCorrespondence.lf w) (E w) (bE w) (bE_algebraMap w) (q_eq w)

theorem continuous_conjPlaceWeilHom (w : RamanujanSelberg.Pl k) : Continuous (conjPlaceWeilHom w) :=
  phi_cont (x := LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (y := LocalCorrespondence.lf w) (E w) (bE w) (bE_algebraMap w) (q_eq w)
theorem conjPlaceWeilHom_surjective (w : RamanujanSelberg.Pl k) : Function.Surjective (conjPlaceWeilHom w) :=
  phi_surj (x := LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (y := LocalCorrespondence.lf w) (E w) (bE w) (bE_algebraMap w) (q_eq w)
theorem nrm_conjPlaceWeilHom (w : RamanujanSelberg.Pl k) (s : ℂ) (w' : (LocalCorrespondence.lf w).W) : LocalCorrespondence.LF.nrm s (conjPlaceWeilHom w w') = LocalCorrespondence.LF.nrm s w' :=
  nrm_phi (x := LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (y := LocalCorrespondence.lf w) (E w) (bE w) (bE_algebraMap w) (q_eq w) s w'
theorem im_conjPlaceWeilHom (w : RamanujanSelberg.Pl k) (w' : (LocalCorrespondence.lf w).W) : (ext w).Im w' (conjPlaceWeilHom w w') := fun z =>
  phi_im (x := LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (y := LocalCorrespondence.lf w) (E w) (bE w) (bE_algebraMap w) (q_eq w) w' z

theorem nat_of (hL : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hI : LocalCorrespondence.IsLocalLanglandsData a ε rr) : LocalCorrespondence.Natural a ε rr :=
  (hL.2.2.2.2.2.2 a ε rr hI).2

theorem res_tr (hL : LocalCorrespondence.LLC) (w : RamanujanSelberg.Pl k) {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hI : LocalCorrespondence.IsLocalLanglandsData a ε rr) :
    LocalCorrespondence.WD.IsRes (ext w) (rr _ r σb) (rr _ r (tr w σb)) := by
  have hN := nat_of hL hI _ _ (ext w)
  refine (hN.2 (ext_deg w)).2 r σb (tr w σb) (LinearEquiv.refl ℂ _) (fun g b => ?_)
  exact (congrArg (fun h => σb.π h b) (mS_mE_eq_self w r g)).symm

theorem exponentBound_transport (hL : LocalCorrespondence.LLC) (w : RamanujanSelberg.Pl k) {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r)
    (h : ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf σb) : ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf (tr w σb) := by
  intro a ε rr hI
  obtain ⟨m, d, V, t, hE, ht, hS⟩ := h a ε rr hI
  obtain ⟨X, hX1, hX2⟩ := res_tr hL w σb hI
  have hc := continuous_conjPlaceWeilHom w
  have hs := conjPlaceWeilHom_surjective w
  have hn := nrm_conjPlaceWeilHom w
  have hρ : ∀ w' : (LocalCorrespondence.lf w).W, (rr (LocalCorrespondence.lf w) r (tr w σb)).ρ w' * X.val = X.val * (rr _ r σb).ρ (conjPlaceWeilHom w w') :=
    fun w' => hX2 w' (conjPlaceWeilHom w w') (im_conjPlaceWeilHom w w')
  have hsum := cm_sum (conjPlaceWeilHom w) hc hn V t _ _ X hX1 hρ hS
  have hess : ∀ i, (cm (conjPlaceWeilHom w) hc hn (V i)).IsEssentiallyDiscreteParameter 0 := fun i => cm_ess (conjPlaceWeilHom w) hc hs hn (V i) 0 (hE i)
  exact ⟨m, d, fun i => cm (conjPlaceWeilHom w) hc hn (V i), t, hess, ht, hsum⟩
end ext
end ArtinGaloisProofs.ConjugateCompletionIso
