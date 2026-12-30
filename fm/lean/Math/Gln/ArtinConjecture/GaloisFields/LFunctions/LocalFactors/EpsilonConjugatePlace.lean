import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.WeilDeligneTwist
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.EpsilonFactorTransport
open ArtinGaloisProofs.ConjugateCompletionIso

section trp
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k)

theorem im_eq {w' : (LocalCorrespondence.lf w).W} {w0 : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W} (h : (ext w).Im w' w0) : w0 = conjPlaceWeilHom w w' :=
  (llc.2.1.2.1 _ _ (ext w) w').unique h (im_conjPlaceWeilHom w w')

theorem deg_weilGroupMap (w' : (LocalCorrespondence.lf w).W) : LocalCorrespondence.LF.deg (conjPlaceWeilHom w w') = LocalCorrespondence.LF.deg w' := rfl

theorem res_full {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hI : LocalCorrespondence.IsLocalLanglandsData a ε rr) {r : ℕ}
    {σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r} {σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r} (h : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsConjugateTransport₂ σb σ₂) :
    ∃ X : GL (Fin r) ℂ, (rr _ r σ₂).N * X.val = X.val * (rr _ r σb).N ∧
      ∀ w', (rr _ r σ₂).ρ w' * X.val = X.val * (rr _ r σb).ρ (conjPlaceWeilHom w w') := by
  obtain ⟨X₀, h0N, h0ρ⟩ := res_tr llc w σb hI
  have hiso : (tr w σb).Iso σ₂ := ArtinGaloisProofs.ParameterIsoInvariance.iso_of_transport_of_transport (trp_self_tr w σb) h
  obtain ⟨X₁, h1N, h1ρ⟩ := (hI.2.2.inj _ _ _ _).1 hiso
  refine ⟨X₁ * X₀, ?_, fun w' => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, h1N, Matrix.mul_assoc, h0N, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, h1ρ, Matrix.mul_assoc, h0ρ w' _ (im_conjPlaceWeilHom w w'), Matrix.mul_assoc]

theorem gen_tr {r : ℕ} {σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) r} {σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r}
    (h : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsConjugateTransport₂ σb σ₂) (hg : σb.Generic) : σ₂.Generic :=
  ArtinGaloisProofs.ParameterIsoInvariance.gen_iso (ArtinGaloisProofs.ParameterIsoInvariance.iso_of_transport_of_transport (trp_self_tr w σb) h) (tr_generic w σb hg)

theorem exD (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) : ∃ D' : LocalCorrespondence.Ms (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)), ∀ b, D'.ψ b = D.ψ (E w b) := by
  let ψ' : AddChar (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).K Circle := D.ψ.compAddMonoidHom (E w).toAddMonoidHom
  have hc : Continuous ψ' := D.cont.comp (E_cont w)
  have hne : ψ' ≠ 1 := by
    intro h
    apply D.ne
    ext b
    have := congrArg (fun f : AddChar (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).K Circle => f ((E w).symm b)) h
    simp [ψ'] at this
    simp [this]
  obtain ⟨D', hD'⟩ := (llc.2.1.1 (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w))).2.1 ψ' hc hne
  exact ⟨D', fun b => by rw [hD']; rfl⟩

variable {n : ℕ} (V : LocalCorrespondence.WD (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) n) (U : LocalCorrespondence.WD (LocalCorrespondence.lf w) n) (X : GL (Fin n) ℂ)
  (hN : U.N * X.val = X.val * V.N) (hρ : ∀ w', U.ρ w' * X.val = X.val * V.ρ (conjPlaceWeilHom w w'))

theorem X_inj {u v : Fin n → ℂ} (h : X.val *ᵥ u = X.val *ᵥ v) : u = v := by
  have := congrArg (fun z => X⁻¹.val *ᵥ z) h
  simpa [Matrix.mulVec_mulVec] using this

include hρ in
theorem inv_iff (b : Fin n → ℂ) : X.val *ᵥ b ∈ U.inv ↔ b ∈ V.inv := by
  have key : ∀ w', U.ρ w' *ᵥ (X.val *ᵥ b) = X.val *ᵥ (V.ρ (conjPlaceWeilHom w w') *ᵥ b) := fun w' => by
    rw [Matrix.mulVec_mulVec, hρ, Matrix.mulVec_mulVec]
  rw [ArtinGaloisProofs.SubspaceDeterminants.mem_inv, ArtinGaloisProofs.SubspaceDeterminants.mem_inv]
  constructor
  · intro h w0 hd
    obtain ⟨w', rfl⟩ := conjPlaceWeilHom_surjective w w0
    have := h w' (by rwa [deg_weilGroupMap] at hd)
    rw [key] at this
    exact X_inj X this
  · intro h w' hd
    rw [key, h _ (by rwa [deg_weilGroupMap])]

include hN hρ in
theorem mulVec_mem_inertiaInvariants_iff (b : Fin n → ℂ) : X.val *ᵥ b ∈ U.inertiaInvariantsKerMonodromy ↔ b ∈ V.inertiaInvariantsKerMonodromy := by
  have kN : U.N *ᵥ (X.val *ᵥ b) = X.val *ᵥ (V.N *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, hN, Matrix.mulVec_mulVec]
  simp only [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, inv_iff w V U X hρ, kN]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, X_inj X (by rw [h2, Matrix.mulVec_zero])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, Matrix.mulVec_zero]⟩

include hN hρ in
theorem inv_map : U.inv = V.inv.map X.val.mulVecLin ∧ U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map X.val.mulVecLin := by
  have e : ∀ a : Fin n → ℂ, a = X.val *ᵥ (X⁻¹.val *ᵥ a) := fun a => by simp [Matrix.mulVec_mulVec]
  refine ⟨Submodule.ext fun a => ?_, Submodule.ext fun a => ?_⟩
  · rw [mem_map_X]
    conv_lhs => rw [e a]
    exact inv_iff w V U X hρ _
  · rw [mem_map_X]
    conv_lhs => rw [e a]
    exact mulVec_mem_inertiaInvariants_iff w V U X hN hρ _

include hN hρ in
theorem ratio_tr (c : ℂ) (Φ : (LocalCorrespondence.lf w).W) :
    LocalCorrespondence.detOn (c • U.ρ Φ) U.inv / LocalCorrespondence.detOn (c • U.ρ Φ) U.inertiaInvariantsKerMonodromy =
      LocalCorrespondence.detOn (c • V.ρ (conjPlaceWeilHom w Φ)) V.inv / LocalCorrespondence.detOn (c • V.ρ (conjPlaceWeilHom w Φ)) V.inertiaInvariantsKerMonodromy := by
  have hc : (c • U.ρ Φ) * X.val = X.val * (c • V.ρ (conjPlaceWeilHom w Φ)) := by
    rw [Matrix.smul_mul, hρ, Matrix.mul_smul]
  obtain ⟨h1, h2⟩ := inv_map w V U X hN hρ
  have e1 : LocalCorrespondence.detOn (c • U.ρ Φ) U.inv = LocalCorrespondence.detOn (c • V.ρ (conjPlaceWeilHom w Φ)) V.inv := by
    rw [h1]
    exact ArtinGaloisProofs.SubspaceDeterminants.detOn_conj X hc (ArtinGaloisProofs.SubspaceDeterminants.stab_smul (ArtinGaloisProofs.SubspaceDeterminants.inv_stab V (conjPlaceWeilHom w Φ)) c)
  have e2 : LocalCorrespondence.detOn (c • U.ρ Φ) U.inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (c • V.ρ (conjPlaceWeilHom w Φ)) V.inertiaInvariantsKerMonodromy := by
    rw [h2]
    exact ArtinGaloisProofs.SubspaceDeterminants.detOn_conj X hc (ArtinGaloisProofs.SubspaceDeterminants.stab_smul (ArtinGaloisProofs.SubspaceDeterminants.inertiaMonodromyInvariants_stable V (conjPlaceWeilHom w Φ)) c)
  exact congrArg₂ (· / ·) e1 e2

include hN hρ in
theorem res_tw (s : ℂ) : LocalCorrespondence.WD.IsRes (ext w) (ArtinGaloisProofs.NormTwistWeilDeligne.twistWeilDeligne₄ V s) (ArtinGaloisProofs.NormTwistWeilDeligne.twistWeilDeligne₄ U s) := by
  refine ⟨X, hN, fun w' w0 him => ?_⟩
  rw [im_eq w him]
  show (LocalCorrespondence.LF.nrm s w' • U.ρ w') * X.val = X.val * (LocalCorrespondence.LF.nrm s (conjPlaceWeilHom w w') • V.ρ (conjPlaceWeilHom w w'))
  rw [nrm_conjPlaceWeilHom, Matrix.smul_mul, hρ, Matrix.mul_smul]

include hN hρ in
theorem eps_full {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hI : LocalCorrespondence.IsLocalLanglandsData a ε rr) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w))
    (D' : LocalCorrespondence.Ms (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w))) (hD' : ∀ b, D'.ψ b = D.ψ (E w b)) (Φ : (LocalCorrespondence.lf w).W)
    (Φ' : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hΦ' : LocalCorrespondence.LF.deg Φ' = -1) (s : ℂ) :
    U.eps ε Φ D.ψ s = V.eps ε Φ' D'.ψ s := by
  have hNat := nat_of llc hI _ _ (ext w)
  have he := (hNat.2 (ext_deg w)).1 D' D n (ArtinGaloisProofs.NormTwistWeilDeligne.twistWeilDeligne₄ V s) (ArtinGaloisProofs.NormTwistWeilDeligne.twistWeilDeligne₄ U s) hD'
    (res_tw w V U X hN hρ s)
  rw [tr_tw, tr_tw] at he
  unfold LocalCorrespondence.WD.eps
  rw [← he, ratio_tr w V U X hN hρ, ratio_frob V (Φ₁ := conjPlaceWeilHom w Φ) (by rw [deg_weilGroupMap]; exact hΦ) hΦ', q_eq w]
end trp
end ArtinGaloisProofs.EpsilonFactorTransport
