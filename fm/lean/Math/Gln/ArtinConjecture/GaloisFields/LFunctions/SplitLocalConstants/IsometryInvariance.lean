import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.FrobeniusIndependence
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain
open scoped Matrix
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality

variable {x y : LF} {n : ℕ}

theorem im_deg {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (φ : x.K ≃+* y.K) (hφ : Continuous φ)
    (hn : ∀ z, ‖φ z‖ = ‖z‖) (hq : x.q = y.q) {w' : y.W} {w : x.W} (h : (extIso φ hφ).Im w' w) :
    deg w = deg w' := by
  have hN : Natural a ε r := (RegularReciprocity.LocalGlobal₂.locSan.1.2.2.2.2.2.2 a ε r hL).2
  have h1 := (hN x y (extIso φ hφ)).1 w' w h
  let := φ.toRingHom.toAlgebra
  have hf : Module.finrank x.K y.K = 1 := extIso_deg φ hφ
  have h2 : (extIso φ hφ).nm (a y w') = φ.symm (a y w' : y.K) := by
    show Algebra.norm x.K (a y w' : y.K) = _
    conv_lhs => rw [show (a y w' : y.K) = algebraMap x.K y.K (φ.symm (a y w' : y.K)) from (φ.apply_symm_apply _).symm]
    rw [Algebra.norm_algebraMap, hf, pow_one]
  have h3 : (x.q : ℝ) ^ deg w = (x.q : ℝ) ^ deg w' := by
    rw [← (hL.1 x).2.1 w, h1, h2]
    conv_rhs => rw [hq, ← (hL.1 y).2.1 w']
    rw [← hn, φ.apply_symm_apply]
  have q2 : 2 ≤ x.q := by
    have h0 : x.q ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have h1' : x.q ≠ 1 := fun e => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
    omega
  exact zpow_right_injective₀ (by positivity) (by exact_mod_cast (show x.q ≠ 1 by omega)) h3

theorem eps_res {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (φ : x.K ≃+* y.K) (hφ : Continuous φ)
    (hφ' : Continuous φ.symm) (hn : ∀ z, ‖φ z‖ = ‖z‖) (hq : x.q = y.q) {V : WD x n} {U : WD y n}
    (h : WD.IsRes (extIso φ hφ) V U) (ψ : AddChar x.K Circle) (ψ' : AddChar y.K Circle)
    (hc : Continuous ψ) (h0 : ψ ≠ 1) (hψ : ∀ b, ψ b = ψ' (φ b)) {Φ : x.W} {Φ' : y.W}
    (hd : deg Φ = deg Φ') (s : ℂ) : V.eps ε Φ ψ s = U.eps ε Φ' ψ' s := by
  obtain ⟨Φ₁, hI, hd₁⟩ := im_up (extIso φ hφ) φ.surjective hq Φ
  rw [eps_frob U (hd.symm.trans hd₁.symm) ψ' s]
  obtain ⟨X, hN, hρ⟩ := h
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear X.val.mulVecLin (X⁻¹).val.mulVecLin
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
  have hf : ∀ a, f a = X.val *ᵥ a := fun a => rfl
  have cρ : ∀ {w' w}, (extIso φ hφ).Im w' w → ∀ a, f (V.ρ w *ᵥ a) = U.ρ w' *ᵥ f a := fun {w' w} hw a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hρ w' w hw]
  have cN : ∀ a, f (V.N *ᵥ a) = U.N *ᵥ f a := fun a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]
  have e1 : U.inv = V.inv.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    constructor
    · intro hb w hw
      obtain ⟨w', hI', hd'⟩ := im_up (extIso φ hφ) φ.surjective hq w
      exact f.injective ((cρ hI' b).trans (hb w' (hd'.trans hw)))
    · intro hb w' hw'
      obtain ⟨w, hI', hd'⟩ := im_down (extIso φ hφ) φ (fun _ => rfl) hφ' hq w'
      rw [← cρ hI' b, hb w (hd'.symm.trans hw')]
  have e2 : U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, e1, Submodule.mem_map_equiv, f.symm_apply_apply, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, ← cN, f.map_eq_zero_iff]
  have c : ∀ (t : ℂ) a, f ((t • V.ρ Φ).mulVecLin a) = (t • U.ρ Φ₁).mulVecLin (f a) := fun t a => by
    show f ((t • V.ρ Φ) *ᵥ a) = (t • U.ρ Φ₁) *ᵥ f a
    simp only [Matrix.smul_mulVec, map_smul, cρ hI]
  have hψ'c : Continuous ψ' := by
    have : (ψ' : y.K → Circle) = fun b => ψ (φ.symm b) := funext fun b => by rw [hψ, φ.apply_symm_apply]
    rw [this]; exact hc.comp hφ'
  have hψ'0 : ψ' ≠ 1 := fun e => h0 (AddChar.ext _ _ fun b => by rw [hψ, e]; simp)
  obtain ⟨D, hD⟩ := (local_langlands_aux_statement_holds x).2 ψ hc h0
  obtain ⟨D', hD'⟩ := (local_langlands_aux_statement_holds y).2 ψ' hψ'c hψ'0
  have hres : WD.IsRes (extIso φ hφ) (EpsilonGammaBounds.unramifiedTwistWeilDeligne V s) (EpsilonGammaBounds.unramifiedTwistWeilDeligne U s) := by
    refine ⟨X, hN, fun w' w hw => ?_⟩
    show (nrm s w' • U.ρ w') * X.val = X.val * (nrm s w • V.ρ w)
    rw [smul_mul_assoc, hρ w' w hw, mul_smul_comm]
    congr 1
    show (y.q : ℂ) ^ ((deg w' : ℂ) * s) = (x.q : ℂ) ^ ((deg w : ℂ) * s)
    rw [im_deg hL φ hφ hn hq hw, hq]
  have ht : ε x ψ (V.tr * nrm s) = ε y ψ' (U.tr * nrm s) := by
    have := (((RegularReciprocity.LocalGlobal₂.locSan.1.2.2.2.2.2.2 a ε r hL).2 x y (extIso φ hφ)).2 (extIso_deg φ hφ)).1 D D' n _ _
      (fun b => by rw [hD, hD']; exact hψ b) hres
    rwa [hD, hD', EpsilonGammaBounds.tr_tw, EpsilonGammaBounds.tr_tw] at this
  rw [WD.eps, WD.eps, ht, e1, e2, ← hq, EpsilonGammaBounds.detOn_conj f _ _ (c _), EpsilonGammaBounds.detOn_conj f _ _ (c _)]

end ArtinGaloisProofs.SplitTateLocalConstantDuality
