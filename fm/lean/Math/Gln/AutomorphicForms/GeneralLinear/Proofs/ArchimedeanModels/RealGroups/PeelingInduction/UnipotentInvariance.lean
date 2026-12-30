import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.FirstRow

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

theorem lie_has {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (Y : Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => f (g * ex Y t)) (lie (MonoidHom.id _) Y f g) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => vl (g * ex Y t)) (mulL g.val Y) 0 :=
    (mulL g.val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv Y)
  have h2 : DifferentiableAt ℝ (ex0 f) (vl (g * ex Y 0)) := dat U_open ((smooth_iff_contDiffOn_extendZero f).1 hf) (mem_U _)
  have h3 := h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have e : (fun t : ℝ => f (g * ex Y t)) = ex0 f ∘ fun t : ℝ => vl (g * ex Y t) := by
    ext t; exact (extendZero_apply_toMatrix f _).symm
  have h4 : DifferentiableAt ℝ (fun t : ℝ => f (g * ex Y t)) 0 := by rw [e]; exact h3.differentiableAt
  exact h4.hasDerivAt

theorem rowVector_add (b : Fin l) (c c' : 𝕜) : wv b c + wv b c' = wv b (c + c') := by
  ext a b'
  simp only [Pi.add_apply, wv]
  split_ifs <;> simp

theorem one_par (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ' : X →ₗ[ℂ] ℂ) (hc : Ctv 𝔑 𝒱 ℓ') (h0 : ∀ v ∈ 𝒱, ∀ (b : Fin l) (ε : Bool), ℓ' (vectorDerivative R (i0, ArchimedeanModels.lw b, ε) v) = 0)
    (v : X) (hv : v ∈ 𝒱) (b : Fin l) (ε : Bool) (τ : ℝ) : ℓ' (R (hi (wv b ((τ : 𝕜) * (if ε then (RCLike.I : 𝕜) else 1)))) v) = ℓ' v := by
  set c : 𝕜 := if ε then (RCLike.I : 𝕜) else 1 with hcd
  have hd : ∀ τ₀ : ℝ, HasDerivAt (fun τ : ℝ => ℓ' (R (ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) τ) v)) 0 τ₀ := by
    intro τ₀
    have hv' : R (ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) τ₀) v ∈ 𝒱 := hR.tr v hv _
    have hs := hR.smoothAtAndDerivativeEq ℓ' hc _ hv'
    have h1 := lie_has hs.1 (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) 1
    have h2 : lie (MonoidHom.id _) (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) (fun g => ℓ' (R g (R (ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) τ₀) v))) 1 = 0 := by
      have := hs.2 (i0, ArchimedeanModels.lw b, ε) 1
      rw [map_one] at this
      exact this.trans (h0 _ hv' b ε)
    rw [h2] at h1
    have h3 : HasDerivAt (fun t : ℝ => ℓ' (R (1 * ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) t) (R (ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) τ₀) v))) 0 (τ₀ - τ₀) := by
      rw [sub_self]; exact h1
    have h4 := h3.comp_sub_const τ₀ τ₀
    have e : (fun τ : ℝ => ℓ' (R (ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) τ) v)) =
        fun x : ℝ => ℓ' (R (1 * ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) (x - τ₀)) (R (ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) τ₀) v)) := by
      ext x
      have : ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) x = ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) (x - τ₀) * ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) τ₀ := by
        rw [exp_single_eq_rowUnipotent, exp_single_eq_rowUnipotent, exp_single_eq_rowUnipotent, ← hi_add, rowVector_add]
        congr 2
        push_cast
        ring
      rw [one_mul, this, map_mul]
      rfl
    rw [e]; exact h4
  have hk := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) τ 0
  rw [ex_zero, map_one, exp_single_eq_rowUnipotent] at hk
  exact hk

theorem all_u (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ' : X →ₗ[ℂ] ℂ) (hc : Ctv 𝔑 𝒱 ℓ') (h0 : ∀ v ∈ 𝒱, ∀ (b : Fin l) (ε : Bool), ℓ' (vectorDerivative R (i0, ArchimedeanModels.lw b, ε) v) = 0)
    (u : Fin 1 → Fin l → 𝕜) : ∀ v ∈ 𝒱, ℓ' (R (hi u) v) = ℓ' v := by
  have hadd : ∀ u u' : Fin 1 → Fin l → 𝕜, (∀ v ∈ 𝒱, ℓ' (R (hi u) v) = ℓ' v) → (∀ v ∈ 𝒱, ℓ' (R (hi u') v) = ℓ' v) → ∀ v ∈ 𝒱, ℓ' (R (hi (u + u')) v) = ℓ' v := by
    intro u u' h h' v hv
    rw [hi_add, map_mul]
    show ℓ' (R (hi u) (R (hi u') v)) = _
    rw [h _ (hR.tr v hv _), h' v hv]
  have e : u = ∑ b, wv b (u 0 b) := by
    ext a b'
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single b']
    · simp [wv, Subsingleton.elim a 0]
    · intro b _ h; simp [wv, Ne.symm h]
    · simp
  rw [e]
  refine Finset.sum_induction _ (fun u => ∀ v ∈ 𝒱, ℓ' (R (hi u) v) = ℓ' v) hadd ?_ ?_
  · intro v _
    rw [hi_zero, map_one]; rfl
  · intro b _
    have : wv b (u 0 b) = wv b (((RCLike.re (u 0 b) : ℝ) : 𝕜) * 1) + wv b (((RCLike.im (u 0 b) : ℝ) : 𝕜) * RCLike.I) := by
      rw [rowVector_add, mul_one, RCLike.re_add_im]
    rw [this]
    exact hadd _ _ (fun v hv => one_par hR ℓ' hc h0 v hv b false _) (fun v hv => one_par hR ℓ' hc h0 v hv b true _)

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → FunctionalCoefficientsSmooth → St_kill → LeadingFunctionalVanishing → LeadingFunctionalUnipotentInvariance := by
  intro hch _ hk hK 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H i₀ s₀ ℓ' _ hl hS hH hL hc v hv u
  exact all_u hS.toSmoothVectorSpace ℓ' hc (fun v hv b ε => row0 hch hk hK μ hl ℓ z p p' kL kR σ₀ H i₀ s₀ ℓ' hS hH hL v hv b ε) u v hv

end GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
