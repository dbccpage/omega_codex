import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s4l
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem map_stable (X : GL (Fin n) ℂ) (A B : LocalCorrespondence.Mat n) (hAB : B * X.val = X.val * A) (S : Submodule ℂ (Fin n → ℂ)) :
    (∀ a ∈ S, A.mulVecLin a ∈ S) ↔ ∀ b ∈ S.map X.val.mulVecLin, B.mulVecLin b ∈ S.map X.val.mulVecLin := by
  constructor
  · rintro h _ ⟨a, ha, rfl⟩
    refine ⟨A *ᵥ a, h a ha, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hAB]
  · intro h a ha
    obtain ⟨c, hc, e⟩ := h (X.val *ᵥ a) ⟨a, ha, rfl⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hAB] at e
    have : c = A *ᵥ a := by
      have := congrArg (fun z => (X⁻¹).val *ᵥ z) e
      simpa [mulVec_mulVec] using this
    simpa [this] using hc

theorem detOn_conj (X : GL (Fin n) ℂ) (A B : LocalCorrespondence.Mat n) (hAB : B * X.val = X.val * A) (S : Submodule ℂ (Fin n → ℂ)) :
    LocalCorrespondence.detOn B (S.map X.val.mulVecLin) = LocalCorrespondence.detOn A S := by
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · have hB := (map_stable X A B hAB S).1 hA
    rw [LocalCorrespondence.detOn, LocalCorrespondence.detOn, dif_pos hA, dif_pos hB]
    let eX : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinearMap X.val.mulVecLin (X⁻¹).val.mulVecLin
      (LinearMap.ext fun a => by simp [mulVec_mulVec]) (LinearMap.ext fun a => by simp [mulVec_mulVec])
    let e : S ≃ₗ[ℂ] S.map X.val.mulVecLin := eX.submoduleMap S
    have he : ∀ (a : Fin n → ℂ) (ha : a ∈ S), ((e ⟨a, ha⟩ : S.map X.val.mulVecLin) : Fin n → ℂ) = X.val *ᵥ a :=
      fun a ha => rfl
    have comm : (B.mulVecLin.restrict hB) ∘ₗ (e : S →ₗ[ℂ] S.map X.val.mulVecLin) =
        (e : S →ₗ[ℂ] S.map X.val.mulVecLin) ∘ₗ (A.mulVecLin.restrict hA) := by
      apply LinearMap.ext
      rintro ⟨a, ha⟩
      apply Subtype.ext
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_restrict_apply, he,
        mulVecLin_apply]
      rw [mulVec_mulVec, mulVec_mulVec, hAB]
    have key : B.mulVecLin.restrict hB =
        (e : S →ₗ[ℂ] S.map X.val.mulVecLin) ∘ₗ (A.mulVecLin.restrict hA) ∘ₗ (e.symm : S.map X.val.mulVecLin →ₗ[ℂ] S) := by
      apply LinearMap.ext
      intro b
      have h2 := LinearMap.congr_fun comm (e.symm b)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact h2
    rw [key]
    exact LinearMap.det_conj _ e
  · have hB : ¬ ∀ b ∈ S.map X.val.mulVecLin, B.mulVecLin b ∈ S.map X.val.mulVecLin := fun h => hA ((map_stable X A B hAB S).2 h)
    rw [LocalCorrespondence.detOn, LocalCorrespondence.detOn, dif_neg hA, dif_neg hB]

theorem mem_map_gl (X : GL (Fin n) ℂ) (S : Submodule ℂ (Fin n → ℂ)) (b : Fin n → ℂ) :
    b ∈ S.map X.val.mulVecLin ↔ (X⁻¹).val *ᵥ b ∈ S := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [mulVec_mulVec] using ha
  · intro h
    exact ⟨_, h, by simp [mulVec_mulVec]⟩

theorem iso_conj {U V : WD x n} {X : GL (Fin n) ℂ} (hN : V.N * X.val = X.val * U.N) (hρ : ∀ w, V.ρ w * X.val = X.val * U.ρ w) :
    U.N * (X⁻¹).val = (X⁻¹).val * V.N ∧ ∀ w, U.ρ w * (X⁻¹).val = (X⁻¹).val * V.ρ w := by
  have key : ∀ A B : LocalCorrespondence.Mat n, B * X.val = X.val * A → A * (X⁻¹).val = (X⁻¹).val * B := by
    intro A B h
    have h1 : (X⁻¹).val * (B * X.val) * (X⁻¹).val = (X⁻¹).val * (X.val * A) * (X⁻¹).val := by rw [h]
    simpa [Matrix.mul_assoc] using h1.symm
  exact ⟨key _ _ hN, fun w => key _ _ (hρ w)⟩

theorem inv_map {U V : WD x n} {X : GL (Fin n) ℂ} (hN : V.N * X.val = X.val * U.N) (hρ : ∀ w, V.ρ w * X.val = X.val * U.ρ w) :
    V.inv = U.inv.map X.val.mulVecLin ∧ V.inertiaInvariantsKerMonodromy = U.inertiaInvariantsKerMonodromy.map X.val.mulVecLin := by
  obtain ⟨hN', hρ'⟩ := iso_conj hN hρ
  have hinv : V.inv = U.inv.map X.val.mulVecLin := by
    ext b
    rw [mem_map_gl]
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, mulVecLin_apply,
      Module.End.one_apply, sub_eq_zero]
    have hsub : ∀ w, (U.ρ w - 1) * (X⁻¹).val = (X⁻¹).val * (V.ρ w - 1) := fun w => by
      rw [Matrix.sub_mul, Matrix.mul_sub, hρ' w, Matrix.one_mul, Matrix.mul_one]
    constructor
    · intro h w hw
      rw [Matrix.mulVec_mulVec, hsub w, ← Matrix.mulVec_mulVec, h w hw, Matrix.mulVec_zero]
    · intro h w hw
      have e := h w hw
      rw [Matrix.mulVec_mulVec, hsub w, ← Matrix.mulVec_mulVec] at e
      have e2 := congrArg (fun z => X.val *ᵥ z) e
      simpa [Matrix.mulVec_mulVec] using e2
  refine ⟨hinv, ?_⟩
  ext b
  rw [WD.inertiaInvariantsKerMonodromy, WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, mem_map_gl, Submodule.mem_inf, hinv, mem_map_gl]
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [Matrix.mulVec_mulVec, hN', ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have e := congrArg (fun z => X.val *ᵥ z) h2
    simp only [Matrix.mulVec_mulVec, hN', Matrix.mulVec_zero] at e
    have e2 : X.val * ((X⁻¹).val * V.N) = V.N := by rw [← Matrix.mul_assoc]; simp
    rwa [e2] at e

theorem invLFactor_eq_of_iso₂ {U V : WD x n} (h : U.Iso V) (Φ : x.W) (s : ℂ) : V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s := by
  obtain ⟨X, hN, hρ⟩ := h
  rw [WD.WeilDeligneLFactorInv, WD.WeilDeligneLFactorInv, (inv_map hN hρ).2]
  apply detOn_conj
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hρ]

theorem tr_iso {U V : WD x n} (h : U.Iso V) : V.tr = U.tr := by
  obtain ⟨X, hN, hρ⟩ := h
  funext w
  have : V.ρ w = X.val * U.ρ w * (X⁻¹).val := by
    rw [← hρ w, Matrix.mul_assoc]; simp
  rw [WD.tr, WD.tr, this, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp

theorem eps_iso {U V : WD x n} (h : U.Iso V) (ε : LocalCorrespondence.EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = U.eps ε Φ ψ s := by
  have htr := tr_iso h
  obtain ⟨X, hN, hρ⟩ := h
  have hm : ∀ c : ℂ, (c • V.ρ Φ) * X.val = X.val * (c • U.ρ Φ) := fun c => by
    rw [Matrix.smul_mul, Matrix.mul_smul, hρ]
  rw [WD.eps, WD.eps, htr, (inv_map hN hρ).1, (inv_map hN hρ).2, detOn_conj X _ _ (hm _), detOn_conj X _ _ (hm _)]

end ArtinGaloisProofs.e_s4l
