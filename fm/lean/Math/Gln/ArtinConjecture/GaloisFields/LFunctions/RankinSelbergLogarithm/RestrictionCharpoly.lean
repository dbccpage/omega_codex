import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.EulerFactorLogarithm
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistedHom
set_option autoImplicit false
noncomputable section
open Matrix Module LocalCorrespondence LocalCorrespondence.LF

namespace ArtinGaloisProofs.i2
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem eq_of_forall_mulVec_eq {A B : Matrix (Fin n) (Fin l) ℂ} (h : ∀ a, A *ᵥ a = B *ᵥ a) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun a => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

theorem exists_transpose_eigenvector (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (hb : b ≠ 0) (μ : ℂ) (h : A *ᵥ b = μ • b) :
    ∃ a : Fin n → ℂ, a ≠ 0 ∧ Aᵀ *ᵥ a = μ • a := by
  have h1 : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ b = 0 := by
    rw [Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have h2 : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨b, hb, h1⟩
  have h3 : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ))ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h2
  obtain ⟨a, ha, h4⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h3
  refine ⟨a, ha, ?_⟩
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at h4
  exact h4

theorem inv_top_iff (V : WD x n) : V.inv = ⊤ ↔ ∀ w : x.W, deg w = 0 → V.ρ w = 1 := by
  constructor
  · intro h w hw
    refine eq_of_forall_mulVec_eq fun a => ?_
    have ha : a ∈ V.inv := by rw [h]; trivial
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha
    have := ha w hw
    rw [Matrix.sub_mulVec, sub_eq_zero] at this
    rw [this, Matrix.one_mulVec]
  · intro h
    rw [eq_top_iff]
    intro a _
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    intro w hw
    rw [h w hw, sub_self, Matrix.zero_mulVec]

theorem dual_unr {V U : WD x n} (hd : V.IsDual U) (hV : V.Unr) : U.Unr := by
  obtain ⟨M, hMN, hM⟩ := hd
  have hinv : ∀ {A : Matrix (Fin n) (Fin n) ℂ}, M.val * A = 0 → A = 0 := fun {A} hA => by
    have := congrArg (fun X => (M⁻¹ : GL (Fin n) ℂ).val * X) hA
    simpa [← Matrix.mul_assoc] using this
  refine ⟨hinv ?_, (inv_top_iff U).2 fun w hw => ?_⟩
  · have := hMN; rw [hV.1, Matrix.transpose_zero, Matrix.zero_mul] at this
    exact neg_eq_zero.1 this.symm
  · have h1 := hM w
    rw [(inv_top_iff V).1 hV.2 w hw, Matrix.transpose_one, Matrix.one_mul] at h1
    have : M.val * (U.ρ w - 1) = 0 := by rw [Matrix.mul_sub, h1, Matrix.mul_one, sub_self]
    exact sub_eq_zero.1 (hinv this)

theorem dual_eig {V U : WD x n} (hd : V.IsDual U) (Φ : x.W) (e : ℂ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (h : U.ρ Φ *ᵥ c = e • c) : ∃ a : Fin n → ℂ, a ≠ 0 ∧ (V.ρ Φ)ᵀ *ᵥ a = e⁻¹ • a ∧ e ≠ 0 := by
  obtain ⟨M, -, hM⟩ := hd
  have ha : M.val *ᵥ c ≠ 0 := by
    intro h0
    apply hc
    have := congrArg (fun v => (M⁻¹ : GL (Fin n) ℂ).val *ᵥ v) h0
    simpa [Matrix.mulVec_mulVec] using this
  have h1 : (V.ρ Φ)ᵀ *ᵥ (M.val *ᵥ (U.ρ Φ *ᵥ c)) = M.val *ᵥ c := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM Φ]
  rw [h, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1
  have he : e ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact ha h1.symm
  refine ⟨M.val *ᵥ c, ha, ?_, he⟩
  rw [show (V.ρ Φ)ᵀ *ᵥ (M.val *ᵥ c) = e⁻¹ • (e • (V.ρ Φ)ᵀ *ᵥ (M.val *ᵥ c)) by
    rw [smul_smul, inv_mul_cancel₀ he, one_smul], h1]

theorem matrix_ext_of_bilinear_span (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ)
    (hsp : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) {M N : Matrix (Fin l) (Fin l) ℂ}
    (h : ∀ a b, M *ᵥ t a b = N *ᵥ t a b) : M = N := by
  have hle : Submodule.span ℂ {c | ∃ a b, c = t a b} ≤ LinearMap.ker (Matrix.toLin' M - Matrix.toLin' N) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    simp [Matrix.toLin'_apply, h]
  rw [hsp] at hle
  exact eq_of_forall_mulVec_eq fun v => by
    have := hle (Submodule.mem_top (x := v))
    simpa [Matrix.toLin'_apply, sub_eq_zero] using this

theorem unramified_tensor {V : WD x n} {V' : WD x m} {T : WD x l} (h : V.IsTensorProductWD V' T) (hV : V.Unr) (hV' : V'.Unr) :
    T.Unr := by
  obtain ⟨-, t, hsp, ht⟩ := h
  refine ⟨matrix_ext_of_bilinear_span t hsp fun a b => ?_, (inv_top_iff T).2 fun w hw => matrix_ext_of_bilinear_span t hsp fun a b => ?_⟩
  · rw [(ht a b).1, hV.1, hV'.1, Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, map_zero,
      LinearMap.zero_apply, map_zero, add_zero]
  · rw [(ht a b).2 w, (inv_top_iff V).1 hV.2 w hw, (inv_top_iff V').1 hV'.2 w hw, Matrix.one_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec]

theorem exists_eigenbasis_tensor {V : WD x n} {V' : WD x m} {T : WD x l} (h : V.IsTensorProductWD V' T) (Φ : x.W)
    (b : Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ) (hb : ∀ i, V.ρ Φ *ᵥ b i = d i • b i)
    (c : Basis (Fin m) ℂ (Fin m → ℂ)) (e : Fin m → ℂ) (hc : ∀ j, V'.ρ Φ *ᵥ c j = e j • c j) :
    ∃ B : Basis (Fin n × Fin m) ℂ (Fin l → ℂ), ∀ p, T.ρ Φ *ᵥ B p = (d p.1 * e p.2) • B p := by
  obtain ⟨hl, t, hsp, ht⟩ := h
  let E : Fin n × Fin m → (Fin l → ℂ) := fun p => t (b p.1) (c p.2)
  have hle : ⊤ ≤ Submodule.span ℂ (Set.range E) := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨a, a', rfl⟩
    rw [← b.sum_repr a, ← c.sum_repr a']
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hcard : Fintype.card (Fin n × Fin m) = finrank ℂ (Fin l → ℂ) := by simp [hl]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank E hle hcard, fun p => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  simp only [E]
  rw [(ht _ _).2 Φ, hb, hc, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

theorem detOn_top' (A : Mat n) : detOn A ⊤ = A.det := by
  have h : ∀ a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := fun _ _ => trivial
  unfold detOn
  rw [dif_pos h, ← LinearMap.det_conj _ (Submodule.topEquiv : (⊤ : Submodule ℂ (Fin n → ℂ)) ≃ₗ[ℂ] Fin n → ℂ)]
  exact (congrArg LinearMap.det (LinearMap.ext fun v => rfl)).trans (LinearMap.det_toLin' A)

theorem Linv_eq_det_of_unr (V : WD x n) (hV : V.Unr) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).det := by
  have e : V.inertiaInvariantsKerMonodromy = ⊤ := by simp [WD.inertiaInvariantsKerMonodromy, hV.1, hV.2]
  rw [WD.WeilDeligneLFactorInv, e, detOn_top']

theorem charpoly_restrict_top (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) (hS : S = ⊤)
    (h : ∀ a ∈ S, A.mulVecLin a ∈ S) : LinearMap.charpoly (A.mulVecLin.restrict h) = A.charpoly := by
  subst hS
  rw [← LinearEquiv.charpoly_conj (Submodule.topEquiv : (⊤ : Submodule ℂ (Fin n → ℂ)) ≃ₗ[ℂ] Fin n → ℂ),
    ← Matrix.charpoly_toLin']
  exact congrArg LinearMap.charpoly (LinearMap.ext fun v => rfl)

end ArtinGaloisProofs.i2
