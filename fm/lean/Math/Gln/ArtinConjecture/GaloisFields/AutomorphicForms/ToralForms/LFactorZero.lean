import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.GammaDeterminesFactors
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF Module
noncomputable section
namespace ArtinGaloisProofs.F8B_tor
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem nil_one (W : WD x 1) : W.N = 0 := by
  obtain ⟨k, hk⟩ := W.nil
  have e : ∀ j, (W.N ^ j) 0 0 = (W.N 0 0) ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => simp [pow_succ, Matrix.mul_apply, ih]
  have h0 : W.N 0 0 = 0 := eq_zero_of_pow_eq_zero (n := k) (by rw [← e, hk]; rfl)
  ext i j
  simp [Subsingleton.elim i 0, Subsingleton.elim j 0, h0]

theorem one_mulVec (W : WD x 1) (w : x.W) : W.ρ w *ᵥ (fun _ => (1 : ℂ)) = W.ρ w 0 0 • fun _ => (1 : ℂ) := by
  funext i; fin_cases i; simp [Matrix.mulVec, dotProduct]

theorem iso_one {V W : WD x 1} (h : V.Iso W) (w : x.W) : V.ρ w 0 0 = W.ρ w 0 0 := by
  obtain ⟨X, -, hX⟩ := h
  have x0 : X.val 0 0 ≠ 0 := fun e => by
    have := congrFun (congrFun X.mul_inv 0) 0
    simp [Matrix.mul_apply, e] at this
  have := congrFun (congrFun (hX w) 0) 0
  simp [Matrix.mul_apply] at this
  exact (mul_left_cancel₀ x0 (by rw [← this, mul_comm]))

theorem exists_eigenbasis_of_isSum (U : Fin n → WD x 1) (V Z : WD x n) (h : WD.IsSum U 0 V) (hi : Z.Iso V) :
    Z.N = 0 ∧ ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), ∀ k w, Z.ρ w *ᵥ b k = (U k).ρ w 0 0 • b k := by
  obtain ⟨-, j, htop, hj⟩ := h
  obtain ⟨X, hXN, hX⟩ := hi
  let v : Fin n → Fin n → ℂ := fun k => j k *ᵥ (fun _ => 1)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← htop]
    refine iSup_le fun k => ?_
    rintro _ ⟨z, rfl⟩
    have : z = z 0 • (fun _ => (1 : ℂ)) := by funext i; fin_cases i; simp
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have VN : V.N = 0 := by
    have hk : LinearMap.ker V.N.mulVecLin = ⊤ := by
      rw [eq_top_iff, ← htop]
      refine iSup_le fun k => ?_
      rintro _ ⟨z, rfl⟩
      simp [Matrix.mulVec_mulVec, (hj k).1, nil_one]
    exact Matrix.ext_of_mulVec_single fun i => by
      have : Pi.single i (1 : ℂ) ∈ LinearMap.ker V.N.mulVecLin := hk ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      simpa [Matrix.col, funext_iff] using this
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear (X⁻¹).val.mulVecLin X.val.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one])
  refine ⟨?_, (basisOfTopLeSpanOfCardEqFinrank v hspan (by simp)).map e, fun k w => ?_⟩
  · rw [VN, zero_mul] at hXN
    have := congrArg (fun A => (X⁻¹).val * A) hXN.symm
    simpa [← mul_assoc] using this
  · rw [Basis.map_apply, coe_basisOfTopLeSpanOfCardEqFinrank]
    have e1 : Z.ρ w * (X⁻¹).val = (X⁻¹).val * V.ρ w := by
      have := congrArg (fun A => (X⁻¹).val * A * (X⁻¹).val) (hX w)
      simpa [mul_assoc] using this.symm
    show Z.ρ w *ᵥ ((X⁻¹).val *ᵥ v k) = _ • ((X⁻¹).val *ᵥ v k)
    rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    simp only [v]
    rw [Matrix.mulVec_mulVec, (hj k).2 w, show nrm ((0 : Fin n → ℂ) k) w = 1 by simp [LocalCorrespondence.LF.nrm], one_smul,
      ← Matrix.mulVec_mulVec, one_mulVec, Matrix.mulVec_smul]

theorem tensor_character_eigenbasis (V : WD x n) (W : WD x 1) (U : WD x (n * 1)) (hN : V.N = 0) (h : V.IsTensorProductWD W U)
    (b : Basis (Fin n) ℂ (Fin n → ℂ)) (c : Fin n → x.W → ℂ) (hb : ∀ k w, V.ρ w *ᵥ b k = c k w • b k) :
    U.N = 0 ∧ ∃ b' : Basis (Fin n) ℂ (Fin (n * 1) → ℂ), ∀ k w, U.ρ w *ᵥ b' k = (c k w * W.ρ w 0 0) • b' k := by
  obtain ⟨-, t, ht, hU⟩ := h
  let o : Fin 1 → ℂ := fun _ => 1
  let v : Fin n → Fin (n * 1) → ℂ := fun k => t.flip o (b k)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← ht, Submodule.span_le]
    rintro _ ⟨a, z, rfl⟩
    have : z = z 0 • o := by funext i; fin_cases i; simp [o]
    rw [this, map_smul, ← b.sum_repr a, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let b' := basisOfTopLeSpanOfCardEqFinrank v hspan (by simp)
  have hb' : ∀ k, b' k = v k := fun k => by simp [b', coe_basisOfTopLeSpanOfCardEqFinrank]
  refine ⟨?_, b', fun k w => ?_⟩
  · have : U.N.mulVecLin = 0 := b'.ext fun k => by
      rw [hb']
      show U.N *ᵥ t (b k) o = 0
      rw [(hU (b k) o).1, hN, nil_one]; simp
    exact Matrix.ext_of_mulVec_single fun i => by
      simpa [Matrix.col, funext_iff] using LinearMap.congr_fun this (Pi.single i 1)
  · rw [hb']
    show U.ρ w *ᵥ t (b k) o = _ • t (b k) o
    rw [(hU (b k) o).2 w, hb, one_mulVec, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    exact congrArg (· • t (b k) o) (mul_comm _ _)

theorem dual_eig {N : ℕ} (U U' : WD x N) (hN : U.N = 0) {ι : Type} (b : Basis ι ℂ (Fin N → ℂ)) (c : ι → x.W → ℂ)
    (hb : ∀ k w, U.ρ w *ᵥ b k = c k w • b k) (h : U.IsDual U') :
    U'.N = 0 ∧ ∀ k, ∃ y : Fin N → ℂ, y ≠ 0 ∧ ∀ w, U'.ρ w *ᵥ y = (c k w)⁻¹ • y := by
  obtain ⟨B, hBN, hB⟩ := h
  refine ⟨?_, fun k => ?_⟩
  · rw [hN, Matrix.transpose_zero, zero_mul, eq_comm, neg_eq_zero] at hBN
    exact (Units.mul_right_eq_zero B).1 hBN
  · classical
    let f : Fin N → ℂ := fun i => b.repr (Pi.single i 1) k
    have hf : ∀ a, f ⬝ᵥ a = b.repr a k := fun a => by
      conv_rhs => rw [pi_eq_sum_univ' a]
      simp [f, dotProduct, mul_comm]
    have he : ∀ w, (U.ρ w)ᵀ *ᵥ f = c k w • f := fun w => by
      have key : (b.coord k).comp (U.ρ w).mulVecLin = c k w • b.coord k := b.ext fun i => by
        by_cases e : i = k
        · subst e; simp [hb]
        · simp [hb, Finsupp.single_apply, e]
      refine funext fun i => ?_
      rw [Matrix.mulVec_transpose]
      show f ⬝ᵥ (fun l => U.ρ w l i) = _
      rw [hf]
      have := LinearMap.congr_fun key (Pi.single i 1)
      exact (show _ from by simpa [f, Matrix.col] using this : b.repr ((U.ρ w)ᵀ i) k = c k w * b.repr (Pi.single i 1) k).trans rfl
    refine ⟨(B⁻¹).val *ᵥ f, fun e => ?_, fun w => ?_⟩
    · have := congrArg (fun z => B.val *ᵥ z) e
      simp [Matrix.mulVec_mulVec] at this
      have h1 := hf (b k)
      simp [this] at h1
    · have By : B.val *ᵥ ((B⁻¹).val *ᵥ f) = f := by simp [Matrix.mulVec_mulVec]
      have hw : (U.ρ w⁻¹)ᵀ * (U.ρ w)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
      have c0 : c k w ≠ 0 := fun e => by
        have h1 := congrArg (fun A => A *ᵥ b k) (show U.ρ w⁻¹ * U.ρ w = 1 by rw [← map_mul, inv_mul_cancel, map_one])
        simp [← Matrix.mulVec_mulVec, hb, e] at h1
        exact b.ne_zero k h1.symm
      have e1 : B.val *ᵥ (U'.ρ w *ᵥ ((B⁻¹).val *ᵥ f)) = (U.ρ w⁻¹)ᵀ *ᵥ f := by
        conv_rhs => rw [← By, ← hB w]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [← mul_assoc, hw, one_mul]
      have e2 : (U.ρ w⁻¹)ᵀ *ᵥ f = (c k w)⁻¹ • f := by
        have := congrArg (fun z => (c k w)⁻¹ • ((U.ρ w⁻¹)ᵀ *ᵥ z)) (he w)
        simp only [Matrix.mulVec_mulVec, hw, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul,
          inv_mul_cancel₀ c0, one_smul] at this
        exact this.symm
      have := congrArg (fun z => (B⁻¹).val *ᵥ z) (e1.trans e2)
      simpa [Matrix.mulVec_mulVec, Matrix.mulVec_smul, ← mul_assoc] using this

theorem Linv_eq_zero_of_eigenvector {N : ℕ} (V : WD x N) (Φ : x.W) (s : ℂ) (hN : V.N = 0) (y : Fin N → ℂ) (y0 : y ≠ 0) (c : x.W → ℂ)
    (hy : ∀ w, V.ρ w *ᵥ y = c w • y) (h0 : ∀ w, deg w = 0 → c w = 1) (hs : (x.q : ℂ) ^ (-s) * c Φ = 1) :
    V.WeilDeligneLFactorInv Φ s = 0 := by
  have hm : y ∈ V.inertiaInvariantsKerMonodromy := by
    refine ⟨?_, by simp [hN]⟩
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, SetLike.mem_coe]
    intro w hw
    simp [Matrix.sub_mulVec, hy, h0 w hw]
  unfold WD.WeilDeligneLFactorInv LocalCorrespondence.detOn
  split_ifs with h
  · refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun e => y0 ?_
    have : (⟨y, hm⟩ : V.inertiaInvariantsKerMonodromy) ∈ LinearMap.ker ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict h) :=
      LinearMap.mem_ker.2 (Subtype.ext (by simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hy, smul_smul, hs]))
    rw [e] at this
    exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this)
  · rfl

end ArtinGaloisProofs.F8B_tor
end
