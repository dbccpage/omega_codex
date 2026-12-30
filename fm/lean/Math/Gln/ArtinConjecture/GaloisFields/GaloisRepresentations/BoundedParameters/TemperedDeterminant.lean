import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.locBddS
open LocalCorrespondence

variable {x : LocalCorrespondence.LF} {n : ℕ}

def Bd (V : LocalCorrespondence.WD x n) : Prop := ∃ C : ℝ, ∀ w i j, ‖V.ρ w i j‖ ≤ C

theorem deg_mul (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_zpow (a : x.W) (m : ℤ) : LocalCorrespondence.LF.deg (a ^ m) = m * LocalCorrespondence.LF.deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_inv (a : x.W) : LocalCorrespondence.LF.deg a⁻¹ = - LocalCorrespondence.LF.deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem zpow_act (V : LocalCorrespondence.WD x n) (g : x.W) (v : Fin n → ℂ) (c : ℂ) (hc : c ≠ 0) (h : V.ρ g *ᵥ v = c • v) :
    ∀ m : ℤ, V.ρ (g ^ m) *ᵥ v = c ^ m • v := by
  have hinv : V.ρ g⁻¹ *ᵥ v = c⁻¹ • v := by
    have e1 : V.ρ g⁻¹ *ᵥ (V.ρ g *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_smul] at e1
    calc V.ρ g⁻¹ *ᵥ v = c⁻¹ • (c • (V.ρ g⁻¹ *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • v := by rw [e1]
  intro m
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ hc, mul_comm]
  | pred i ih =>
    rw [show (-(i : ℤ) - 1) = -(i : ℤ) + (-1) by ring, zpow_add, map_mul, ← Matrix.mulVec_mulVec, zpow_neg_one, hinv,
      Matrix.mulVec_smul, ih, smul_smul, zpow_add₀ hc, zpow_neg_one, mul_comm]

theorem conj_bd {m : ℕ} (P Q : LocalCorrespondence.Mat m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : LocalCorrespondence.Mat m) (C : ℝ), 0 ≤ C → (∀ i j, ‖A i j‖ ≤ C) →
    ∀ i j, ‖(P * A * Q) i j‖ ≤ K * C := by
  refine ⟨∑ i, ∑ j, ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖, by positivity, fun A C hC hA i j => ?_⟩
  have h1 : ‖(P * A * Q) i j‖ ≤ C * ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖ := by
    simp only [Matrix.mul_apply]
    calc ‖∑ l, (∑ k, P i k * A k l) * Q l j‖ ≤ ∑ l, ‖(∑ k, P i k * A k l) * Q l j‖ := norm_sum_le _ _
      _ ≤ ∑ l, ∑ k, ‖P i k‖ * C * ‖Q l j‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          gcongr
          exact hA k l
      _ = C * ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖ := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  have h2 : ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖ ≤ ∑ i, ∑ j, ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖ := by
    have e1 : ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖ ≤ ∑ j, ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖ :=
      Finset.single_le_sum (f := fun j => ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
    exact e1.trans (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖)
      (fun _ _ => by positivity) (Finset.mem_univ i))
  calc _ ≤ _ := h1
    _ ≤ C * ∑ i, ∑ j, ∑ k, ∑ l, ‖P i k‖ * ‖Q l j‖ := mul_le_mul_of_nonneg_left h2 hC
    _ = _ := mul_comm _ _

theorem bd_iso {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (hV : Bd V) : Bd U := by
  obtain ⟨X, -, hρ⟩ := h
  obtain ⟨C, hC⟩ := hV
  obtain ⟨K, -, hK⟩ := conj_bd X.val (X⁻¹).val
  refine ⟨K * max C 0, fun w i j => ?_⟩
  have e : U.ρ w = X.val * V.ρ w * (X⁻¹).val := by
    rw [← hρ w, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e]
  exact hK _ _ (le_max_right _ _) (fun i j => (hC w i j).trans (le_max_left _ _)) i j


theorem eig_bd (A : LocalCorrespondence.Mat n) (hA : Module.End.IsSemisimple A.mulVecLin) : ∃ K : ℝ, ∀ M : LocalCorrespondence.Mat n,
    (∀ (μ : ℂ) (v : Fin n → ℂ), A *ᵥ v = μ • v → ∃ c : ℂ, ‖c‖ ≤ 1 ∧ M *ᵥ v = c • v) → ∀ k j, ‖M k j‖ ≤ K := by
  classical
  have htop := hA.iSup_eigenspace_eq_top
  have hg : ∀ j : Fin n, ∃ g : ℂ →₀ (Fin n → ℂ), (∀ μ, g μ ∈ Module.End.eigenspace A.mulVecLin μ) ∧
      (g.sum fun _ y => y) = Pi.single j 1 := fun j =>
    (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (by rw [htop]; trivial)
  choose g hg1 hg2 using hg
  refine ⟨∑ k, ∑ j, ∑ μ ∈ (g j).support, ‖g j μ k‖, fun M hM k j => ?_⟩
  have hMk : M k j = (M *ᵥ Pi.single j 1) k := by rw [Matrix.mulVec_single_one]; rfl
  have e : M *ᵥ Pi.single j 1 = (g j).sum fun _ y => M *ᵥ y := by
    rw [← hg2 j, Finsupp.sum, Finsupp.sum, Matrix.mulVec_sum]
  have hb : ‖M k j‖ ≤ ∑ μ ∈ (g j).support, ‖g j μ k‖ := by
    rw [hMk, e, Finsupp.sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    have hev : A *ᵥ g j μ = μ • g j μ := by
      simpa using Module.End.mem_eigenspace_iff.1 (hg1 j μ)
    obtain ⟨c, hc, hcv⟩ := hM μ (g j μ) hev
    rw [hcv, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  exact hb.trans ((Finset.single_le_sum (f := fun j => ∑ μ ∈ (g j).support, ‖g j μ k‖)
    (fun _ _ => by positivity) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun k => ∑ j, ∑ μ ∈ (g j).support, ‖g j μ k‖) (fun _ _ => by positivity) (Finset.mem_univ k)))

theorem root_of_eig (A : LocalCorrespondence.Mat n) (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (h : A *ᵥ v = μ • v) :
    μ ∈ A.charpoly.roots := by
  have hE : Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact h), hv⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hE
  exact (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).2 hE

theorem bdd_unr (V : LocalCorrespondence.WD x n) (hU : V.Unr) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (hr : ∀ z ∈ (V.ρ Φ).charpoly.roots, ‖z‖ = 1) : Bd V := by
  obtain ⟨K, hK⟩ := eig_bd (V.ρ Φ) (V.ss Φ)
  have hfix : ∀ u : x.W, LocalCorrespondence.LF.deg u = 0 → ∀ y, V.ρ u *ᵥ y = y := by
    intro u hu y
    have hy : y ∈ V.inv := by rw [hU.2]; trivial
    have h1 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hy u) hu
    rw [LinearMap.mem_ker] at h1
    simpa [Matrix.sub_mulVec, sub_eq_zero] using h1
  refine ⟨K, fun w => hK _ fun μ v hv => ?_⟩
  by_cases hv0 : v = 0
  · exact ⟨0, by simp, by simp [hv0]⟩
  have hμ : ‖μ‖ = 1 := hr μ (root_of_eig _ μ v hv0 hv)
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hμ
    exact zero_ne_one hμ
  have hw : w = (w * Φ ^ LocalCorrespondence.LF.deg w) * Φ ^ (-LocalCorrespondence.LF.deg w) := by
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have hu : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by
    rw [deg_mul, deg_zpow, hΦ]; ring
  refine ⟨μ ^ (-LocalCorrespondence.LF.deg w), by rw [norm_zpow, hμ, one_zpow], ?_⟩
  rw [show V.ρ w = V.ρ (w * Φ ^ LocalCorrespondence.LF.deg w) * V.ρ (Φ ^ (-LocalCorrespondence.LF.deg w)) by rw [← map_mul, ← hw],
    ← Matrix.mulVec_mulVec, hfix _ hu, zpow_act V Φ v μ hμ0 hv]

theorem nrm_zero (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by
  simp [LocalCorrespondence.LF.nrm]

theorem norm_det_eq_one_of_irreducible_tempered (V : LocalCorrespondence.WD x n) (hI : V.Irr) (hT : V.IsTemperedParameter) (w : x.W) : ‖(V.ρ w).det‖ = 1 := by
  classical
  obtain ⟨k, d, Vs, hE, hn, j, hsup, hj⟩ := hT
  have hn0 : 0 < n := hI.1
  have hst : ∀ i, LinearMap.range (j i).mulVecLin = ⊥ ∨ LinearMap.range (j i).mulVecLin = ⊤ := by
    intro i
    refine hI.2 _ fun u a ha => ?_
    obtain ⟨z, rfl⟩ := ha
    refine ⟨(Vs i).ρ u *ᵥ z, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [(hj i).2 u, Pi.zero_apply, nrm_zero, one_smul]
  obtain ⟨i0, hi0⟩ : ∃ i, LinearMap.range (j i).mulVecLin = ⊤ := by
    by_contra hc
    push Not at hc
    have hb : ⨆ i, LinearMap.range (j i).mulVecLin = ⊥ := iSup_eq_bot.2 fun i => (hst i).resolve_right (hc i)
    rw [hb] at hsup
    have : (Pi.single ⟨0, hn0⟩ (1 : ℂ) : Fin n → ℂ) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := by rw [hsup]; trivial
    rw [Submodule.mem_bot] at this
    have h1 := congrFun this ⟨0, hn0⟩
    simp at h1
  have hle1 : n ≤ d i0 := by
    have h1 := LinearMap.finrank_range_le (j i0).mulVecLin
    rw [hi0, finrank_top] at h1
    simpa using h1
  have hle2 : d i0 ≤ n := by
    rw [hn]
    exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  have hd : d i0 = n := le_antisymm hle2 hle1
  let e : Fin n ≃ Fin (d i0) := finCongr hd.symm
  let J : LocalCorrespondence.Mat n := (j i0).submatrix id e
  let B : LocalCorrespondence.Mat n := ((Vs i0).ρ w).submatrix e e
  have hJB : V.ρ w * J = J * B := by
    have h1 := (hj i0).2 w
    rw [Pi.zero_apply, nrm_zero, one_smul] at h1
    have h2 := congrArg (fun M => M.submatrix id e) h1
    calc V.ρ w * J = (V.ρ w * j i0).submatrix id e := by
          rw [Matrix.submatrix_mul _ _ id id e Function.bijective_id, Matrix.submatrix_id_id]
      _ = (j i0 * (Vs i0).ρ w).submatrix id e := h2
      _ = J * B := Matrix.submatrix_mul _ _ _ _ _ e.bijective
  have hJ : J.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hJv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    have hsurj : Function.Surjective J.mulVecLin := by
      intro y
      have : y ∈ LinearMap.range (j i0).mulVecLin := by rw [hi0]; trivial
      obtain ⟨z, hz⟩ := this
      refine ⟨z ∘ e, ?_⟩
      rw [← hz]
      ext a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, J, Matrix.submatrix_apply, id, Function.comp]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hinj := (LinearMap.injective_iff_surjective (f := J.mulVecLin)).2 hsurj
    exact hv (hinj (by simpa using hJv))
  have hdet : (V.ρ w).det = B.det := by
    have h1 := congrArg Matrix.det hJB
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm J.det] at h1
    exact mul_right_cancel₀ hJ h1
  rw [hdet, Matrix.det_submatrix_equiv_self, (hE i0).2 w]
  simp [LocalCorrespondence.LF.nrm]

end ArtinGaloisProofs.locBddS
