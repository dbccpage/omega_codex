import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.StabiliserLogarithm
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.JensenTwoConstants

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

section cmoveAlg
variable {S : Type} [CommRing S]

theorem symplectic_mul_inv {T : Mat S (g + g)} (h : IsSymplecticMatrix T) : T * T⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)

theorem symplectic_inv_mul₂ {T : Mat S (g + g)} (h : IsSymplecticMatrix T) : T⁻¹ * T = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)

theorem symplectic_mul_inv_cancel_left {T : Mat S (g + g)} (h : IsSymplecticMatrix T) (B : Mat S (g + g)) :
    T * (T⁻¹ * B) = B := by
  rw [← mul_assoc, symplectic_mul_inv h, one_mul]

theorem symplectic_inv_mul_cancel_left {T : Mat S (g + g)} (h : IsSymplecticMatrix T) (B : Mat S (g + g)) :
    T⁻¹ * (T * B) = B := by
  rw [← mul_assoc, symplectic_inv_mul₂ h, one_mul]
end cmoveAlg

theorem isSymplectic_complexify {T : Mat ℝ (g + g)} (h : IsSymplecticMatrix T) : IsSymplecticMatrix (cx T) := h.map Complex.ofRealHom

theorem complexify_sub_one (T : Mat ℝ n) : cx T - 1 = cx (T - 1) := by
  ext i j
  by_cases h : i = j <;> simp [cx, Matrix.one_apply, h]

section cmoveNm
variable {S : Type} [NormedCommRing S]

theorem matrixNorm_mul_le_one_add_mul (P X : Mat S n) : nm (P * X) ≤ (1 + nm (P - 1)) * nm X := by
  have e : P * X = X + (P - 1) * X := by simp only [sub_mul, one_mul]; abel
  rw [e]
  calc nm (X + (P - 1) * X) ≤ nm X + nm ((P - 1) * X) := nm_add _ _
    _ ≤ nm X + nm (P - 1) * nm X := by linarith [matrixNorm_mul_le₄ (P - 1) X]
    _ = (1 + nm (P - 1)) * nm X := by ring

theorem matrixNorm_mul_le_mul_one_add (X Q : Mat S n) : nm (X * Q) ≤ nm X * (1 + nm (Q - 1)) := by
  have e : X * Q = X + X * (Q - 1) := by simp only [mul_sub, mul_one]; abel
  rw [e]
  calc nm (X + X * (Q - 1)) ≤ nm X + nm (X * (Q - 1)) := nm_add _ _
    _ ≤ nm X + nm X * nm (Q - 1) := by linarith [matrixNorm_mul_le₄ X (Q - 1)]
    _ = nm X * (1 + nm (Q - 1)) := by ring

theorem matrixNorm_mul_sub_one_le (A B : Mat S n) :
    nm (A * B - 1) ≤ nm (A - 1) + nm (B - 1) + nm (A - 1) * nm (B - 1) := by
  have e : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
  rw [e]
  calc nm ((A - 1) + (B - 1) + (A - 1) * (B - 1))
        ≤ nm ((A - 1) + (B - 1)) + nm ((A - 1) * (B - 1)) := nm_add _ _
    _ ≤ _ := by linarith [nm_add (A - 1) (B - 1), matrixNorm_mul_le₄ (A - 1) (B - 1)]
end cmoveNm

theorem exists_real_symplectic_near_frame {r₀ C : ℝ}
    (hnear : ∀ T : Mat ℂ (g + g), IsSymplecticMatrix T → nm (T - 1) ≤ r₀ →
      ∃ s : Mat ℝ (g + g), IsSymplecticMatrix s ∧ Sim T (cx s) ∧ nm (s - 1) ≤ C * nm (T - 1))
    {k : Mat ℝ (g + g)} {T : Mat ℂ (g + g)} (hk : IsSymplecticMatrix k) (hT : IsSymplecticMatrix T)
    (h : nm (cx k * T * (cx k)⁻¹ - 1) ≤ r₀) :
    ∃ s : Mat ℝ (g + g), IsSymplecticMatrix s ∧ Sim (cx k * T) (cx (s * k)) ∧
      nm (s - 1) ≤ C * nm (cx k * T * (cx k)⁻¹ - 1) := by
  have hK := isSymplectic_complexify hk
  obtain ⟨s, hs, hsim, hsn⟩ := hnear _ ((hK.mul hT).mul hK.inv) h
  refine ⟨s, hs, ?_, hsn⟩
  have := hsim.mul_right (cx k)
  rwa [mul_assoc (cx k * T), symplectic_inv_mul₂ hK, mul_one, ← complexifyMatrix_mul₂] at this

theorem smallness_propagates_along_step {ε r₀ C r ρ c : ℝ}
    (hε : ∀ (W : Submodule ℂ (Ten ℂ J (g + g))) (k T : Mat ℂ (g + g)), IsSymplecticMatrix k →
      T ∈ stabG W → nm (k * T * k⁻¹ - 1) ≤ ε → ∃ Y ∈ stabL W, NormedSpace.exp Y = T ∧
        nm (k * Y * k⁻¹) ≤ 2 * nm (k * T * k⁻¹ - 1))
    (hnear : ∀ T : Mat ℂ (g + g), IsSymplecticMatrix T → nm (T - 1) ≤ r₀ →
      ∃ s : Mat ℝ (g + g), IsSymplecticMatrix s ∧ Sim T (cx s) ∧ nm (s - 1) ≤ C * nm (T - 1))
    (hC : 0 ≤ C) (hr : 0 < r) (hrε : 13 * r ≤ ε) (hr₀ : 104 * r ≤ r₀) (hrC : C * (104 * r) ≤ 1)
    (hr1 : 52 * r ≤ 1) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hc0 : 0 ≤ c)
    (hc : ∀ (f : ℂ → ℂ) (T L : ℝ), 0 ≤ T → 0 ≤ L →
      (∀ z, ‖z‖ ≤ 2 → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ Real.exp L) →
      (∀ z, ‖z‖ ≤ ρ / (52 * r) → ‖z‖ ≤ 2 → ‖f z‖ ≤ Real.exp (-T)) →
        ‖f 1‖ ≤ Real.exp (L - c * T))
    {W : Submodule ℝ (Ten ℝ J (g + g))} {Φ : Mat ℂ (g + g) → ℂ} {k k' : Mat ℝ (g + g)} {L t : ℝ}
    (hΦ : Hol Φ) (hs : Step W r k k') (hL : 0 ≤ L)
    (norms_le_uniformBound : ∀ s, IsSymplecticMatrix s → nm s ≤ 2 * nm k → ‖Φ (cx s)‖ ≤ Real.exp L)
    (ht : Tiny W Φ k ρ (Real.exp (-t))) : Tiny W Φ k' ρ (Real.exp (L - c * t)) := by
  intro T' hT' hT'n
  obtain ⟨hk, hk', hn, Ts, hTs, hTsn, hsim⟩ := hs
  have hK := isSymplectic_complexify hk
  have hK' := isSymplectic_complexify hk'
  obtain ⟨s', hs', hsim', -⟩ := exists_real_symplectic_near_frame hnear hk' hT'.1 (by linarith)
  have hU' : InU (cx k' * T') := ⟨s' * k', hs'.mul hk', hsim'⟩
  have hQ : nm (cx k' * (cx k)⁻¹ - 1) ≤ r := by
    rw [← complexifyMatrix_inv, ← complexifyMatrix_mul₂, complexify_sub_one, matrixNorm_complexify]; exact hn
  have hPQ : cx k' * (cx k)⁻¹ * (cx k * (cx k')⁻¹) = 1 := by
    simp only [mul_assoc, symplectic_inv_mul_cancel_left hK, symplectic_mul_inv hK']
  have hP : nm (cx k * (cx k')⁻¹ - 1) ≤ 2 * r := by
    rw [← Matrix.inv_eq_right_inv hPQ]
    have := matrixNorm_inv_sub_one_le (T := cx k' * (cx k)⁻¹) (by linarith)
    linarith [this.2]
  have hT'k : nm (cx k * T' * (cx k)⁻¹ - 1) ≤ 6 * ρ := by
    have e : cx k * T' * (cx k)⁻¹ - 1 =
        cx k * (cx k')⁻¹ * (cx k' * T' * (cx k')⁻¹ - 1) * (cx k' * (cx k)⁻¹) := by
      simp only [mul_sub, sub_mul, mul_one, mul_assoc, symplectic_inv_mul_cancel_left hK', symplectic_mul_inv hK]
    rw [e]
    have h1 := matrixNorm_nonneg₅ (cx k * (cx k')⁻¹ - 1)
    have h2 := matrixNorm_nonneg₅ (cx k' * T' * (cx k')⁻¹ - 1)
    have h3 := matrixNorm_nonneg₅ (cx k' * (cx k)⁻¹ - 1)
    have hPY : nm (cx k * (cx k')⁻¹ * (cx k' * T' * (cx k')⁻¹ - 1)) ≤ 2 * ρ :=
      (matrixNorm_mul_le_one_add_mul _ _).trans (by nlinarith)
    have h4 := matrixNorm_nonneg₅ (cx k * (cx k')⁻¹ * (cx k' * T' * (cx k')⁻¹ - 1))
    exact (matrixNorm_mul_le_mul_one_add _ _).trans (by nlinarith)
  have hZ : Ts * T' ∈ stabG (bc ℂ W) := mul_mem_stabilizerGroup hTs hT'
  have eZ : cx k * (Ts * T') * (cx k)⁻¹ =
      (cx k * Ts * (cx k)⁻¹) * (cx k * T' * (cx k)⁻¹) := by
    simp only [mul_assoc, symplectic_inv_mul_cancel_left hK]
  have hZn : nm (cx k * (Ts * T') * (cx k)⁻¹ - 1) ≤ 13 * r := by
    rw [eZ]
    refine (matrixNorm_mul_sub_one_le _ _).trans ?_
    have hab := mul_le_mul hTsn hT'k (matrixNorm_nonneg₅ _) hr.le
    nlinarith [mul_nonneg hr.le (by linarith : (0 : ℝ) ≤ 1 - ρ)]
  obtain ⟨Y, hY, hYe, hYn⟩ := hε (bc ℂ W) (cx k) (Ts * T') hK hZ (by linarith)
  obtain ⟨Ls, hLs⟩ := exists_submodule_eq_stabilizerLie (bc ℂ W)
  have hzY : ∀ z : ℂ, z • Y ∈ stabL (bc ℂ W) := by
    intro z; rw [← hLs] at hY ⊢; exact Ls.smul_mem z hY
  have hE : ∀ z : ℂ, NormedSpace.exp (z • Y) ∈ stabG (bc ℂ W) := fun z => exp_mem_stabiliser_of_mem_stabiliserLie (hzY z)
  have hconj : ∀ z : ℂ, cx k * NormedSpace.exp (z • Y) * (cx k)⁻¹ =
      NormedSpace.exp (z • (cx k * Y * (cx k)⁻¹)) := by
    intro z
    rw [← Matrix.exp_conj _ _ hK.isUnit, Matrix.mul_smul, Matrix.smul_mul]
  have hXn : nm (cx k * Y * (cx k)⁻¹) ≤ 26 * r := by linarith
  have hexpb : ∀ z : ℂ, ‖z‖ ≤ 2 →
      nm (cx k * NormedSpace.exp (z • Y) * (cx k)⁻¹ - 1) ≤ 2 * (‖z‖ * (26 * r)) := by
    intro z hz
    have h1 : nm (z • (cx k * Y * (cx k)⁻¹)) ≤ ‖z‖ * (26 * r) :=
      (nm_smul _ _).trans (mul_le_mul_of_nonneg_left hXn (norm_nonneg _))
    rw [hconj]
    exact (entryNorm_exp_sub_one_le (h1.trans (by nlinarith [norm_nonneg z]))).trans (by linarith)
  have hfr : ∀ z : ℂ, ‖z‖ ≤ 2 → ∃ s : Mat ℝ (g + g), IsSymplecticMatrix s ∧
      Sim (cx k * NormedSpace.exp (z • Y)) (cx (s * k)) ∧ nm (s * k) ≤ 2 * nm k := by
    intro z hz
    have hb' : nm (cx k * NormedSpace.exp (z • Y) * (cx k)⁻¹ - 1) ≤ 104 * r := by
      nlinarith [hexpb z hz, norm_nonneg z]
    obtain ⟨s, hs, hsim, hsn⟩ := exists_real_symplectic_near_frame hnear hk (hE z).1 (by linarith)
    refine ⟨s, hs, hsim, (matrixNorm_mul_le_one_add_mul _ _).trans ?_⟩
    have : nm (s - 1) ≤ 1 := hsn.trans ((mul_le_mul_of_nonneg_left hb' hC).trans hrC)
    nlinarith [matrixNorm_nonneg₅ k]
  have hval : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖Φ (cx k * NormedSpace.exp (z • Y))‖ ≤ Real.exp L := by
    intro z hz
    obtain ⟨s, hs, hsim, hsn⟩ := hfr z hz
    rw [hΦ.2 _ _ ⟨s * k, hs.mul hk, Sim.refl _⟩ hsim]
    exact norms_le_uniformBound _ (hs.mul hk) hsn
  have hdiff : ∀ z : ℂ, ‖z‖ ≤ 2 →
      DifferentiableAt ℂ (fun w : ℂ => Φ (cx k * NormedSpace.exp (w • Y))) z := by
    intro z hz
    obtain ⟨s, hs, hsim, -⟩ := hfr z hz
    have h1 := hΦ.1 _ ⟨s * k, hs.mul hk, hsim⟩
    refine h1.comp (f := fun w : ℂ => of.symm (cx k * NormedSpace.exp (w • Y))) z ?_
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    simp only [Matrix.of_symm_apply, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ =>
      (hasDerivAt_exp_entry Y z l j).differentiableAt.const_mul _
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ ρ / (52 * r) → ‖z‖ ≤ 2 →
      ‖Φ (cx k * NormedSpace.exp (z • Y))‖ ≤ Real.exp (-t) := by
    intro z hz hz2
    refine ht _ (hE z) ((hexpb z hz2).trans ?_)
    have h1 : ‖z‖ * (26 * r) ≤ ρ / (52 * r) * (26 * r) :=
      mul_le_mul_of_nonneg_right hz (by linarith)
    have hr' : r ≠ 0 := hr.ne'
    have e : ρ / (52 * r) * (26 * r) = ρ / 2 := by field_simp; ring
    linarith
  have hf1 : Φ (cx k' * T') = Φ (cx k * NormedSpace.exp ((1 : ℂ) • Y)) := by
    rw [one_smul, hYe, ← mul_assoc]
    exact (hΦ.2 _ _ hU' (hsim.mul_right T')).symm
  rw [hf1]
  by_cases htt : 0 ≤ t
  · exact hc (fun w => Φ (cx k * NormedSpace.exp (w • Y))) t L htt hL
      (fun z hz => ⟨hdiff z hz, hval z hz⟩) hsmall
  · refine (hval 1 (by norm_num)).trans (Real.exp_le_exp.2 ?_)
    have : c * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 (not_le.1 htt).le
    linarith

variable {W : Submodule ℝ (Ten ℝ J (g + g))} {r : ℝ} {m : ℕ} {k k' k'' a : Mat ℝ (g + g)}

theorem isSymplectic_of_step_chain {c : ℕ → Mat ℝ (g + g)} (h0 : IsSymplecticMatrix (c 0))
    (hc : ∀ i < m, Step W r (c i) (c (i + 1))) : ∀ i ≤ m, IsSymplecticMatrix (c i) := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i _ => exact (hc i (by omega)).2.1

theorem matrixNorm_le_two_mul_of_step (h : Step W r k k') (hr : r ≤ 1) : nm k' ≤ 2 * nm k := by
  obtain ⟨hk, -, hn, -⟩ := h
  have e : k' = (k' * k⁻¹ - 1) * k + k := by
    rw [sub_mul, mul_assoc, symplectic_inv_mul₂ hk, mul_one, one_mul, sub_add_cancel]
  calc nm k' = nm ((k' * k⁻¹ - 1) * k + k) := by rw [← e]
    _ ≤ nm ((k' * k⁻¹ - 1) * k) + nm k := nm_add _ _
    _ ≤ r * nm k + nm k := by
      linarith [(matrixNorm_mul_le₄ (k' * k⁻¹ - 1) k).trans (mul_le_mul_of_nonneg_right hn (matrixNorm_nonneg₅ k))]
    _ ≤ 2 * nm k := by nlinarith [matrixNorm_nonneg₅ k]

theorem step_refl_of_isSymplectic (hk : IsSymplecticMatrix k) (hr : 0 ≤ r) : Step W r k k := by
  refine ⟨hk, hk, ?_, 1, one_mem_stabilizerGroup, ?_, ?_⟩
  · rw [symplectic_mul_inv hk, sub_self, eq_zero_of_nm_eq_zero.mpr rfl]; exact hr
  · rw [mul_one, symplectic_mul_inv (isSymplectic_complexify hk), sub_self, eq_zero_of_nm_eq_zero.mpr rfl]; exact hr
  · rw [mul_one]; exact Sim.refl _

theorem complexify_mem_stabilizer_baseChange (ha : a ∈ stabG W) : cx a ∈ stabG (bc ℂ W) :=
  (map_mem_stabilizerGroup_baseChange_iff (R := ℝ) (S := ℂ)).2 ha

theorem step_mul_of_mem_stabilizer (hk : IsSymplecticMatrix k) (ha : a ∈ stabG W) (hn : nm (k * a * k⁻¹ - 1) ≤ r) :
    Step W r k (k * a) := by
  refine ⟨hk, hk.mul ha.1, hn, cx a, complexify_mem_stabilizer_baseChange ha, ?_, ?_⟩
  · rw [← complexifyMatrix_mul₂, ← complexifyMatrix_inv, ← complexifyMatrix_mul₂, complexify_sub_one, matrixNorm_complexify]; exact hn
  · rw [complexifyMatrix_mul₂]; exact Sim.refl _

theorem step_mul_right_of_mem_stabilizer (hs : Step W r k k') (ha : a ∈ stabG W) :
    Step W r (k * a) (k' * a) := by
  obtain ⟨hk, hk', hn, T, hT, hTn, hsim⟩ := hs
  have hA : IsSymplecticMatrix (cx a) := isSymplectic_complexify ha.1
  refine ⟨hk.mul ha.1, hk'.mul ha.1, ?_, (cx a)⁻¹ * T * cx a,
    mul_mem_stabilizerGroup (mul_mem_stabilizerGroup (inv_mem_stabilizerGroup (complexify_mem_stabilizer_baseChange ha)) hT) (complexify_mem_stabilizer_baseChange ha), ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, mul_assoc, symplectic_mul_inv_cancel_left ha.1]; exact hn
  · rw [complexifyMatrix_mul₂, Matrix.mul_inv_rev]
    have e : cx k * cx a * ((cx a)⁻¹ * T * cx a) * ((cx a)⁻¹ * (cx k)⁻¹) =
        cx k * T * (cx k)⁻¹ := by
      simp only [mul_assoc, symplectic_mul_inv_cancel_left hA]
    rw [e]; exact hTn
  · rw [complexifyMatrix_mul₂, complexifyMatrix_mul₂]
    have e : cx k * cx a * ((cx a)⁻¹ * T * cx a) = cx k * T * cx a := by
      simp only [mul_assoc, symplectic_mul_inv_cancel_left hA]
    rw [e]; exact hsim.mul_right _

theorem Reach.matrixNorm_le_two_pow_mul_of_reach (h : Reach W r m k k') (hr : r ≤ 1) : nm k' ≤ 2 ^ m * nm k := by
  obtain ⟨c, h0, hm, hc⟩ := h
  have key : ∀ i ≤ m, nm (c i) ≤ 2 ^ i * nm (c 0) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      calc nm (c (i + 1)) ≤ 2 * nm (c i) := matrixNorm_le_two_mul_of_step (hc i (by omega)) hr
        _ ≤ 2 * (2 ^ i * nm (c 0)) := by linarith [ih (by omega)]
        _ = 2 ^ (i + 1) * nm (c 0) := by ring
  rw [← hm, ← h0]; exact key m le_rfl

theorem Reach.isSymplectic_of_reach (h : Reach W r m k k') (hk : IsSymplecticMatrix k) : IsSymplecticMatrix k' := by
  obtain ⟨c, h0, hm, hc⟩ := h
  rw [← hm]; exact isSymplectic_of_step_chain (by rw [h0]; exact hk) hc m le_rfl

theorem Reach.snoc (h : Reach W r m k k') (h' : Step W r k' k'') : Reach W r (m + 1) k k'' := by
  obtain ⟨c, h0, hm, hc⟩ := h
  refine ⟨fun i => if i ≤ m then c i else k'', by simp [h0], by simp, ?_⟩
  intro i hi
  dsimp only
  by_cases him : i < m
  · rw [if_pos (by omega : i ≤ m), if_pos (by omega : i + 1 ≤ m)]; exact hc i him
  · have him' : i = m := by omega
    rw [if_pos (by omega : i ≤ m), if_neg (by omega : ¬ i + 1 ≤ m), him', hm]; exact h'

theorem Reach.mono (h : Reach W r m k k') (hk : IsSymplecticMatrix k) (hr : 0 ≤ r) {m' : ℕ} (hm : m ≤ m') :
    Reach W r m' k k' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction j with
  | zero => exact h
  | succ j ih => exact (ih (by omega)).snoc (step_refl_of_isSymplectic (h.isSymplectic_of_reach hk) hr)

theorem Reach.translate (h : Reach W r m k k') (hk : IsSymplecticMatrix k) (ha : a ∈ stabG W)
    (hn : nm (k * a * k⁻¹ - 1) ≤ r) : Reach W r (m + 1) k (k' * a) := by
  obtain ⟨c, h0, hm, hc⟩ := h
  refine ⟨fun i => if i = 0 then k else c (i - 1) * a, by simp, by simp [hm], ?_⟩
  intro i hi
  cases i with
  | zero => simpa [h0] using step_mul_of_mem_stabilizer hk ha hn
  | succ i => simpa using step_mul_right_of_mem_stabilizer (hc i (by omega)) ha

theorem move (g : ℕ) (J : Type) [Fintype J] [DecidableEq J] : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ ρ > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (W : Submodule ℝ (Ten ℝ J (g + g))) (Φ) (m : ℕ) (k k')
      (T L : ℝ), Hol Φ → IsSymplecticMatrix k → Reach W r m k k' → 0 ≤ L →
      (∀ s, IsSymplecticMatrix s → nm s ≤ 2 ^ (m + 1) * nm k → ‖Φ (cx s)‖ ≤ Real.exp L) →
      Tiny W Φ k ρ (Real.exp (-T)) → ‖Φ (cx k')‖ ≤ Real.exp (m * L - c ^ m * T) := by
  obtain ⟨ε, hε0, hε⟩ := exists_log_stab ℂ g J
  obtain ⟨r₀, C, hr₀, hC, hnear⟩ := exists_near g
  have hC0 : (0 : ℝ) < 104 * C := by linarith
  set r := min (ε / 13) (min (r₀ / 104) (1 / (104 * C))) with hrdef
  have hr : 0 < r := lt_min (div_pos hε0 (by norm_num))
    (lt_min (div_pos hr₀ (by norm_num)) (div_pos one_pos hC0))
  have hr1 : r ≤ ε / 13 := min_le_left _ _
  have hr2 : r ≤ r₀ / 104 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ 1 / (104 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hrC : C * (104 * r) ≤ 1 := by
    have := (le_div_iff₀ hC0).1 hr3; linarith
  have h52 : 52 * r ≤ 1 := by nlinarith
  refine ⟨r, hr, by linarith, fun ρ hρ => ?_⟩
  set ρ' := min ρ r with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ hr
  have hρ'r : ρ' ≤ r := min_le_right _ _
  obtain ⟨c, hc0, hc1, hc⟩ := two_constants (ρ := ρ' / (52 * r)) (div_pos hρ' (by linarith))
  refine ⟨c, hc0, hc1, fun W Φ m k k' T L hΦ hk hR hL norms_le_uniformBound htiny => ?_⟩
  obtain ⟨ch, h0, hm, hst⟩ := hR
  have hsp : ∀ i ≤ m, IsSymplecticMatrix (ch i) := isSymplectic_of_step_chain (by rw [h0]; exact hk) hst
  have hnm : ∀ i ≤ m, nm (ch i) ≤ 2 ^ i * nm k := fun i hi =>
    Reach.matrixNorm_le_two_pow_mul_of_reach (W := W) (r := r) (m := i) (k := k) (k' := ch i)
      ⟨ch, h0, rfl, fun j hj => hst j (by omega)⟩ (by linarith)
  have key : ∀ i ≤ m, Tiny W Φ (ch i) ρ' (Real.exp (i * L - c ^ i * T)) := by
    intro i hi
    induction i with
    | zero =>
      intro T' hT' hn
      rw [h0] at hn ⊢
      simpa using htiny T' hT' (hn.trans (min_le_left _ _))
    | succ i ih =>
      have hti : Tiny W Φ (ch i) ρ' (Real.exp (-(c ^ i * T - i * L))) := by
        have := ih (by omega)
        rwa [show -(c ^ i * T - i * L) = (i : ℝ) * L - c ^ i * T by ring]
      have hb : ∀ s, IsSymplecticMatrix s → nm s ≤ 2 * nm (ch i) → ‖Φ (cx s)‖ ≤ Real.exp L := by
        intro s hs hsn
        apply norms_le_uniformBound s hs
        have h1 := hnm i (by omega)
        have h2 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc nm s ≤ 2 * (2 ^ i * nm k) := by linarith
          _ = 2 ^ (i + 1) * nm k := by ring
          _ ≤ 2 ^ (m + 1) * nm k := mul_le_mul_of_nonneg_right h2 (matrixNorm_nonneg₅ k)
      have h := smallness_propagates_along_step hε hnear (by linarith) hr (by linarith) (by linarith) hrC h52
        hρ' hρ'r hc0.le hc hΦ (hst i (by omega)) hL hb hti
      intro T' hT' hn
      refine (h T' hT' hn).trans (Real.exp_le_exp.2 ?_)
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) (Nat.cast_nonneg (α := ℝ) i)) hL]
  have hfin := key m le_rfl 1 one_mem_stabilizerGroup (by
    rw [mul_one, symplectic_mul_inv (isSymplectic_complexify (hsp m le_rfl)), sub_self, eq_zero_of_nm_eq_zero.mpr rfl]
    exact hρ'.le)
  rw [mul_one, hm] at hfin
  exact hfin

end MumfordTateTateForms
