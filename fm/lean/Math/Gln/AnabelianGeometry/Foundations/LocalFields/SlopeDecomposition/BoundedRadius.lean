import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.TailEstimate
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.LatticeBasis
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {si : K ≃+* K} {π : K}
open scoped ZeroAtInfty

theorem ultrametric_norm_mulVec_apply_le {ι κ : Type} [Fintype κ] (X : Matrix ι κ K) (y : κ → K) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (i : ι) (hX : ∀ k, ‖X i k‖ ≤ a) (hY : ∀ k, ‖y k‖ ≤ b) : ‖(X *ᵥ y) i‖ ≤ a * b :=
  ultrametric_norm_matrix_mul_apply_le X (Matrix.of fun k (_ : Unit) => y k) ha hb i () hX hY

theorem ultrametric_norm_add_le₆ {x y : K} {a : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) : ‖x + y‖ ≤ a :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem ultrametric_norm_sub_le₆ {x y : K} {a : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) : ‖x - y‖ ≤ a := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le₆ hx (by rwa [norm_neg])

theorem exists_complement_basis_lattice (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    {h D : ℕ} (L : (Fin h → K) → Prop) (ad : ∀ x y, L x → L y → L (x + y))
    (sm : ∀ (c : K) x, ‖c‖ ≤ 1 → L x → L (c • x)) (bd : ∀ x, L x → ∀ i, ‖x i‖ ≤ 1)
    (Q1 : Matrix (Fin h) (Fin D) K) (R1 : Matrix (Fin D) (Fin h) K) (e11 : R1 * Q1 = 1)
    (hL : ∀ x, L x → R1 *ᵥ x = 0) {r b : ℝ} (r0 : 0 < r) (hr : ∀ x, R1 *ᵥ x = 0 → (∀ i, ‖x i‖ ≤ r) → L x)
    (b1 : 1 ≤ b) (bQ : ∀ i j, ‖Q1 i j‖ ≤ b) (bR : ∀ i j, ‖R1 i j‖ ≤ b) {c : K} (hc : b * b / r < ‖c‖) :
    ∃ (n : ℕ) (Q2 : Matrix (Fin h) (Fin n) K) (R2 : Matrix (Fin n) (Fin h) K),
      fromCols Q1 Q2 * fromRows R1 R2 = 1 ∧ fromRows R1 R2 * fromCols Q1 Q2 = 1 ∧ (∀ j, L (Q2.col j)) ∧
      (∀ x, L (x - Q1 *ᵥ (R1 *ᵥ x)) → ∀ i, ‖(R2 *ᵥ x) i‖ ≤ 1) ∧ ∀ i j, ‖R2 i j‖ ≤ ‖c‖ := by
  obtain ⟨n, Q2, inj, hQ⟩ := exists_lattice_basis_matrix₂ h0 h1 hd L (hr 0 (mulVec_zero _) fun _ => by simpa using r0.le) ad sm bd
  have cl : ∀ j, L (Q2.col j) := fun j => (hQ _).2
    ⟨Pi.single j 1, fun i => by rw [Pi.single_apply]; split_ifs <;> simp, mulVec_single_one _ _⟩
  have e12 : R1 * Q2 = 0 := by ext i j; exact congrFun (hL _ (cl j)) i
  have pr : ∀ x, R1 *ᵥ (x - Q1 *ᵥ (R1 *ᵥ x)) = 0 := fun x => by
    rw [mulVec_sub, mulVec_mulVec, e11, one_mulVec, sub_self]
  have sc : ∀ (x : Fin h → K) (c : K) (β : ℝ), R1 *ᵥ x = 0 → (∀ i, ‖x i‖ ≤ β) → 0 < ‖c‖ → β / r < ‖c‖ →
      L (c⁻¹ • x) := fun x c β hx hb c0 hc => hr _ (by rw [mulVec_smul, hx, smul_zero]) fun i => by
    rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ c0]
    exact (hb i).trans ((div_lt_iff₀ r0).1 hc).le
  obtain ⟨Q', q1, q2⟩ := exists_inverse_of_bijective_mulVec (fromCols Q1 Q2) ⟨(injective_iff_map_eq_zero (fromCols Q1 Q2).mulVecLin).2
    fun x hx => by
      have hx : Q1 *ᵥ (x ∘ Sum.inl) + Q2 *ᵥ (x ∘ Sum.inr) = 0 := (fromCols_mulVec _ _ _).symm.trans hx
      have a := congrArg (R1 *ᵥ ·) hx
      simp only [mulVec_add, mulVec_mulVec, e11, e12, one_mulVec, zero_mulVec, add_zero, mulVec_zero] at a
      rw [a, mulVec_zero, zero_add] at hx
      have a' := inj (hx.trans (mulVec_zero _).symm)
      funext i; cases i
      exacts [congrFun a _, congrFun a' _], fun x => by
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm K (‖x - Q1 *ᵥ (R1 *ᵥ x)‖ / r)
      have c0 : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hc
      obtain ⟨y, -, hy⟩ := (hQ _).1 (sc _ c _ (pr x) (norm_le_pi_norm _) c0 hc)
      exact ⟨Sum.elim (R1 *ᵥ x) (c • y), by
        rw [fromCols_mulVec_sumElim, mulVec_smul, hy, smul_inv_smul₀ (norm_pos_iff.1 c0), add_sub_cancel]⟩⟩
  rw [← fromRows_toRows Q'] at q1 q2
  have : Q'.toRows₁ = R1 := by
    rw [← Matrix.mul_one R1, ← q1, fromCols_mul_fromRows, Matrix.mul_add, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, e11, e12]; simp
  rw [this] at q1 q2
  have q3 := q2
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at q3
  have k : ∀ x, L (x - Q1 *ᵥ (R1 *ᵥ x)) → ∀ i, ‖(Q'.toRows₂ *ᵥ x) i‖ ≤ 1 := fun x hx i => by
    obtain ⟨y, hy, e⟩ := (hQ _).1 hx
    have a := congrArg (Q'.toRows₂ *ᵥ ·) e
    simp only [mulVec_sub] at a
    rw [mulVec_mulVec, mulVec_mulVec, q3.2.2.1, q3.2.2.2, one_mulVec, zero_mulVec, sub_zero] at a
    exact a ▸ hy i
  refine ⟨n, Q2, _, q1, q2, cl, k, fun i j => ?_⟩
  have c0 : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hc
  have := k (c⁻¹ • Pi.single j 1) (by
    rw [mulVec_smul, mulVec_smul, ← smul_sub]
    refine sc _ c _ (pr _) (fun u => ultrametric_norm_sub_le₆ ?_ ?_) c0 hc
    · rw [Pi.single_apply]; split_ifs <;> simp <;> nlinarith
    · rw [mulVec_single_one]
      exact ultrametric_norm_mulVec_apply_le _ _ (by linarith) (by linarith) u (bQ u) fun k => bR k j) i
  rwa [mulVec_smul, mulVec_single_one, Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ c0, mul_one] at this

omit [IsUltrametricDist K] in
theorem exists_zeroAtInfty_extendByZero (h : ℕ) : ∃ ex : (Fin h → K) →ₗ[K] C₀(ℕ, K), (∀ x (u : Fin h), ex x u = x u) ∧
    ∀ x u, h ≤ u → ex x u = 0 := by
  have a : ∀ (x : Fin h → K) n, Fintype.linearCombination K (fun u : Fin h => (zeroAtInftySingle u.1 : C₀(ℕ, K))) x n =
      ∑ u, if n = u.1 then x u else 0 := fun x n => by
    rw [Fintype.linearCombination_apply, zeroAtInfty_finset_sum_apply]
    simp [zeroAtInftySingle_apply]
  refine ⟨_, fun x u => ?_, fun x u hu => (a x u).trans ?_⟩
  · rw [a]; simp [Fin.val_inj]
  · exact Finset.sum_eq_zero fun w _ => if_neg (by omega)

omit [IsUltrametricDist K] in
theorem tsum_eq_sum_fin_of_eq_zero {h : ℕ} (f : ℕ → K) (hf : ∀ u, h ≤ u → f u = 0) : ∑' u, f u = ∑ u : Fin h, f u := by
  rw [Fin.sum_univ_eq_sum_range]
  exact tsum_eq_sum fun u hu => hf u (by simpa using hu)

theorem exists_radius_norm_iterate_le_one (hs : ∀ x, ‖si x‖ = ‖x‖) {Φ : ℕ → ℕ → K} (hΦ : HasDecayingEntries Φ)
    {φ : C₀(ℕ, K) →+ C₀(ℕ, K)} (f1 : ∀ v, ⇑(φ v) = ap si Φ v)
    (H : ∃ n, ∀ i, n ≤ i → ∀ m, HasNullIterates si Φ m → (∀ u, ‖m u‖ ≤ 1) → ∀ u, ‖(ap si Φ)^[i] m u‖ ≤ 1) :
    ∃ r > 0, ∀ m : C₀(ℕ, K), HasNullIterates si Φ m → (∀ u, ‖m u‖ ≤ r) → ∀ i u, ‖φ^[i] m u‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := H
  obtain ⟨A, A0, hA⟩ := exists_bound_of_decaying_matrix hΦ
  have A1 : 1 ≤ A + 1 := by linarith
  refine ⟨((A + 1) ^ n)⁻¹, by positivity, fun m hm hb i u => ?_⟩
  rcases le_total n i with h | h
  · rw [coe_iterate_eq_iterate_ap f1]
    exact hn i h m hm (fun u => (hb u).trans (inv_le_one_of_one_le₀ (one_le_pow₀ A1))) u
  have : ∀ i, ‖φ^[i] m‖ ≤ (A + 1) ^ i * ((A + 1) ^ n)⁻¹ := fun i => by
    induction i with
    | zero => simpa using zeroAtInfty_norm_le_of_forall_le _ (by positivity) hb
    | succ i ih =>
      refine zeroAtInfty_norm_le_of_forall_le _ (by positivity) fun u => ?_
      rw [Function.iterate_succ_apply', f1, pow_succ', mul_assoc]
      exact (norm_ap_le hs Φ u (hA u) _).trans (by gcongr; linarith)
  refine (zeroAtInfty_norm_apply_le _ u).trans ((this i).trans ?_)
  rw [mul_inv_le_iff₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ A1 h

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
