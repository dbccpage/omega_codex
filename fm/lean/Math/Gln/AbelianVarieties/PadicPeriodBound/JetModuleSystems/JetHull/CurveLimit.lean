import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.BijectiveOperators
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.Tightness


open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open PP PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
theorem scS {t : ℝ} (h : 1 ≤ t) : 0 < (sc t : ℝ) ∧ (sc t : ℝ) ^ 2 * t = 1 ∧ (sc t : ℝ) ≤ 1 := by
  have e : (sc t : ℝ) ^ 2 * t = 1 := by rw [sc_sq (by linarith), inv_mul_cancel₀ (by linarith)]
  exact ⟨(sc t).coe_nonneg.lt_of_ne fun z => by simp [← z] at e, e, by nlinarith [sq_nonneg (sc t : ℝ)]⟩
theorem tail {L : Type} [RkLat L] {x : Fil L} {t B ε : ℝ} (t1 : 1 ≤ t) (B0 : 0 < B) (e : 0 < ε) (h : nrm x ^ 2 ≤ B * t)
    (k : ∀ r : ℝ≥0, 0 < r → dist x (x.clip r) ≤ 4 * nrm x ^ 2 / r) : dist (sc t • x) ((sc t • x).clip (4 * B / ε).toNNReal) ≤ ε := by
  obtain ⟨s0, s1, -⟩ := scS t1
  have r0 : 0 < 4 * B / ε := by positivity
  have n0 : sc t ≠ 0 := NNReal.coe_ne_zero.1 s0.ne'
  rw [← mul_inv_cancel_left₀ n0 (Real.toNNReal _), Fil.smul_clip n0, HCone.dist_smul]
  refine (mul_le_mul_of_nonneg_left ((k _ (by positivity)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_four)
    (by positivity))) s0.le).trans_eq ?_
  rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ r0.le]
  field_simp
  exact s1
theorem Cv2.use {F k τ : Type} [Field F] [Field k] {W : LeveledPartitionPartyModel F} {z : (τ → ℤ) → W.M.F} {ν i : ℕ} {ε R η : ℝ} (h : Cv2 z ν i ε R) (ρ : FieldMatrixRepresentation F k)
    {m m' : PointNilpotentModule k τ i} {θ P} (tw : IntertwinesOffShare m m' θ ν (η / 3)) (B : Bij (θ ⊗ₖ θᵀ + P)) (r : P.rank ≤ η / 3 * card (m.κ × m'.κ)) (c : ℝ≥0) :
    dist (op (ρ.m (θ ⊗ₖ θᵀ + P)) (ds fun x => c • z (m.w x.1.1))) (ds fun x => c • z (m'.w x.1.1)) ≤ c * (ε + R * √η) := by
  obtain ⟨β, β', _, _, δ, δ', k₁, k₂⟩ := (tw.three P).rp ρ
  have := h ((m.rp (scal k m'.κ)).rp ρ) ((m'.rp (scal k m.κ)).rp ρ) _ η (B.rp ρ) (Tw3.two ⟨β, β', _, _, δ, δ', k₁.trans (by
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (show _ ≤ η * card (m.κ × m'.κ) by linarith) (Nat.cast_nonneg _)) ?_
    rw [mul_assoc, ← Nat.cast_mul, ← card_prod]), k₂⟩)
  obtain ⟨f, -, -, hf⟩ := exists_map_inducing_operator (W := W) (B.rp ρ)
  rw [directSum_smul_comm, directSum_smul_comm, hf, f.smul, HCone.dist_smul, ← hf]
  exact mul_le_mul_of_nonneg_left this c.2
theorem nums {t E ε ρ x y : ℝ} (t1 : 1 ≤ t) (E1 : 1 ≤ E) (e : 0 < ε) (ρ0 : 0 < ρ) (l : x ≤ y) (hρ : y * E / ρ = ε / 4) (t₄ : 4 / ε ≤ t) :
    sc t * ((E * t)⁻¹ ^ 1 + x * (E * t) / (ρ / sc t) + ρ / sc t * √((ε / 4 / ρ) ^ 2)) < ε := by
  obtain ⟨s0, s1, s2⟩ := scS t1
  have a₁ : (E * t)⁻¹ ^ 1 ≤ ε / 4 := by
    rw [pow_one, ← inv_div]; exact inv_anti₀ (by positivity) (t₄.trans (le_mul_of_one_le_left (by linarith) E1))
  have a₂ : (sc t : ℝ) * (x * (E * t) / (ρ / sc t)) ≤ ε / 4 := by
    refine le_trans (b := sc t * (y * (E * t) / (ρ / sc t))) (by gcongr) (Eq.le (Eq.trans ?_ hρ))
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    congr 1; linear_combination y * E * s1
  have a₃ : (sc t : ℝ) * (ρ / sc t * √((ε / 4 / ρ) ^ 2)) = ε / 4 := by rw [Real.sqrt_sq (by positivity)]; field_simp
  have := mul_le_mul s2 a₁ (by positivity) zero_le_one
  rw [mul_add, mul_add]; linarith
theorem curveLimit_of_moduleCurveBound (hZ : JetSumStatement) (hC : JetModuloSmallSubspaceStatement) : JetWindowLimitStatement := fun w => by
  obtain ⟨C, hC⟩ := hC w 1
  refine ⟨C + 1, fun {A} 𝒮 b q k _ rp L h t a T τ _ 𝓜 D ν i n c G ι κ m m' θ z ⟨top, E₀, hE⟩ nw hs Q tw hz => ?_⟩
  obtain ⟨E, E1, hE⟩ : ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ j in (b.U : Filter ℕ), 1 ≤ t j ∧ 7 ≤ (q j).1 ∧ Real.log (q j).1 ≤ E * t j := ⟨max 1 E₀, le_max_left _ _,
    (hE.and (top.eventually_ge_atTop 1)).mono fun j a => ⟨a.2, a.1.1, a.1.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [a.2]))⟩⟩
  have tg : ∀ (μ : ExponentialSizeIndexSets b) (s : ∀ j, μ.ι j → τ j → ℤ), Tight _ (ι := μ) fun j x => z j (s j x) := fun μ s ε e => ⟨(4 * ((n * c + 1) * E) / ε).toNNReal, by
    filter_upwards [hE, hs] with j ⟨t1, q7, l⟩ ⟨_, s₁, _, s₃, _, _, _, _, u⟩ x
    have Z := hZ.2 _ w _ (𝒮 _ q7).1 (a j) (T j)
    obtain ⟨z₁, -, -, z₂⟩ := Z.nrm_le (fun α : 𝓜 j => n - ∑ v, α.1 v) (fun α ω => tay (G j ω) (s j x) α) (by convert (Z.jet _ n (s j x) 0 s₃ u nw).1)
    rw [hz, zs, dif_pos q7]
    exact tail t1 (by positivity) e (z₁.trans ((mul_le_mul (show _ ≤ (n * c + 1 : ℝ) by
      exact_mod_cast ((cnt_le _ _).trans (Nat.mul_le_mul_left _ s₁)).trans (Nat.le_succ _)) l (Real.log_natCast_nonneg _) (by positivity)).trans_eq (by ring))) z₂⟩
  refine ⟨tg _ _, ?_⟩
  have Qt : IsQuasiIsomorphism₂ fun j => (θ j)ᵀ := Q.sim.symm.isNegligibleSize (ExponentialSizeIndexSets.Lil.congr Q fun j => by rw [rank_transpose, add_comm])
  have Qk := Q.kron Qt
  choose P B r using fun j => pad (Equiv.prodComm _ _) (θ j ⊗ₖ (θ j)ᵀ)
  have isNegligibleSize : (ι.mul κ).Lil fun j => (P j).rank := (IsQuasiIsomorphism₂.iff.1 Qk).2.of_le (.of_forall fun j => ⟨Nat.cast_nonneg _, le_sub_iff_add_le.2 (mod_cast r j)⟩)
  have N : IsNearMatrix (ι := ι.mul κ) (κ := κ.mul ι) (fun j => θ j ⊗ₖ (θ j)ᵀ) fun j => θ j ⊗ₖ (θ j)ᵀ + P j := IsNearMatrix.symm (isNegligibleSize.congr fun j => by rw [add_sub_cancel_left])
  refine (h.cp_iso (ν := ι) 1).1.injective ?_
  refine (h.copies_operator_compat 1 1 _ _ Q Qt (.of_forall fun _ _ _ _ => rfl) _).symm.trans ?_
  change L.op _ (L.cp _ (L.par _)) = L.cp _ (L.par _)
  rw [h.partition_copy _ _ (tg _ _), h.partition_copy _ _ (tg _ _), ← h.op_nr _ _ Qk N]
  simp only [Pi.one_apply, LeveledPartitionPartyModel.mv_one]
  refine op_par L (Qk.nr N) B (tg (ι.mul κ) fun j x => m.w j x.1) (tg (κ.mul ι) fun j x => m'.w j x.1) (Metric.tendsto_nhds.2 fun ε e => ?_)
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (C * c + 1) * E / ρ = ε / 4 := ⟨4 * (C * c + 1) * E / ε, by positivity, by field_simp⟩
  have η0 : 0 < (ε / 4 / ρ) ^ 2 / 3 := by positivity
  filter_upwards [hE, hs, tw _ η0, ExponentialSizeIndexSets.Lil.iff.1 isNegligibleSize _ η0, m.blk, m'.blk, top.eventually_ge_atTop (E ^ C), top.eventually_ge_atTop C,
    top.eventually_ge_atTop (4 / ε)] with j ⟨t1, q7, l⟩ ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, u⟩ tw isNegligibleSize b₁ b₂ t₂ t₃ t₄
  have tE : t j ≤ E * t j := le_mul_of_one_le_left (by linarith) E1
  have pw : (E * t j) ^ C ≤ t j ^ (C + 1) := by rw [mul_pow, pow_succ']; gcongr
  let M : PointNilpotentModule (k j) (τ j) (i j) := ⟨ι.ι j, m.w j, m.φ j, b₁.1, b₁.2⟩
  let M' : PointNilpotentModule (k j) (τ j) (i j) := ⟨κ.ι j, m'.w j, m'.φ j, b₂.1, b₂.2⟩
  have := hC _ _ (𝒮 _ q7).1 (E * t j) (a j) (T j) (𝒮 _ q7).2 (t₃.trans tE) l (pw.trans s₂) (τ j) (𝓜 j) (D j) n (ν j) (i j) (G j) (s₀.trans tE) s₃ s₄ nw
    (by rcases le_total 0 (D j * T j) with z | z
        exacts [(mul_le_mul_of_nonneg_left pw z).trans s₅, (mul_nonpos_of_nonpos_of_nonneg z (by positivity)).trans (Nat.cast_nonneg _)])
    s₆ ((mul_le_mul_of_nonneg_left pw (Nat.cast_nonneg _)).trans s₇) u (ρ / sc (t j)) (div_pos ρ0 (scS t1).1)
  simp only [hz, zs, dif_pos q7]
  rw [Real.dist_0_eq_abs, abs_dist]
  exact (this.use (rp j) (m := M) (m' := M') tw (B j) ((le_abs_self _).trans isNegligibleSize) _).trans_lt
    (nums t1 E1 e ρ0 (by exact_mod_cast (Nat.mul_le_mul_left _ s₁).trans (Nat.le_succ _)) hρ t₄)

end JetModuleSystems.U
