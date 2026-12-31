import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.Matrices

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {m k r : ℕ}

omit [IsUltrametricDist CC] in
theorem matrix_map_smul_fractionField (a : PS m CC) (M : Matrix (Fin k) (Fin k) (PS m CC)) :
    (a • M).map (ik : PS m CC →+* LeafSeriesFractionField m CC) = (ik a : LeafSeriesFractionField m CC) • M.map ik := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

section K
variable (S : Con p CC μ0 m k r)

theorem fractionMatrix_idempotent_mul_self : S.mK 0 S.e * S.mK 0 S.e = S.mK 0 S.e := by
  rw [fractionMatrix_zero_eq_inv_pow_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, S.e_idem, matrix_map_smul_fractionField, map_pow,
    inv_smul_smul₀ (pow_ne_zero _ (connection_denom_ne_zero S))]

theorem trace_fractionMatrix_idempotent : (S.mK 0 S.e).trace = (r : LeafSeriesFractionField m CC) := by
  have h : (S.e.map (ik : PS m CC →+* LeafSeriesFractionField m CC)).trace = ik S.e.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  rw [fractionMatrix_zero_eq_inv_pow_smul, Matrix.trace_smul, h, S.e_tr, map_mul, map_pow, map_natCast, smul_eq_mul, mul_comm,
    mul_inv_cancel_right₀ (pow_ne_zero _ (connection_denom_ne_zero S))]

theorem fractionMatrix_idempotent_col_mem (j : Fin k) : S.In 0 fun l => S.mK 0 S.e l j := by
  funext i
  exact congrFun (congrFun (fractionMatrix_idempotent_mul_self S) i) j

theorem fractionMatrix_idempotent_mul_connection (hC : S.Conn) : S.mK 0 S.e * ((S.mK 0 S.e).map S.D + S.mK 0 S.A * S.mK 0 S.e) =
    (S.mK 0 S.e).map S.D + S.mK 0 S.A * S.mK 0 S.e := by
  ext i j
  exact congrFun (hC.1 _ (fractionMatrix_idempotent_col_mem S j)) i

theorem fractionMatrix_symmetry_connection_comm (hC : S.Conn) (σ : S.G) :
    S.mK 0 (S.J σ) * ((S.mK 0 S.e).map S.D + S.mK 0 S.A * S.mK 0 S.e).map (S.τK σ) =
      (ik (MvPowerSeries.C (S.v σ)) : LeafSeriesFractionField m CC) • ((S.mK 0 (S.J σ) * (S.mK 0 S.e).map (S.τK σ)).map S.D +
        S.mK 0 S.A * (S.mK 0 (S.J σ) * (S.mK 0 S.e).map (S.τK σ))) := by
  ext i j
  exact congrFun (hC.2 σ _ (fractionMatrix_idempotent_col_mem S j)) i

theorem map_tauK_mK_zero_e (σ : S.G) : (S.mK 0 S.e).map (S.τK σ) =
    (S.τK σ (ik S.q ^ S.N))⁻¹ • (S.e.map (S.τ σ)).map (ik : PS m CC →+* LeafSeriesFractionField m CC) := by
  rw [fractionMatrix_zero_eq_inv_pow_smul]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, S.fieldAction_embedding]

theorem fractionMatrix_idempotent_mul_symmetry (σ : S.G) : S.mK 0 S.e * S.mK 0 (S.J σ) * (S.mK 0 S.e).map (S.τK σ) =
    S.mK 0 (S.J σ) * (S.mK 0 S.e).map (S.τK σ) := by
  rw [map_tauK_mK_zero_e, fractionMatrix_zero_eq_inv_pow_smul, fractionMatrix_zero_eq_inv_pow_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul]
  rw [S.J_e, matrix_map_smul_fractionField, map_pow (ik : PS m CC →+* LeafSeriesFractionField m CC), inv_smul_smul₀ (pow_ne_zero _ (connection_denom_ne_zero S))]

theorem fractionMatrix_inverse_mul_symmetry (σ : S.G) : ∃ M : ℕ, ((ik S.q : LeafSeriesFractionField m CC) ^ S.N * ik S.q ^ S.N) •
    (S.mK 0 (S.J' σ) * S.mK 0 (S.J σ) * (S.mK 0 S.e).map (S.τK σ)) =
    ((ik S.q * S.τK σ (ik S.q)) ^ M : LeafSeriesFractionField m CC) • (S.mK 0 S.e).map (S.τK σ) := by
  obtain ⟨M, hM⟩ := S.J_inv σ
  refine ⟨M, ?_⟩
  have hq := connection_denom_ne_zero S
  rw [map_tauK_mK_zero_e, fractionMatrix_zero_eq_inv_pow_smul, fractionMatrix_zero_eq_inv_pow_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul]
  rw [hM, matrix_map_smul_fractionField, map_pow (ik : PS m CC →+* LeafSeriesFractionField m CC), map_mul, S.fieldAction_embedding]
  simp only [smul_smul]
  congr 1
  field_simp
end K

variable [CompleteSpace CC] {S : Con p CC μ0 m k r} (W : Tw0 S) (z : Ix m)

theorem pointMatrix_idempotent_mul_self : W.mat z S.e * W.mat z S.e = W.mat z S.e := by
  have hE := entriesMemLocalRing_fractionMatrix_zero W z S.e_mem
  unfold Tw0.mat
  rw [← matrix_map_ev_mul _ hE hE, fractionMatrix_idempotent_mul_self]

theorem trace_pointMatrix_idempotent : (W.mat z S.e).trace = (r : (W.fd z).Ψ) := by
  have hE := entriesMemLocalRing_fractionMatrix_zero W z S.e_mem
  have h := (W.pl z).ev_C (r : CC)
  rw [map_natCast, map_natCast, map_natCast, ← trace_fractionMatrix_idempotent S] at h
  rw [← h]
  exact ((W.pl z).gaussPoint_ev_sum _ _ fun i _ => hE i i).symm

theorem pointMatrix_idempotent_mul_connection (hC : S.Conn) : W.mat z S.e * ((W.mat z S.e).map (W.fd z).D + W.mat z S.A * W.mat z S.e) =
    (W.mat z S.e).map (W.fd z).D + W.mat z S.A * W.mat z S.e := by
  have hE := entriesMemLocalRing_fractionMatrix_zero W z S.e_mem
  have hA := entriesMemLocalRing_fractionMatrix_zero W z S.A_mem
  have h1 := In_D W z hE
  have h2 := entriesMemLocalRing_mul _ hA hE
  unfold Tw0.mat
  rw [← matrix_map_derivation_map_ev W z hE, ← matrix_map_ev_mul _ hA hE, ← matrix_map_ev_add _ h1 h2, ← matrix_map_ev_mul _ hE (entriesMemLocalRing_add _ h1 h2),
    fractionMatrix_idempotent_mul_connection S hC]

theorem Js_mat_of_conn (hC : S.Conn) (σ : S.G) : isSemilinearSymmetryMatrix (W.fd z).D (W.τ z σ) (algebraMap CC _ (S.v σ))
    (W.mat z S.e) (W.mat z S.A) (W.mat z (S.J σ)) := by
  have hE := entriesMemLocalRing_fractionMatrix_zero W z S.e_mem
  have hA := entriesMemLocalRing_fractionMatrix_zero W z S.A_mem
  have hJ := entriesMemLocalRing_fractionMatrix_zero W z fun i j => (S.J_mem σ i j).1
  have hJ' := entriesMemLocalRing_fractionMatrix_zero W z fun i j => (S.J_mem σ i j).2
  have h1 := In_D W z hE
  have h2 := entriesMemLocalRing_mul _ hA hE
  have ht := entriesMemLocalRing_map_action W z σ hE
  have h3 := entriesMemLocalRing_mul _ hJ ht
  refine ⟨fun y => by rw [W.τ_D, Algebra.smul_def], ?_, ?_, ?_⟩
  · unfold Tw0.mat
    rw [← matrix_map_action_map_ev W z σ hE, ← matrix_map_ev_mul _ hE hJ, ← matrix_map_ev_mul _ (entriesMemLocalRing_mul _ hE hJ) ht, ← matrix_map_ev_mul _ hJ ht, fractionMatrix_idempotent_mul_symmetry]
  · obtain ⟨M, hM⟩ := fractionMatrix_inverse_mul_symmetry S σ
    have mq := (W.pl z).ik_mem_L_of_Cv (Cv_dead_of_mem_Dg S z S.q_mem)
    have mQ := (W.pl z).L.pow_mem mq S.N
    have mt := W.τ_ev z σ _ mq
    have m2 := (W.pl z).L.mul_mem mq mt.1
    have h := congrArg (fun X => X.map (W.pl z).ev) hM
    simp only
      [matrix_map_ev_smul _ ((W.pl z).L.mul_mem mQ mQ) (entriesMemLocalRing_mul _ (entriesMemLocalRing_mul _ hJ' hJ) ht),
      matrix_map_ev_smul _ ((W.pl z).L.pow_mem m2 M) ht, matrix_map_ev_mul _ (entriesMemLocalRing_mul _ hJ' hJ) ht, matrix_map_ev_mul _ hJ' hJ,
      matrix_map_action_map_ev W z σ hE] at h
    have hn : (W.pl z).ev ((ik S.q * S.τK σ (ik S.q)) ^ M) ≠ 0 := by
      rw [(W.pl z).gaussPoint_ev_pow m2, (W.pl z).ev_mul _ mq _ mt.1, ← mt.2]
      exact pow_ne_zero _ (mul_ne_zero (ev_denom_ne_zero W z) ((map_ne_zero _).2 (ev_denom_ne_zero W z)))
    refine ⟨((W.pl z).ev ((ik S.q * S.τK σ (ik S.q)) ^ M))⁻¹ •
      (W.pl z).ev (ik S.q ^ S.N * ik S.q ^ S.N) • W.mat z (S.J' σ), ?_⟩
    unfold Tw0.mat
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, h, inv_smul_smul₀ hn]
  · have h := congrArg (fun X => X.map (W.pl z).ev) (fractionMatrix_symmetry_connection_comm S hC σ)
    have mv := (W.pl z).ik_mem_L_of_Cv (Cv_C₂ (dead z.a) (S.rad z.n z.a) (S.v σ))
    simp only [matrix_map_ev_mul _ hJ (entriesMemLocalRing_map_action W z σ (entriesMemLocalRing_add _ h1 h2)), matrix_map_action_map_ev W z σ (entriesMemLocalRing_add _ h1 h2),
      matrix_map_ev_add _ h1 h2, matrix_map_derivation_map_ev W z hE, matrix_map_ev_mul _ hA hE,
      matrix_map_ev_smul _ mv (entriesMemLocalRing_add _ (In_D W z h3) (entriesMemLocalRing_mul _ hA h3)),
      matrix_map_ev_add _ (In_D W z h3) (entriesMemLocalRing_mul _ hA h3), matrix_map_derivation_map_ev W z h3, matrix_map_ev_mul _ hA h3, matrix_map_ev_mul _ hJ ht,
      matrix_map_action_map_ev W z σ hE, (W.pl z).ev_C] at h
    exact h

end
end AbsoluteGrothendieck.DifferentialModuleFamily
