import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebrasOverFamily.EdgeMaps

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem over_zero_of_eq_top_of_le (S : Con p CC μ0 m k r) (z z' : Ix m) (hz' : z'.a = ⊤) (hn : z'.n ≤ z.n) :
    Over 0 ‖elementOfNormRadius S z 0‖ (fun _ => True) (fun _ => (1 : ℝ)) (dead z'.a) (S.rad z'.n z'.a) := by
  refine ⟨trivial, fun j => ?_, fun j hj => absurd trivial hj, fun _ => ?_⟩
  · refine Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) j
    rw [dead_succ_iff, hz']
    exact iff_of_true rfl trivial
  · rw [norm_elementOfNormRadius, connection_radius_zero, connection_radius_zero]
    exact S.ρ_mono _ hn

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem kill_true_eq_C_constantCoeff₂ (f : PS m CC) :
    kill (fun _ => True) f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  classical
  ext I
  rw [kill_coeff, MvPowerSeries.coeff_C]
  by_cases h : I = 0
  · subst h; simp
  · rw [if_neg h, if_neg fun h1 => h (Finsupp.ext fun i => h1 i trivial)]

omit [CompleteSpace CC] in
theorem tateFamily_p0_ev (p0 : FaceGaussPointField (CC := CC) (m := m) CC (fun _ => True) fun _ => 1) (f : PS m CC) :
    p0.ev (ik f) = MvPowerSeries.constantCoeff f := by
  have hf : Cv (fun _ => True) (fun _ => (1 : ℝ)) f := by
    unfold Cv
    rw [kill_true_eq_C_constantCoeff₂]
    exact MvPowerSeries.isRestricted_C _ _
  rw [← p0.gaussPoint_ev_ik_kill hf, kill_true_eq_C_constantCoeff₂, p0.ev_C]
  rfl

variable {S : Con p CC μ0 m k r} (W : Tw0 S) (hP : TateAlgebraMapsExist CC m)
  (p0 : FaceGaussPointField (CC := CC) (m := m) CC (fun _ => True) fun _ => 1)

def tateDiscMap (z z' : Ix m) (hz' : z'.a = ⊤) (hn : z'.n ≤ z.n) : T1 CC →+* (W.fd z').Ψ :=
  ((hP CC _ _ p0 0 _ (ϱ_ne S z 0)).1 (W.fd z').Ψ _ _ (W.pl z') (over_zero_of_eq_top_of_le S z z' hz' hn)).1.choose

theorem isPhi_tateDiscMap (z z' : Ix m) (hz' : z'.a = ⊤) (hn : z'.n ≤ z.n) :
    IsPhi p0 (W.pl z') 0 (elementOfNormRadius S z 0) (tateDiscMap W hP p0 z z' hz' hn) :=
  ((hP CC _ _ p0 0 _ (ϱ_ne S z 0)).1 (W.fd z').Ψ _ _ (W.pl z') (over_zero_of_eq_top_of_le S z z' hz' hn)).1.choose_spec

theorem ψ_iso (z : Ix m) (hz : z.a = ⊤) : (∀ t, ‖tateDiscMap W hP p0 z z hz le_rfl t‖ = nT t) ∧
    ∀ (y : (W.fd z).Ψ) (ε : ℝ), 0 < ε → ∃ a b : T1 CC,
    (∃ pa : MvPolynomial (Fin 1) CC, (a : MvPowerSeries (Fin 1) CC) = pa) ∧
    (∃ pb : MvPolynomial (Fin 1) CC, (b : MvPowerSeries (Fin 1) CC) = pb) ∧ b ≠ 0 ∧
    ‖y - tateDiscMap W hP p0 z z hz le_rfl a / tateDiscMap W hP p0 z z hz le_rfl b‖ < ε :=
  ((hP CC _ _ p0 0 _ (ϱ_ne S z 0)).1 (W.fd z).Ψ _ _ (W.pl z) (over_zero_of_eq_top_of_le S z z hz le_rfl)).2.2 _
    (isPhi_tateDiscMap W hP p0 z z hz le_rfl) (not_dead_index_zero _) (norm_elementOfNormRadius S z 0).symm

theorem discMap_cT (z z' : Ix m) (hz' : z'.a = ⊤) (hn : z'.n ≤ z.n) (c : CC) :
    tateDiscMap W hP p0 z z' hz' hn (cT CC c) = algebraMap CC _ c := by
  have h1 := (isPhi_tateDiscMap W hP p0 z z' hz' hn).2.1 _ (Cv_C₂ _ _ c)
  rw [kill_C₂, FaceGaussPointField.ev_C, FaceGaussPointField.ev_C] at h1
  exact h1

theorem ψ_Y (z z' : Ix m) (hz' : z'.a = ⊤) (hn : z'.n ≤ z.n) :
    tateDiscMap W hP p0 z z' hz' hn (tateAlgebraVariable CC) = (elementOfNormRadius S z 0)⁻¹ • (W.pl z').ev (ik (MvPowerSeries.X 0)) :=
  (isPhi_tateDiscMap W hP p0 z z' hz' hn).2.2 _ Y_coe

theorem exists_tateDiscMap_eq_ev (z : Ix m) (hz : z.a = ⊤) (f : PS m CC) (hf : Cv (dead z.a) (S.rad z.n z.a) f) :
    ∃ t, z0 CC t = MvPowerSeries.constantCoeff f ∧
      ∀ z' hz' hn, tateDiscMap W hP p0 z z' hz' hn t = (W.pl z').ev (ik f) := by
  have ho := over_zero_of_eq_top_of_le S z z hz le_rfl
  have h1 : ∀ j : Fin (m + 1), (True ∧ j ≠ 0) ↔ dead z.a j := fun j =>
    ⟨fun hj => (ho.2.1 j hj.2).2 trivial, fun hj => ⟨trivial, fun e => not_dead_index_zero z.a (e ▸ hj)⟩⟩
  have h2 : Cv (fun j : Fin (m + 1) => True ∧ j ≠ 0) (Function.update (fun _ => (1 : ℝ)) 0 ‖elementOfNormRadius S z 0‖) f := by
    rw [Cv_congr_pred h1]
    refine (Cv_congr_radius _ (fun j hj => ?_) f).1 hf
    have e : j = 0 := by
      by_contra e
      exact hj ((h1 j).1 ⟨trivial, e⟩)
    subst e
    rw [Function.update_self, norm_elementOfNormRadius]
  obtain ⟨t, ht⟩ := (hP CC _ _ p0 0 _ (ϱ_ne S z 0)).2.2.1 f trivial h2
  refine ⟨t, ?_, fun z' hz' hn =>
    (ht (W.fd z').Ψ _ _ (W.pl z') _ (over_zero_of_eq_top_of_le S z z' hz' hn) (isPhi_tateDiscMap W hP p0 z z' hz' hn)).2⟩
  rw [← tateFamily_p0_ev p0 f]
  exact (ht CC _ _ p0 _ ⟨trivial, fun _ _ => Iff.rfl, fun _ _ => rfl, fun h => absurd trivial h⟩
    ((hP CC _ _ p0 0 _ (ϱ_ne S z 0)).2.1 trivial)).2

theorem exists_tateDiscMap_eq_derivation (hIn : OneVariableSeriesInclusion CC m) (z : Ix m) (hz : z.a = ⊤) (t : T1 CC) :
    ∃ s, ∀ z' hz' hn, tateDiscMap W hP p0 z z' hz' hn s = (W.fd z').D (tateDiscMap W hP p0 z z' hz' hn t) := by
  obtain ⟨s, hs⟩ := exists_lift_D_of_generators (ι := {z' : Ix m // z'.a = ⊤ ∧ z'.n ≤ z.n}) (fun α => W.fd α.1)
    (fun α => tateDiscMap W hP p0 z α.1 α.2.1 α.2.2) (fun α => (isPhi_tateDiscMap W hP p0 z α.1 α.2.1 α.2.2).1) ⟨z, hz, le_rfl⟩
    (ψ_iso W hP p0 z hz).1
    (fun a => ⟨0, fun α => by rw [map_zero, discMap_cT, Derivation.map_algebraMap]⟩) (by
      obtain ⟨H, -, hH⟩ := exists_tateDiscMap_eq_ev W hP p0 z hz (inV 0 S.h0)
        (Cv_of_isRestricted _ (res_inV hIn _ _ (fun j => (connection_radius_pos_and_lt_one S _ _ j).1)
          (S.h0_conv _ (connection_radius_pos_and_lt_one S _ _ 0).1 (connection_radius_pos_and_lt_one S _ _ 0).2)))
      refine ⟨cT _ (elementOfNormRadius S z 0)⁻¹ * H, fun α => ?_⟩
      rw [map_mul, discMap_cT, hH, ψ_Y, Derivation.map_smul, ev_D_X0 W hIn, Algebra.smul_def]) t
  exact ⟨s, fun z' hz' hn => hs ⟨z', hz', hn⟩⟩

omit [CompleteSpace CC] in
theorem norm_ringHom_prod_le_tateGaussNorm {R : Type} [NormedRing R] (A : T1 CC →+* R) (e : T1 CC →+* CC) (hA : ∀ t, ‖A t‖ ≤ nT t)
    (he : ∀ t, ‖e t‖ ≤ nT t) (t : T1 CC) : ‖A.prod e t‖ ≤ nT t := by
  rw [RingHom.prod_apply, Prod.norm_def]
  exact max_le (hA t) (he t)

theorem exists_tateDiscMap_eq_tateDiscMap_self (z z' : Ix m) (hz' : z'.a = ⊤) (hn : z'.n ≤ z.n) (t : T1 CC) :
    ∃ t', tateDiscMap W hP p0 z z' hz' hn t = tateDiscMap W hP p0 z' z' hz' le_rfl t' ∧ z0 CC t' = z0 CC t := by
  obtain ⟨s, hs⟩ := exists_preimage_of_const_of_variable ((tateDiscMap W hP p0 z' z' hz' le_rfl).prod (z0 CC)) ((tateDiscMap W hP p0 z z' hz' hn).prod (z0 CC))
    (norm_ringHom_prod_le_tateGaussNorm _ _ (isPhi_tateDiscMap W hP p0 z' z' hz' le_rfl).1 norm_evalZero_le_tateGaussNorm)
    (norm_ringHom_prod_le_tateGaussNorm _ _ (isPhi_tateDiscMap W hP p0 z z' hz' hn).1 norm_evalZero_le_tateGaussNorm)
    (fun t => ((ψ_iso W hP p0 z' hz').1 t).ge.trans (norm_fst_le ((tateDiscMap W hP p0 z' z' hz' le_rfl).prod (z0 CC) t)))
    (fun a => ⟨cT CC a, by rw [RingHom.prod_apply, RingHom.prod_apply, discMap_cT, discMap_cT]⟩)
    ⟨cT CC (elementOfNormRadius S z' 0 * (elementOfNormRadius S z 0)⁻¹) * tateAlgebraVariable CC, by
      rw [RingHom.prod_apply, RingHom.prod_apply, map_mul (tateDiscMap W hP p0 z' z' hz' le_rfl), map_mul (z0 CC),
        discMap_cT, ψ_Y, ψ_Y, z0_Y, mul_zero, ← Algebra.smul_def, smul_smul, mul_right_comm,
        mul_inv_cancel₀ (ϱ_ne S z' 0), one_mul]⟩ t
  exact ⟨s, (congrArg Prod.fst hs).symm, congrArg Prod.snd hs⟩

theorem exists_action_tateDiscMap_eq (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) (z : Ix m) (hz : z.a = ⊤) (σ : S.G) (t : T1 CC) :
    ∃ t', W.τ z σ (tateDiscMap W hP p0 z z hz le_rfl t) = tateDiscMap W hP p0 z z hz le_rfl t' ∧
      z0 CC t' = S.ac σ (z0 CC t) := by
  have hr := connection_radius_pos_and_lt_one S z.n z.a 0
  have hu := (S.u_int σ 0).1
  have hle : BoundedOnClosedDisc (S.rad z.n z.a 0) (S.u σ 0) 1 := by
    have hb : ∀ n, ‖PowerSeries.coeff n (S.u σ 0)‖ * S.rad z.n z.a 0 ^ n ≤ S.rad z.n z.a 0 ^ n := fun n =>
      mul_le_of_le_one_left (pow_pos hr.1 n).le (hu.2 n)
    exact ⟨squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_pos hr.1 n).le) hb
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2), fun n => (hb n).trans (pow_le_one₀ hr.1.le hr.2.le)⟩
  obtain ⟨U, hU0, hU⟩ := exists_tateDiscMap_eq_ev W hP p0 z hz (inV 0 (S.u σ 0))
    (Cv_of_isRestricted _ (res_inV hIn _ _ (fun j => (connection_radius_pos_and_lt_one S _ _ j).1) ⟨1, hle⟩))
  have hc : MvPowerSeries.constantCoeff (inV 0 (S.u σ 0) : PS m CC) = 0 := by
    have h1 := ((hIn 0 (S.u σ 0)).2.1 fun _ => True).2 trivial
    rw [kill_true_eq_C_constantCoeff₂, hu.1] at h1
    exact MvPowerSeries.C_injective h1
  have hX : W.τ z σ ((W.pl z).ev (ik (MvPowerSeries.X 0))) = (W.pl z).ev (ik (inV 0 (S.u σ 0))) := by
    obtain ⟨h, h1, -, h2, -⟩ := (hSb (S.u σ) fun i => (S.u_int σ i).1.1).1
    rw [(W.τ_ev z σ _ ((W.pl z).ik_mem_L_of_Cv (Cv_of_isRestricted _ (isRestricted_mvPowerSeries_X _ _)))).2, S.fieldAction_embedding, S.τ_eq,
      MvPowerSeries.map_X, ← h1, h2]
  obtain ⟨s, hs⟩ := exists_preimage_of_const_of_variable ((tateDiscMap W hP p0 z z hz le_rfl).prod (z0 CC))
    (((W.τ z σ).comp (tateDiscMap W hP p0 z z hz le_rfl)).prod ((S.ac σ : CC →+* CC).comp (z0 CC)))
    (norm_ringHom_prod_le_tateGaussNorm _ _ (isPhi_tateDiscMap W hP p0 z z hz le_rfl).1 norm_evalZero_le_tateGaussNorm)
    (norm_ringHom_prod_le_tateGaussNorm _ _ (fun t => (W.τ_norm z σ _).le.trans ((isPhi_tateDiscMap W hP p0 z z hz le_rfl).1 t))
      fun t => (S.ac_norm σ _).le.trans (norm_evalZero_le_tateGaussNorm t))
    (fun t => ((ψ_iso W hP p0 z hz).1 t).ge.trans (norm_fst_le ((tateDiscMap W hP p0 z z hz le_rfl).prod (z0 CC) t)))
    (fun a => ⟨cT CC (S.ac σ a), by
      rw [RingHom.prod_apply, RingHom.prod_apply, RingHom.comp_apply, RingHom.comp_apply, discMap_cT, discMap_cT,
        W.tau_algebraMap, z0_cT, z0_cT]
      rfl⟩)
    ⟨cT CC (S.ac σ (elementOfNormRadius S z 0)⁻¹) * U, by
      rw [RingHom.prod_apply, RingHom.prod_apply, RingHom.comp_apply, RingHom.comp_apply,
        map_mul (tateDiscMap W hP p0 z z hz le_rfl), map_mul (z0 CC), discMap_cT, hU, hU0, hc, mul_zero, z0_Y, map_zero,
        ψ_Y, Algebra.smul_def, map_mul, W.tau_algebraMap, hX]⟩ t
  exact ⟨s, (congrArg Prod.fst hs).symm, congrArg Prod.snd hs⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
