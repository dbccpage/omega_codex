import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.LevelBoundStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.FormsAtHigherLevel

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem exists_pow_small₂ (C d : ℝ) (hd : 0 < d) (i : ℕ) : ∃ k : ℕ, C * (p : ℝ) ^ (-((i + k : ℕ) : ℝ)) < d := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : Tendsto (fun n : ℕ => C * ((p : ℝ)⁻¹) ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hp)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hd))
  refine ⟨N, ?_⟩
  have := hN (i + N) (by omega)
  rwa [Real.rpow_neg (by linarith), Real.rpow_natCast, ← inv_pow]

theorem gaussField_frm_add {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (u v : Fin h → G.CC) :
    G.frm c (fun r => u r + v r) = G.frm c u + G.frm c v := by
  simp only [GaussField₂.frm, mul_add, Finset.sum_add_distrib]

theorem eventually_ancestorZero_ne_of_eta_ne₃ (hI : In p) (hqw : TowerStabiliserGroup p) (hb0 : AncestorLimitsBaseLevel p) (hlev : AncestorEtaLevelBound p) (hG : G0 X) (Φ : Fam A)
    (hB : Φ.Big (ppK p)) (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0)
    (q : (Φ.z 0).G.De → X.F) (hT : Φ.GeneratedWithMatrixAction T f) (hP : Φ.SendsGeneratorsToChain a T f τ) (hQ : Φ.IsLiftingSection T τ q)
    (i : ℕ) (j : Φ.J i) (b : Φ.J 0) (u : Φ.I 0)
    (hΔ : (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) +
      Φ.EtaCoordinatesAtLevelZero u a b * τ (f i j) ≠ 0) :
    ∃ M, ∀ m, M ≤ m → ∀ x : Φ.I m, Φ.PointTendsToClass m x (fun j => τ (f m j)) → Φ.ancestorZero m x ≠ u := by
  have hch := hP.2.2
  obtain ⟨hA, -, -, -⟩ := hb0 X A Φ
  obtain ⟨F, hF⟩ : ∃ F, F = (Φ.z 0).G.frm ((Φ.z i).c j)
      (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) := ⟨_, rfl⟩
  rw [← hF] at hΔ
  obtain ⟨C0, hC0d⟩ : ∃ C0 : ℝ, C0 = ∑ r', ‖(Φ.z i).c j r'‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C0 := hC0d ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨k, hk⟩ := exists_pow_small₂ (p := p) C0 _ (norm_pos_iff.2 hΔ) i
  obtain ⟨m1, hm1⟩ := hlev X A hG Φ hB a T f τ q hT hP hQ (i + k)
  refine ⟨max m1 (i + k), fun m hm x hx hu => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = i + k + n := ⟨m - (i + k), by omega⟩
  have hev := hm1 n (by omega) x hx
  have e1 : (fun j => τ (f (i + k + n) (ppι Φ (i + k) n j))) = fun j => τ (f (i + k) j) :=
    funext fun j => chain_apply_compositeStep_iota hch (i + k) n j
  have e2 : (fun j => τ (f (i + k) (ppι Φ i k j))) = fun j => τ (f i j) :=
    funext fun j => chain_apply_compositeStep_iota hch i k j
  have hatl0 : Φ.PointTendsToClass (i + k) (ppA Φ (i + k) n x) (fun j => τ (f (i + k + n) (ppι Φ (i + k) n j))) :=
    at_compositeAncestor_of_at hb0 (i + k) n x (fun j => τ (f (i + k + n) j)) hx
  rw [e1] at hatl0
  have hati0 : Φ.PointTendsToClass i (ppA Φ i k (ppA Φ (i + k) n x)) (fun j => τ (f (i + k) (ppι Φ i k j))) :=
    at_compositeAncestor_of_at hb0 i k (ppA Φ (i + k) n x) (fun j => τ (f (i + k) j)) hatl0
  rw [e2] at hati0
  have hu' : Φ.ancestorZero i (ppA Φ i k (ppA Φ (i + k) n x)) = u := by
    rw [← pp_ancestorZero_A, ← pp_ancestorZero_A]; exact hu
  have hli := ((hA i _).2.2.1 a _ hati0 (hch i).1.1).2.1 j b
  rw [hu'] at hli
  have hφ : Tendsto (fun t => ppφ Φ i k (Φ.Y i (ppA Φ i k (ppA Φ (i + k) n x)) t j b)) NonprincipalUltrafilter
      (𝓝 (ppφ Φ i k (Φ.φ0 i (Φ.EtaCoordinatesAtLevelZero u a b * τ (f i j))))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hli ⊢
    simpa only [← map_sub, norm_compositeStep_embedding] using hli
  have hll := (tendsto_Y_sub_compositeAncestor_zero hb0 i k (ppA Φ (i + k) n x) j b).add hφ
  rw [zero_add, compositeStep_embedding_phi0] at hll
  have hll' : Tendsto (fun t => Φ.Y (i + k) (ppA Φ (i + k) n x) t (ppι Φ i k j) b + Φ.φ0 (i + k) F) NonprincipalUltrafilter
      (𝓝 (Φ.φ0 (i + k) (Φ.EtaCoordinatesAtLevelZero u a b * τ (f i j)) + Φ.φ0 (i + k) F)) :=
    (hll.congr fun t => sub_add_cancel _ _).add tendsto_const_nhds
  have hbd : ∀ᶠ t in NonprincipalUltrafilter, ‖Φ.Y (i + k) (ppA Φ (i + k) n x) t (ppι Φ i k j) b + Φ.φ0 (i + k) F‖ ≤
      C0 * (p : ℝ) ^ (-((i + k : ℕ) : ℝ)) := by
    filter_upwards [hev] with t ht
    rw [hF, ← frm_hy_higherLevel_eq_phi0 hI hqw hG a T f τ q hT hP hQ i k j b]
    unfold Fam.Y
    rw [← gaussField_frm_add]
    exact norm_frm_le_mul _ _ _ _ _ hC0 (by positivity) (hC0d ▸ norm_coeff_compositeStep_iota_le i k j) fun r => ht r b
  have hle := le_of_tendsto hll'.norm hbd
  rw [← map_add, norm_phi0_apply, add_comm (Φ.EtaCoordinatesAtLevelZero u a b * τ (f i j)) F] at hle
  exact absurd hk (not_lt.2 hle)

end
end AbsoluteGrothendieck.LevelTower.Pp
