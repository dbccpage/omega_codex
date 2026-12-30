import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CorrectedOperator.EigenspaceLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CorrectedOperator.KoszulRelations

namespace AbsoluteGrothendieck.UniformWeights.CorrectedOperator
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries Finsupp
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

theorem lb_unit (hC : IsLeafEigenComplex L) (hZ : IsSemisimpleOnCycleJets L) {r : Fin R} (hr : IsUnit (L.d r)) :
    ∃ u : Fin R → PS m CC, ∑ r : Fin R, u r * L.d r = 0 ∧ IsSemisimpleOnAllJets (md L u) := by
  obtain ⟨a, ha⟩ := hr.exists_left_inv
  have hx : lb_D L (Pi.single r a) = 1 := by
    rw [lb_D_apply, Finset.sum_eq_single r] <;> simp +contextual [ha]
  refine ⟨k1_A L (Pi.single r a), ?_, lb_fin L hC hZ _ (fun _ : Unit => Pi.single r a) (fun _ => 0)
    (fun _ j => ?_) (fun v => ⟨fun _ => lb_D L v, ?_⟩)⟩
  · rw [← lb_D_apply, lb_D_A L hC, hx, seriesEuler_one]
  · rw [operator_corrected_eq_sub_boundary_smul, hx, one_smul, sub_self, Int.cast_zero, zero_smul, sub_zero]
    exact zero_mem _
  · rw [Fintype.sum_unique, map_sub, map_smul, hx, smul_eq_mul, mul_one, sub_self]

theorem exists_correction_isSemisimpleOnAllJets [CharZero CC] (hC : IsLeafEigenComplex L) (hZ : IsSemisimpleOnCycleJets L) (hm : 2 ≤ m) (h0 : ∀ r, constantCoeff (L.d r) = 0)
    (he : ∀ i : Fin (m + 1), ∃ e : Fin R → PS m CC, ∑ r : Fin R, e r * L.d r = X i) :
    ∃ u : Fin R → PS m CC, ∑ r : Fin R, u r * L.d r = 0 ∧ IsSemisimpleOnAllJets (md L u) := by
  have hρ := lb_St L hC
  have hd : ∃ r, L.d r ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨e, he⟩ := he 0
    simp only [hc, mul_zero, Finset.sum_const_zero] at he
    exact lb_X_ne _ he.symm
  choose e hD hB using fun i => (he i).elim fun y hy => lb_lift L hC hZ (euler_X_eq_weight_smul L i) (y := y) hy
  obtain ⟨n, hn⟩ : ∃ n : Fin (m + 1) → Fin R → PS m CC, ∀ i, n i = lb_B (k1_A L) (L.w i) (e i) :=
    ⟨_, fun _ => rfl⟩
  have hy : ∀ i j, ∃ c : Fin f → PS m CC,
      (X j : PS m CC) • n i - (X i : PS m CC) • n j = ∑ k, c k • L.ρ k := by
    intro i j
    refine k1_S_closed L hd hC.2.2.2 fun J => ?_
    obtain ⟨s, hs⟩ := exists_aeval_mem_of_isSemisimpleOnCycleJets L hZ J
    have hk : (X j : PS m CC) • e i - (X i : PS m CC) • e j ∈ lb_Z L := by
      rw [lb_Z_mem, map_sub, map_smul, map_smul, hD, hD, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have hb : ∀ x y : Fin R → PS m CC, lb_B (k1_A L) (L.w i + L.w j) ((X j : PS m CC) • x - (X i : PS m CC) • y) =
        (X j : PS m CC) • lb_B (k1_A L) (L.w i) x - (X i : PS m CC) • lb_B (k1_A L) (L.w j) y := fun x y => by
      rw [map_sub, lb_B_X, add_comm (L.w i), lb_B_X]
    have := lb_sq (k1_A L) (k1_S L J) (k1_A_S L hρ J) s (L.w i + L.w j) (by
      rw [hb, hb]
      exact sub_mem (k1_S_smul L _ (hB i J)) (k1_S_smul L _ (hB j J))) (hs _ hk)
    rwa [hb, ← hn, ← hn] at this
  choose c hc using hy
  obtain ⟨r0, hr0⟩ := hd
  have hcoc : ∀ k i j l, X l * c i j k - X j * c i l k + X i * c j l k = 0 := by
    intro k i j l
    refine lb_indep L hC hr0 (q := fun k => X l * c i j k - X j * c i l k + X i * c j l k) ?_ k
    simp only [add_smul, sub_smul, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.smul_sum, ← hc]
    funext r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have h01 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by simp
  have h02 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ⟨2, by omega⟩ := by simp
  choose b hb using fun k => koszul_exact_degree_two₂ h01 h02 h12 (fun i j => c i j k) (hcoc k)
  have hn' : ∀ i j, (X j : PS m CC) • (n i - ∑ k, b k i • L.ρ k) = (X i : PS m CC) • (n j - ∑ k, b k j • L.ρ k) := by
    intro i j
    have := hc i j
    simp only [hb, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum] at this
    rw [smul_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, this]
  choose u hu using fun r => koszul_exact_degree_one₂ h01 (fun i => (n i - ∑ k, b k i • L.ρ k) r)
    (fun i j => congrFun (hn' i j) r)
  have hu' : ∀ i, n i - ∑ k, b k i • L.ρ k = (X i : PS m CC) • u := fun i => funext fun r => hu r i
  refine ⟨u, ?_, lb_fin L hC hZ u e L.w (fun i j => ?_) (fun v => ?_)⟩
  · have h1 := congrArg (lb_D L) (hu' 0)
    rw [map_sub, lb_D_ρ L hC, hn, (lb_Z_mem L).mp (lb_B_cyc L hC (euler_X_eq_weight_smul L 0) (hD 0)), map_smul, sub_self,
      smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (lb_X_ne _)
  · rw [operator_corrected_eq_sub_boundary_smul, hD, ← hu', hn, lb_B_apply]
    have : k1_A L (e i) - (k1_A L (e i) - ((L.w i : ℤ) : CC) • e i - ∑ k, b k i • L.ρ k) -
      ((L.w i : ℤ) : CC) • e i = ∑ k, b k i • L.ρ k := by abel
    rw [this]
    exact k1_S_ρ (md L u) j _
  · obtain ⟨g, hg⟩ := lb_max (g := lb_D L v) (by simp [lb_D_apply, map_sum, h0])
    refine ⟨g, ?_⟩
    rw [map_sub, map_sum]
    simp only [map_smul, hD, smul_eq_mul]
    rw [← hg, sub_self]

variable (p) in
theorem lb_main : ExistsSemisimpleCorrection p := by
  intro m h R f L hC hZ hd
  rcases hd with ⟨r, hr⟩ | ⟨hm, h0, he⟩
  · exact lb_unit L hC hZ hr
  · exact exists_correction_isSemisimpleOnAllJets L hC hZ hm h0 he

end
end AbsoluteGrothendieck.UniformWeights.CorrectedOperator
