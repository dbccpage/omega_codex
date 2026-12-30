import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.TranslationInvariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def IdentityEntrywiseBall {K : Type} [NormedField K] (r : ℕ) (ε : ℝ) : Set (Matrix (Fin r) (Fin r) K) :=
  {p | ∀ i j, ‖p i j - (1 : Matrix (Fin r) (Fin r) K) i j‖ ≤ ε}

section V
variable {K : Type} [NormedField K] [IsUltrametricDist K] (r : ℕ)

theorem norm_entry_le_one_of_mem_identityEntrywiseBall (ε : ℝ) (hε1 : ε ≤ 1) (p : Matrix (Fin r) (Fin r) K) (hp : p ∈ IdentityEntrywiseBall r ε) (i j : Fin r) : ‖p i j‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin r) (Fin r) K) i j‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have : p i j = (p i j - (1 : Matrix (Fin r) (Fin r) K) i j) + (1 : Matrix (Fin r) (Fin r) K) i j := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hp i j).trans hε1) h1)

theorem mul_mem_identityEntrywiseBall (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (p q : Matrix (Fin r) (Fin r) K) (hp : p ∈ IdentityEntrywiseBall r ε)
    (hq : q ∈ IdentityEntrywiseBall r ε) : p * q ∈ IdentityEntrywiseBall r ε := by
  intro i j
  have e : (p * q) i j - (1 : Matrix (Fin r) (Fin r) K) i j =
      ((p i j - (1 : Matrix (Fin r) (Fin r) K) i j) + (q i j - (1 : Matrix (Fin r) (Fin r) K) i j)) +
        ((p - 1) * (q - 1)) i j := by
    have : p * q - 1 = (p - 1) + (q - 1) + (p - 1) * (q - 1) := by noncomm_ring
    have h2 := congrFun (congrFun this i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at h2
    exact h2
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hp i j) (hq i j))) ?_)
  rw [Matrix.mul_apply]
  refine ultrametric_norm_sum_le₅ _ _ ε hε fun c _ => ?_
  rw [norm_mul, Matrix.sub_apply, Matrix.sub_apply]
  calc ‖p i c - (1 : Matrix (Fin r) (Fin r) K) i c‖ * ‖q c j - (1 : Matrix (Fin r) (Fin r) K) c j‖ ≤ ε * ε := mul_le_mul (hp i c) (hq c j) (norm_nonneg _) hε
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε
    _ = ε := mul_one ε

theorem dist_one_le_of_mem_Vb (ε : ℝ) (hε : 0 ≤ ε) (p : Matrix (Fin r) (Fin r) K) (hp : p ∈ IdentityEntrywiseBall r ε) :
    @dist (Fin r → Fin r → K) _ p (1 : Matrix (Fin r) (Fin r) K) ≤ ε := by
  refine (dist_pi_le_iff hε).2 fun i => (dist_pi_le_iff hε).2 fun j => ?_
  rw [dist_eq_norm]; exact hp i j

theorem mem_identityEntrywiseBall_of_dist_le (ε : ℝ) (p : Matrix (Fin r) (Fin r) K)
    (hp : @dist (Fin r → Fin r → K) _ p (1 : Matrix (Fin r) (Fin r) K) ≤ ε) : p ∈ IdentityEntrywiseBall r ε := by
  intro i j
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist (p i) ((1 : Matrix (Fin r) (Fin r) K) i) j).trans
    ((dist_le_pi_dist (p : Fin r → Fin r → K) ((1 : Matrix (Fin r) (Fin r) K) : Fin r → Fin r → K) i).trans hp)

theorem identityEntrywiseBall_mem_nhds (ε : ℝ) (hε : 0 < ε) : IdentityEntrywiseBall r ε ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) K) := by
  refine Filter.mem_of_superset (@Metric.closedBall_mem_nhds (Fin r → Fin r → K) _ (1 : Matrix (Fin r) (Fin r) K) ε hε) ?_
  intro p hp; exact mem_identityEntrywiseBall_of_dist_le r ε p hp

theorem isCompact_identityEntrywiseBall [ProperSpace K] (ε : ℝ) (hε : 0 ≤ ε) : IsCompact (IdentityEntrywiseBall r ε : Set (Matrix (Fin r) (Fin r) K)) := by
  have hc : IsCompact (@Metric.closedBall (Fin r → Fin r → K) _ (1 : Matrix (Fin r) (Fin r) K) ε) :=
    isCompact_closedBall _ _
  refine hc.of_isClosed_subset ?_ (fun p hp => dist_one_le_of_mem_Vb r ε hε p hp)
  have : (IdentityEntrywiseBall r ε : Set (Matrix (Fin r) (Fin r) K)) =
      ⋂ i, ⋂ j, {p : Matrix (Fin r) (Fin r) K | ‖p i j - (1 : Matrix (Fin r) (Fin r) K) i j‖ ≤ ε} := by
    ext p; simp [IdentityEntrywiseBall]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ continuous_const
  exact Continuous.norm (Continuous.sub (show Continuous fun p : Matrix (Fin r) (Fin r) K => p i j from
    (continuous_apply j).comp (continuous_apply i)) continuous_const)
end V

theorem continuous_upperLeftBlockEmbed₂ {G : Glob F k} (Q : QS G) (n r : ℕ) :
    Continuous (fun a : Matrix (Fin r) (Fin r) Q.x.K => (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i.val < r ∧ j.val < r
  · simp only [upperLeftBlockEmbed, Matrix.of_apply, dif_pos h]
    exact (continuous_apply _).comp (continuous_apply _)
  · simp only [upperLeftBlockEmbed, Matrix.of_apply, dif_neg h]; exact continuous_const

theorem exists_eps {G : Glob F k} (Q : QS G) (n r : ℕ) (W : Set (Matrix (Fin n) (Fin n) Q.x.K))
    (hW : W ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ p ∈ IdentityEntrywiseBall r ε, (upperLeftBlockEmbed n p : Matrix (Fin n) (Fin n) Q.x.K) ∈ W := by
  have h1 : (fun a : Matrix (Fin r) (Fin r) Q.x.K => (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K)) ⁻¹' W ∈
      𝓝 (1 : Matrix (Fin r) (Fin r) Q.x.K) := by
    refine (continuous_upperLeftBlockEmbed₂ Q n r).continuousAt.preimage_mem_nhds ?_
    show W ∈ 𝓝 (upperLeftBlockEmbed n (1 : Matrix (Fin r) (Fin r) Q.x.K))
    rw [upperLeftBlockEmbed_one Q n r]; exact hW
  obtain ⟨δ, hδ, hball⟩ := (@Metric.mem_nhds_iff (Fin r → Fin r → Q.x.K) _ _ _).1 h1
  refine ⟨min (δ / 2) (1 / 2), by positivity, by
    have := min_le_right (δ / 2) (1 / 2 : ℝ); linarith, fun p hp => ?_⟩
  have hd := dist_one_le_of_mem_Vb r _ (by positivity) p hp
  exact hball (show @dist (Fin r → Fin r → Q.x.K) _ p (1 : Matrix (Fin r) (Fin r) Q.x.K) < δ by
    have := min_le_left (δ / 2) (1 / 2 : ℝ); linarith)
end ArtinGaloisProofs.SplitLocalKernelBlocks
