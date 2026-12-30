import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.PadicExtension

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix Filter Topology

theorem eventually_forall_mulVec_sub_mem {p d : ℕ} [Fact p.Prime] (v : Fin d → ℚ_[p])
    {U : Set (Fin d → ℚ_[p])} (hU : U ∈ 𝓝 0) : ∀ᶠ a in atTop, ∀ γ : Matrix (Fin d) (Fin d) ℤ_[p],
      γ.map (PadicInt.toZModPow a) = 1 → γ.map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ v - v ∈ U := by
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [(tendsto_prime_pow_smul (p := p) v).eventually_mem (Metric.ball_mem_nhds 0 hε)]
    with a ha γ hγ
  refine sub (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 ha).trans_le' ?_))
  rw [show γ.map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ v - v = (γ - 1).map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ v by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mulVec,
      one_mulVec]]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [norm_smul, Padic.norm_p_pow]
  refine norm_mul_le_of_le ((PadicInt.norm_le_pow_iff_mem_span_pow ((γ - 1) i j) a).2 ?_)
    (norm_le_pi_norm v j)
  rw [← PadicInt.ker_toZModPow, Matrix.sub_apply, RingHom.sub_mem_ker_iff]
  simpa [Matrix.one_apply] using congr_fun₂ hγ i j

theorem periodLattice : PeriodLattice := by
  intro p d _ μ _ flat h₀ hμ
  have h := flat.isPadicFlat hμ
  obtain ⟨r, e, he⟩ := h.exists_basis
  choose b hb he using he
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin r) (Fin d) ℚ_[p], ∀ v, C *ᵥ v = e.equivFun (h.nullSpace.mkQ v) :=
    ⟨LinearMap.toMatrix' (e.equivFun.toLinearMap ∘ₗ h.nullSpace.mkQ), LinearMap.toMatrix'_mulVec _⟩
  have ker (v : Fin d → ℚ_[p]) : C *ᵥ v = 0 ↔ v ∈ h.nullSpace := by
    rw [hC, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have single (j : Fin r) : C *ᵥ b j = Pi.single j 1 := by
    ext i
    simp only [hC, he, e.equivFun_self, Pi.single_apply, eq_comm]
  have eq (M M' : Matrix (Fin r) (Fin d) ℚ_[p]) (hM : ∀ v ∈ h.nullSpace, M *ᵥ v = 0)
      (hM' : ∀ v ∈ h.nullSpace, M' *ᵥ v = 0) (H : ∀ j, M *ᵥ b j = M' *ᵥ b j) : M = M' := by
    have : h.nullSpace.liftQ M.mulVecLin hM = h.nullSpace.liftQ M'.mulVecLin hM' :=
      e.ext fun j => by rw [← he]; exact H j
    exact ext_iff_mulVec.2 fun v => LinearMap.congr_fun this (h.nullSpace.mkQ v)
  have keeps (M : Matrix (Fin d) (Fin d) ℚ_[p]) {K : ℝ}
      (hK : ∀ v, padicExtension p μ (M *ᵥ v) ≤ K * padicExtension p μ v) :
      ∀ v ∈ h.nullSpace, (C * M) *ᵥ v = 0 := fun v hv => by
    rw [← mulVec_mulVec, ker]
    exact h.map_mem_nullSpace hv (f := M.mulVecLin) hK
  choose B hB using id hb
  obtain ⟨a, ha⟩ := (eventually_all.2 fun j =>
    eventually_forall_mulVec_sub_mem (b j) (h.eventually_mem_nullSpace (2 * (1 * B j + B j)))).exists
  refine ⟨r, a, C, Nat.pos_of_ne_zero ?_, ?_, fun φ hφ => ?_, fun γ hγ near => ?_⟩
  · rintro rfl
    refine flat.padicExtension_ne_zero hμ h₀ (funext fun v => ?_)
    simpa using (ker v).1 (Subsingleton.elim _ _) 1
  · rw [funext hC]
    exact e.equivFun.surjective.comp h.nullSpace.mkQ_surjective
  · obtain ⟨K, hK₀, hK⟩ := flat.exists_padicExtension_mulVec_le (p := p) hφ
    choose ψ hψ using fun i j =>
      h.exists_ratCast_eq_equivFun hb he ⟨_, (hB j).map (f := (φ.map Int.cast).mulVecLin) hK₀ hK⟩ i
    refine ⟨of ψ, eq _ _ (keeps _ hK) (fun v hv => ?_) fun j => ?_⟩
    · rw [← mulVec_mulVec, (ker v).2 hv, mulVec_zero]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, single, hC, mulVec_single_one]
      exact funext fun i => (hψ i j).symm
  · have hK (v : Fin d → ℚ_[p]) := ((flat.padicExtension_mulVec hγ v).trans (one_mul _).symm).le
    refine eq (C * γ.map (algebraMap ℤ_[p] ℚ_[p])) C (keeps _ hK) (fun v => (ker v).2) fun j => ?_
    rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, ker]
    have image := (hB j).map (f := (γ.map (algebraMap ℤ_[p] ℚ_[p])).mulVecLin) zero_le_one hK
    exact ha j γ near (h.heightLE_sub image (hB j))

end MainClauses.AnabelianReciprocity.ProP.Reduction
