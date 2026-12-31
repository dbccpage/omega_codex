import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalOrbitalIntegral.SliceBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem box_compact {K : Type} [NormedField K] [ProperSpace K] (r : ℕ) (M : ℝ) :
    IsCompact {X : Matrix (Fin r) (Fin r) K | ∀ i j, ‖X i j‖ ≤ M} := by
  by_cases hM : 0 ≤ M
  · have hc : IsCompact (@Metric.closedBall (Fin r → Fin r → K) _ 0 M) := isCompact_closedBall _ _
    refine hc.of_isClosed_subset ?_ ?_
    · have : {X : Matrix (Fin r) (Fin r) K | ∀ i j, ‖X i j‖ ≤ M} = ⋂ i, ⋂ j, {X : Matrix (Fin r) (Fin r) K | ‖X i j‖ ≤ M} := by
        ext X; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ continuous_const
      exact Continuous.norm (show Continuous fun p : Matrix (Fin r) (Fin r) K => p i j from
        (continuous_apply j).comp (continuous_apply i))
    · intro X hX
      show @dist (Fin r → Fin r → K) _ X 0 ≤ M
      refine (dist_pi_le_iff hM).2 fun i => (dist_pi_le_iff hM).2 fun j => ?_
      rw [dist_eq_norm]; simpa using hX i j
  · have : {X : Matrix (Fin r) (Fin r) K | ∀ i j, ‖X i j‖ ≤ M} ⊆ ∅ ∨ IsEmpty (Fin r) := by
      by_cases hr : r = 0
      · right; subst hr; infer_instance
      · left; intro X hX; exact absurd ((norm_nonneg _).trans (hX ⟨0, by omega⟩ ⟨0, by omega⟩)) hM
    rcases this with h | h
    · exact (Set.subset_empty_iff.1 h) ▸ isCompact_empty
    · exact Set.Finite.isCompact (Set.toFinite _)

theorem unit_box_compact {K : Type} [NormedField K] [ProperSpace K] (r : ℕ) (M : ℝ) :
    IsCompact {u : GL (Fin r) K | ∀ i j, ‖u.val i j‖ ≤ M ∧ ‖(u⁻¹).val i j‖ ≤ M} := by
  set A := {X : Matrix (Fin r) (Fin r) K | ∀ i j, ‖X i j‖ ≤ M}
  have hA := box_compact (K := K) r M
  have hA' : IsCompact (MulOpposite.unop ⁻¹' A : Set (Matrix (Fin r) (Fin r) K)ᵐᵒᵖ) :=
    (MulOpposite.opHomeomorph.symm.isCompact_preimage).2 hA
  have := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hA.prod hA')
  convert this using 1
  ext u; simp [A, Units.embedProduct, forall_and]

set_option synthInstance.maxHeartbeats 200000 in
theorem supp_slice {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (hr1 : 1 ≤ r) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hT : Q.Test ω Φ) (t : ℤ) :
    HasCompactSupport (fun a : Q.x.G r × Q.x.G r =>
      if ‖a.1.val.det‖ * ‖a.2.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral n r Φ a.1 a.2 else 0) := by
  haveI := SymplecticTransfer.fvProper Q.x.v
  obtain ⟨M, -, hM⟩ := slice_bound Q n r hr hr1 ω Φ hT t
  refine HasCompactSupport.intro ((unit_box_compact r M).prod (unit_box_compact r M)) fun a ha => ?_
  by_contra hne
  apply ha
  split_ifs at hne with hsl
  · have h := hM a.1 a.2 hsl hne
    exact ⟨fun i j => ⟨(h i j).1, (h i j).2.1⟩, fun i j => ⟨(h i j).2.2.1, (h i j).2.2.2⟩⟩
  · exact absurd rfl hne

theorem loc_slice {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (hr1 : 1 ≤ r) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hT : Q.Test ω Φ) (t : ℤ) :
    IsLocallyConstant (fun a : Q.x.G r × Q.x.G r =>
      if ‖a.1.val.det‖ * ‖a.2.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral n r Φ a.1 a.2 else 0) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨a₁, a₂⟩
  obtain ⟨ε, hε, hε1, hloc⟩ := loc_const Q n r hr hr1 ω Φ hT a₁ a₂
  let φ : Q.x.G r × Q.x.G r → Matrix (Fin r) (Fin r) Q.x.K × Matrix (Fin r) (Fin r) Q.x.K :=
    fun y => ((a₁⁻¹ * y.1).val, (a₂⁻¹ * y.2).val)
  have hφ : Continuous φ :=
    (Units.continuous_val.comp (continuous_const.mul continuous_fst)).prodMk
      (Units.continuous_val.comp (continuous_const.mul continuous_snd))
  have hφ1 : φ (a₁, a₂) = (1, 1) := by simp [φ]
  have hN : φ ⁻¹' (IdentityEntrywiseBall r ε ×ˢ IdentityEntrywiseBall r ε) ∈ 𝓝 (a₁, a₂) := by
    refine hφ.continuousAt.preimage_mem_nhds ?_
    rw [hφ1]; exact prod_mem_nhds (identityEntrywiseBall_mem_nhds r ε hε) (identityEntrywiseBall_mem_nhds r ε hε)
  filter_upwards [hN] with y hy
  obtain ⟨h₁, h₂⟩ := hy
  obtain ⟨p₁, hp₁⟩ : ∃ p, p = a₁⁻¹ * y.1 := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, p = a₂⁻¹ * y.2 := ⟨_, rfl⟩
  have e₁ : y.1 = a₁ * p₁ := by rw [hp₁, mul_inv_cancel_left]
  have e₂ : y.2 = a₂ * p₂ := by rw [hp₂, mul_inv_cancel_left]
  replace h₁ : p₁.val ∈ IdentityEntrywiseBall r ε := by rw [hp₁]; exact h₁
  replace h₂ : p₂.val ∈ IdentityEntrywiseBall r ε := by rw [hp₂]; exact h₂
  obtain ⟨i₁, i₁'⟩ := norm_apply_and_inv_le_one_of_mem_Vb Q r ε hε.le hε1 p₁ h₁
  obtain ⟨i₂, i₂'⟩ := norm_apply_and_inv_le_one_of_mem_Vb Q r ε hε.le hε1 p₂ h₂
  have hd : ‖y.1.val.det‖ * ‖y.2.val.det‖ = ‖a₁.val.det‖ * ‖a₂.val.det‖ := by
    rw [e₁, e₂, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      det_norm_one_of_int p₁ i₁ i₁', det_norm_one_of_int p₂ i₂ i₂', mul_one, mul_one]
  show (if ‖y.1.val.det‖ * ‖y.2.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral n r Φ y.1 y.2 else 0) =
    (if ‖a₁.val.det‖ * ‖a₂.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral n r Φ a₁ a₂ else 0)
  rw [hd, e₁, e₂, hloc p₁ p₂ h₁ h₂]
end ArtinGaloisProofs.SplitLocalKernelBlocks
