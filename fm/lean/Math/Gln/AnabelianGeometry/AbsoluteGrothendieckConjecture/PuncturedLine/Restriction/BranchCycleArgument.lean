import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.DecompositionSurjective

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] [IsScalarTower K (RatFunc K) Ω] in
theorem mem_procyclic_pow_of_fixes_root {ν w : Ω ≃ₐ[RatFunc K] Ω} {M : ℕ} (hM : 0 < M) {ζ r : Ω} (hζ : IsPrimitiveRoot ζ M) (hr0 : r ≠ 0)
    (hf : ν ζ = ζ) (hr : ν r = ζ * r) (hw : w ∈ ClosedCyclicSubgroup₂ ν) (hwr : w r = r) : w ∈ ClosedCyclicSubgroup₂ (ν ^ M) := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  have hU : IsOpen {γ : Ω ≃ₐ[RatFunc K] Ω | γ r = r} := (ge_ev_lc r).isOpen_fiber r
  have h1 : w ∈ closure (Subgroup.zpowers ν : Set (Ω ≃ₐ[RatFunc K] Ω)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hw
  have h2 := hU.inter_closure ⟨hwr, h1⟩
  show w ∈ closure (Subgroup.zpowers (ν ^ M) : Set (Ω ≃ₐ[RatFunc K] Ω))
  refine closure_mono ?_ h2
  rintro γ ⟨h3, m, rfl⟩
  have h4 : (ν ^ m) r = r := h3
  rw [zpow_apply_eq_zpow_mul (hζ.ne_zero hM.ne') hf hr] at h4
  obtain ⟨j, rfl⟩ := (hζ.zpow_eq_one_iff_dvd m).1 (mul_right_cancel₀ hr0 (h4.trans (one_mul r).symm))
  exact ⟨j, by show (ν ^ M) ^ j = ν ^ ((M : ℤ) * j); rw [zpow_mul, zpow_natCast]⟩

omit [CharZero K] in
theorem exists_geometric_conj_eq_pow_mod_procyclic {O : ValuationSubring Ω} {ν τ d : Ω ≃ₐ[RatFunc K] Ω} {ζ : ℕ+ → Ω} (hζ : Sys ζ) {u : Ω} (hu0 : u ≠ 0)
    (hu : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, γ u = u) (hν : Ine K O ν)
    (hc : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν)
    (hr : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = u → ν r = ζ M * r)
    (hd : ∀ z : Ω, z ∈ O ↔ d z ∈ O) (hτ : ∀ z : Ω, IsAlgebraic K z → d z = τ z) :
    ∃ g ∈ Geo K Ω, ∀ M a : ℕ, 0 < M → (∀ s : Ω, s ^ M = 1 → τ s = s ^ a) →
      (g * τ) * ν * (g * τ)⁻¹ * (ν ^ a)⁻¹ ∈ ClosedCyclicSubgroup₂ (ν ^ M) := by
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  refine ⟨d * τ⁻¹, fun z hz => ?_, fun M a hM ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hτ _ (cl_alg _ hz), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [inv_mul_cancel_right]
  obtain ⟨r, hrM⟩ := IsAlgClosed.exists_pow_nat_eq u hM
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hrM
    exact hu0 hrM.symm
  have hp : IsPrimitiveRoot (ζ ⟨M, hM⟩) M := hζ.1 ⟨M, hM⟩
  have hal : IsAlgebraic K (ζ ⟨M, hM⟩) := isAlgebraic_of_isPrimitiveRoot hM hp
  have hI : Ine K O (d * ν * d⁻¹) := inertia_conj_of_stabilizes hd hν
  have hνr := hr ⟨M, hM⟩ r hrM
  refine mem_procyclic_pow_of_fixes_root hM hp hr0 (hν.1 _ hal) hνr ((hc _).1 ((placeInertiaSubgroup K O).mul_mem hI
    ((placeInertiaSubgroup K O).inv_mem ((placeInertiaSubgroup K O).pow_mem hν a)))) ?_
  have h1 : (ν ^ a) r = (d * ν * d⁻¹) r := by
    rw [(pow_apply_eq_pow_mul_of_apply_eq_mul (hν.1 _ hal) hνr a).1, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      hr ⟨M, hM⟩ (d⁻¹ r) (by rw [← map_pow]; exact (congrArg _ hrM).trans (hu _)), map_mul, hτ _ hal,
      ha _ hp.pow_eq_one, ← AlgEquiv.mul_apply d, mul_inv_cancel, AlgEquiv.one_apply]
  have h2 := (pow_apply_eq_pow_mul_of_apply_eq_mul (hν.1 _ hal) hνr a).1
  have h0 : ζ ⟨M, hM⟩ ^ a ≠ 0 := pow_ne_zero _ (hp.ne_zero hM.ne')
  have h3 : (ν ^ a)⁻¹ r = (ζ ⟨M, hM⟩ ^ a)⁻¹ * r := by
    apply (ν ^ a).injective
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, map_mul, map_inv₀, map_pow,
      (pow_apply_eq_pow_mul_of_apply_eq_mul (hν.1 _ hal) hνr a).2, h2, inv_mul_cancel_left₀ h0]
  rw [AlgEquiv.mul_apply, h3, map_mul, map_inv₀, map_pow, hI.1 _ hal, ← h1, h2, inv_mul_cancel_left₀ h0]

omit [CharZero K] in
theorem algebraMap_ratFunc_X_ne_zero : algebraMap (RatFunc K) Ω RatFunc.X ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero

theorem branch_cycle_argument : BranchCycleArgument₂ := by
  intro K _ _ Ω _ _ _ _ _ ζ ν τ hζ h
  rcases h with ⟨a, O, hO, hI, hr⟩ | ⟨O, hK, hX, hI, hr⟩
  · obtain ⟨d, h1, h2⟩ := ge_dec K Ω O a τ hO
    exact exists_geometric_conj_eq_pow_mod_procyclic hζ (X_sub_ne_zero_of_isAlgebraic hO.1) (fun γ => by rw [map_sub, AlgEquiv.commutes, cl_K]) hI
      (canonical_generator_generates_inertia K Ω O _ ν ζ hO hI hζ.1 hr) hr h1 h2
  · obtain ⟨d, h1, h2⟩ := decomposition_surjective_at_infinity K Ω O τ ⟨hK, hX⟩
    exact exists_geometric_conj_eq_pow_mod_procyclic hζ (inv_ne_zero (algebraMap_ratFunc_X_ne_zero (K := K))) (fun γ => by rw [map_inv₀, AlgEquiv.commutes]) hI
      (canonical_generator_generates_inertia_at_infinity K Ω O ν ζ ⟨hK, hX⟩ hI hζ.1 hr) hr h1 h2

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
