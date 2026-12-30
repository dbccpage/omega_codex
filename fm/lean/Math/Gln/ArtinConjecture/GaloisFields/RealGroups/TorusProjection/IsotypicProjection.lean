import Mathlib
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.IsotypicProjection
section sep
variable {X : Type} (M : Submodule ℂ (X → ℂ))
def pointEvaluationDual (x : X) : Module.Dual ℂ M := (LinearMap.proj x).comp M.subtype
theorem span_range_evl_eq_top [FiniteDimensional ℂ M] : Submodule.span ℂ (Set.range (pointEvaluationDual M)) = ⊤ := by
  have h : (Submodule.span ℂ (Set.range (pointEvaluationDual M))).dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro F hF
    rw [Submodule.mem_dualCoannihilator] at hF
    exact Subtype.ext (funext fun x => hF _ (Submodule.subset_span ⟨x, rfl⟩))
  have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range (pointEvaluationDual M)))
  rw [h, Submodule.dualAnnihilator_bot] at this
  exact this.symm
theorem interp [FiniteDimensional ℂ M] : ∃ (s : Finset X) (e : X → X → ℂ),
    (∀ p, e p ∈ M) ∧ ∀ F ∈ M, ∀ x, F x = ∑ p ∈ s, e p x * F p := by
  classical
  let b := Module.finBasis ℂ M
  have hc : ∀ a, ∃ c : X →₀ ℂ, (c.sum fun p r => r • pointEvaluationDual M p) = b.coord a := fun a =>
    Finsupp.mem_span_range_iff_exists_finsupp.1 (by rw [span_range_evl_eq_top M]; trivial)
  choose c hc using hc
  refine ⟨Finset.univ.biUnion fun a => (c a).support, fun p => ∑ a, c a p • (b a : X → ℂ), fun p => ?_, fun F hF x => ?_⟩
  · exact M.sum_mem fun a _ => M.smul_mem _ (b a).2
  · have h1 : ∀ a, b.repr ⟨F, hF⟩ a = ∑ p ∈ Finset.univ.biUnion (fun a => (c a).support), c a p * F p := by
      intro a
      have := (hc a).symm
      rw [Finsupp.sum_of_support_subset _ (s := Finset.univ.biUnion fun a => (c a).support)
        (Finset.subset_biUnion_of_mem (fun a => (c a).support) (Finset.mem_univ a)) _ (by simp)] at this
      simpa [pointEvaluationDual] using LinearMap.congr_fun this ⟨F, hF⟩
    have h2 := congrArg (fun G : M => (G : X → ℂ) x) (b.sum_repr ⟨F, hF⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1 a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
end sep
section proj
variable {H : Type} [Group H] {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
variable (j : T →* H) (χ : T →* ℂ)
def univPositiveCompacts : TopologicalSpace.PositiveCompacts T :=
  { carrier := Set.univ, isCompact' := isCompact_univ, interior_nonempty' := by simp }
def orbitContinuousFunctions : Submodule ℂ (H → ℂ) where
  carrier := {F | ∀ g, Continuous fun t => F (g * j t)}
  add_mem' := fun ha hb g => (ha g).add (hb g)
  zero_mem' := fun _ => continuous_const
  smul_mem' := fun c _ ha g => (ha g).const_smul c
theorem exists_proj [T2Space T] (hχ : Continuous χ) :
    ∃ P : (H → ℂ) →ₗ[ℂ] (H → ℂ), ∀ M : Submodule ℂ (H → ℂ), FiniteDimensional ℂ M → (∀ F ∈ M, ∀ g, Continuous fun t => F (g * j t)) →
      (∀ t, ∀ F ∈ M, (fun g => F (g * j t)) ∈ M) →
      (∀ F ∈ M, P F ∈ M) ∧ (∀ F ∈ M, ∀ t, P (fun g => F (g * j t)) = χ t • P F) ∧
      (∀ F ∈ M, (∀ t, (fun g => F (g * j t)) = χ t • F) → P F = F) ∧
      ∀ F ∈ M, ∀ g : H, (∀ t, g * j t = j t * g) → (fun h => F (h * g)) ∈ M →
        P (fun h => F (h * g)) = fun h => P F (h * g) := by
  letI : MeasurableSpace T := borel T
  haveI : BorelSpace T := ⟨rfl⟩
  let μ : Measure T := Measure.haarMeasure univPositiveCompacts
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hci : Continuous fun t : T => χ t⁻¹ := hχ.comp continuous_inv
  have hint : ∀ F ∈ orbitContinuousFunctions j, ∀ g, Integrable (fun t => χ t⁻¹ * F (g * j t)) μ := fun F hF g =>
    Continuous.integrable_of_hasCompactSupport (hci.mul (hF g)) (HasCompactSupport.of_compactSpace _)
  let P0 : orbitContinuousFunctions j →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun F g => ∫ t, χ t⁻¹ * F.1 (g * j t) ∂μ
      map_add' := fun F G => funext fun g => by
        simp only [Pi.add_apply, Submodule.coe_add, mul_add]
        exact integral_add (hint _ F.2 g) (hint _ G.2 g)
      map_smul' := fun c F => funext fun g => by
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring) }
  obtain ⟨P, hP⟩ := LinearMap.exists_extend P0
  have hP' : ∀ F ∈ orbitContinuousFunctions j, ∀ g, P F g = ∫ t, χ t⁻¹ * F (g * j t) ∂μ := fun F hF g =>
    congrFun (LinearMap.congr_fun hP ⟨F, hF⟩) g
  refine ⟨P, fun M hfd hc hM => ?_⟩
  have hC : ∀ F ∈ M, F ∈ orbitContinuousFunctions j := hc
  refine ⟨fun F hF => ?_, fun F hF s => ?_, fun F hF he => ?_, fun F hF g hg hgM => ?_⟩
  · obtain ⟨s, e, he, hs⟩ := interp M
    have : P F = ∑ p ∈ s, P F p • e p := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hP' F (hC F hF)]
      have hx : ∀ t, χ t⁻¹ * F (x * j t) = ∑ p ∈ s, e p x * (χ t⁻¹ * F (p * j t)) := fun t => by
        rw [hs _ (hM t F hF) x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      simp only [hx]
      rw [integral_finsetSum _ fun p _ => (hint F (hC F hF) p).const_mul _]
      exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; ring
    rw [this]
    exact M.sum_mem fun p _ => M.smul_mem _ (he p)
  · funext x
    rw [hP' _ (hC _ (hM s F hF)), Pi.smul_apply, smul_eq_mul, hP' F (hC F hF), ← integral_const_mul,
      ← integral_mul_left_eq_self (μ := μ) (fun t => χ t⁻¹ * F (x * j t * j s)) s⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [mul_inv_rev, inv_inv, map_mul, mul_assoc]
    rw [← map_mul j, ← map_mul j, show s⁻¹ * (t * s) = t by rw [mul_comm t s, inv_mul_cancel_left]]
    ring
  · funext x
    rw [hP' F (hC F hF)]
    have hx : ∀ t, χ t⁻¹ * F (x * j t) = F x := fun t => by
      rw [show F (x * j t) = χ t * F x from congrFun (he t) x, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hx)]
    simp
  · funext x
    rw [hP' _ (hC _ hgM), hP' F (hC F hF)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [mul_assoc, hg t]
end proj
end ArtinGaloisProofs.IsotypicProjection
