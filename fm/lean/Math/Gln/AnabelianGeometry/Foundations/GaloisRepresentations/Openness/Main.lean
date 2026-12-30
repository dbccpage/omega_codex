import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Openness.NormDivisibility

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B CurveTraceFormula GeometricTowerFields FunctionFieldLFunctionRoots

theorem towerRepOpenKernels_holds : TowerRepOpenKernels := by
  intro l p _ hp hlp ka K _ _ _ _ _ hfun E _ _ _ _ _ j W hW s hsc hs2 hs1 f L' _ hkL hFL hstab
    O _ _ _ _ _ ι hι hιn ρ hLift hCmp c
  have hW1 : normalizedRepMatrix j W s 1 = 1 := by
    ext i k; simp [normalizedRepMatrix, Matrix.one_apply]
  have hV : {σ : HE.GK K | ∀ i k, ‖(normalizedRepMatrix j W s σ - 1) i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c} ∈
      nhds (1 : HE.GK K) := by
    have h1 : ∀ i k, ∀ᶠ g in nhds (1 : HE.GK K),
        ‖(normalizedRepMatrix j W s g - 1) i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c := by
      intro i k
      have hcg : Continuous fun g : HE.GK K => (normalizedRepMatrix j W s g - 1) i k := by
        simp only [Matrix.sub_apply]
        exact (congruenceSubgroupPowIndex_cont j W hW s hsc i k).sub continuous_const
      have h0 := hcg.continuousAt (x := 1)
      have hv : (normalizedRepMatrix j W s 1 - 1) i k = 0 := by rw [hW1, sub_self]; rfl
      rw [ContinuousAt, hv] at h0
      have hball : Metric.closedBall (0 : EllAdicAlgClosure l) (‖(l : EllAdicAlgClosure l)‖ ^ c) ∈ nhds (0 : EllAdicAlgClosure l) :=
        Metric.closedBall_mem_nhds _ (pow_pos (ellAdicAlgClosure_norm_prime_pos l) _)
      filter_upwards [h0 hball] with g hg
      simpa using hg
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h1 i)] with g hg
    exact hg
  obtain ⟨U', hU', hU'V⟩ := exists_open_tower_lift_near_one p K l L' (PlacesOverFinsetOfPlaces (p := p) f L') _ hV
  let P : (Fin 2 → O) → Prop := fun x => ∃ w, x = ((l : O) ^ c) • w
  have hPadd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [smul_add]⟩
  have hPneg : ∀ x, P x → P (-x) := by
    rintro x ⟨a, rfl⟩; exact ⟨-a, by rw [smul_neg]⟩
  have hPmap : ∀ (g : (Fin 2 → O) →ₗ[O] (Fin 2 → O)) x, P x → P (g x) := by
    rintro g x ⟨a, rfl⟩; exact ⟨g a, by rw [map_smul]⟩
  let U : Subgroup (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) :=
  { carrier := {u | ∀ v, P (ρ u v - v)}
    one_mem' := fun v => ⟨0, by simp⟩
    mul_mem' := by
      intro a b ha hb v
      have : ρ (a * b) v - v = ρ a (ρ b v - v) + (ρ a v - v) := by
        rw [map_mul, Module.End.mul_apply, map_sub]; abel
      rw [this]; exact hPadd _ _ (hPmap _ _ (hb v)) (ha v)
    inv_mem' := by
      intro a ha v
      have h1 : ρ a (ρ a⁻¹ v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      have : ρ a⁻¹ v - v = -(ρ a (ρ a⁻¹ v) - ρ a⁻¹ v) := by rw [h1]; abel
      rw [this]; exact hPneg _ (ha _) }
  have hsub : ∀ u ∈ U', ∀ v, P (ρ u v - v) := by
    intro u hu v
    obtain ⟨σ, hσV, hσ⟩ := hU'V u hu
    have hC := hCmp u σ hσ v
    have hent : ∀ i, ‖ι ((ρ u v - v) i)‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c := by
      intro i
      have hCi := congrFun hC i
      have e : ι ((ρ u v - v) i) = ∑ k, (normalizedRepMatrix j W s σ - 1) i k * ι (v k) := by
        rw [Pi.sub_apply, map_sub, hCi]
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
      rw [e]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
      rw [norm_mul]
      calc ‖(normalizedRepMatrix j W s σ - 1) i k‖ * ‖ι (v k)‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c * 1 :=
            mul_le_mul (hσV i k) (hιn _) (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    have hb : ∀ i, ∃ b : O, (ρ u v - v) i = (l : O) ^ c * b :=
      fun i => exists_eq_prime_pow_mul_of_norm_le₂ ι hι hιn _ c (hent i)
    choose b hb using hb
    exact ⟨b, funext fun i => by rw [hb i, Pi.smul_apply, smul_eq_mul]⟩
  refine ⟨U, Subgroup.isOpen_of_mem_nhds U (Filter.mem_of_superset hU' (fun u hu => hsub u hu)), ?_⟩
  intro u hu v
  obtain ⟨w, hw⟩ := hu v
  rw [hw]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

end G
end PadicSections
