import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.TrivialInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.RestrictionAtFinitePoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.RestrictionAtInfinity

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem constantExtensionAtInfinity_holds₂ : ConstantExtensionAtInfinity := by
  intro k _ _ Ω _ _ _ _ _ ι K _ _ Ω' _ _ _ _ _ ι' E _ _ pr ε m z p y π hε hι hι' hy hp hπ
  obtain ⟨hc, hpr, hout, hcan⟩ := hπ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hv : (y 1 - y 0)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 fun h => absurd (hy h) (by simp))
  have hq : ∀ c, algebraMap k K (p c) = (y c - y 0) * (y 1 - y 0)⁻¹ := fun c => by
    rw [← hp c, uu, div_eq_mul_inv]
  have hv' : algebraMap K Ω' (y 1 - y 0)⁻¹ ≠ 0 := (_root_.map_ne_zero _).2 hv
  refine ⟨π.comp (closureRestrictHom hι hι' (y 0) hv), ⟨hc.comp (continuous_closureRestrictHom hι hι' (y 0) hv),
    fun γ s => closureRestrictHom_action_on_constants hι hι' (y 0) hv pr π hpr γ s, ?_, fun c => ?_⟩,
    fun ν' h => ⟨_, canI_closureRestrictHom hι hι' (y 0) hv ε h, rfl⟩⟩
  · rintro γ ⟨O', a, hO, ha, hγ⟩
    rw [MonoidHom.comp_apply]
    by_cases hb : ∃ a0 : Ω, IsAlgebraic k a0 ∧
        closureEmbedding hι hι' (y 0) hv a0 = (a - algebraMap K Ω' (y 0)) * algebraMap K Ω' (y 1 - y 0)⁻¹
    · obtain ⟨a0, h0, h1⟩ := hb
      refine hout _ ⟨O'.comap (closureEmbedding hι hι' (y 0) hv), a0, at_comap_closureEmbedding hι hι' (y 0) hv hO.2.1 h0 ?_, fun c hc' => ha c ?_,
        inertia_closureRestrictHom hι hι' (y 0) hv hγ⟩
      · rw [closureEmbedding_coordinate, h1, bcS, ← sub_mul, sub_sub_sub_cancel_right]
        exact valuation_mul_lt_one_of_mem₅ ((ValuationSubring.mem_nonunits_iff _).1 hO.2.2) (hO.2.1 _)
      · rw [hc', closureEmbedding_algebraMap₂, hq, map_mul, map_sub] at h1
        exact (sub_left_inj.1 (mul_right_cancel₀ hv' h1)).symm
    · rw [closureRestrictHom_eq_one_of_not_over hι hι' (y 0) hv hO hγ hb, map_one]
  obtain ⟨ν, f, hν, hf⟩ := hcan c
  obtain ⟨ν', hν'⟩ := (canonical_generators_exist_conj K Ω' (fun M : ℕ+ => ι' (ε M)) (y c)
    (fun M => (hε.1 M).map_of_injective ι'.injective) (fun M N => by rw [← map_pow, hε.2])).1
  obtain ⟨g, hg, e⟩ := (canonical_generators_exist_conj k Ω (fun M : ℕ+ => ι (ε M)) (p c)
    (fun M => (hε.1 M).map_of_injective ι.injective) (fun M N => by rw [← map_pow, hε.2])).2 ν _ hν
    (can_closureRestrictHom hι hι' (y 0) hv ε (hq c) hν')
  have hk : π g ∈ pr.ker := by
    rw [MonoidHom.mem_ker]
    ext s
    apply ι.injective
    rw [hpr, AlgEquiv.one_apply]
    exact hg _ (isAlgebraic_embedding hι s)
  refine ⟨ν', ⟨π g, hk⟩ * f, hν', ?_⟩
  rw [MonoidHom.comp_apply, e, map_mul, map_mul, map_inv, hf]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]

theorem constantExtensionAffine_holds : ConstantExtensionAffine := by
  intro k _ _ Ω _ _ _ _ _ ι K _ _ Ω' _ _ _ _ _ ι' E _ _ pr ε m z p y π hε hι hι' hy hp hπ
  obtain ⟨π', h, -⟩ := constantExtensionAtInfinity_holds₂ k Ω ι K Ω' ι' E pr ε m z p y π hε hι hι' hy hp hπ
  exact ⟨π', h⟩

end
end AbsoluteGrothendieck.GenusZeroProLGluing
