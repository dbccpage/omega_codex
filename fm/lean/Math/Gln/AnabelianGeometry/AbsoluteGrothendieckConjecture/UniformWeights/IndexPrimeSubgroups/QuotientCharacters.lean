import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G]

theorem co_surj (χ : G →* Multiplicative (ZMod p)) {y0 : G} (hy0 : χ y0 ≠ 1) : Function.Surjective χ := by
  intro m
  set c := Multiplicative.toAdd (χ y0)
  have hc : c ≠ 0 := fun h => hy0 (by
    have : χ y0 = Multiplicative.ofAdd c := rfl
    rw [this, h]; rfl)
  refine ⟨y0 ^ (Multiplicative.toAdd m * c⁻¹).val, ?_⟩
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  show _ • c = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc, mul_one]

theorem co_conj_ker (χ : G →* Multiplicative (ZMod p)) (t y : G) : t * y * t⁻¹ ∈ χ.ker ↔ y ∈ χ.ker := by
  simp only [MonoidHom.mem_ker, map_mul, map_inv]
  rw [mul_comm (χ t), mul_assoc, mul_inv_cancel, mul_one]

variable [TopologicalSpace G]

theorem co_idx_ker (χ : G →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ) {y0 : G} (hy0 : χ y0 ≠ 1) :
    OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p ⊤ χ.ker ∧ IsOpen (χ.ker : Set G) := by
  refine ⟨⟨le_top, χ.comp (⊤ : Subgroup G).subtype, hχ.comp_continuous continuous_subtype_val, ?_,
    fun x => Iff.rfl⟩, hχ.isOpen_fiber 1⟩
  intro m
  obtain ⟨y, hy⟩ := co_surj p χ hy0 m
  exact ⟨⟨y, trivial⟩, hy⟩

variable [IsTopologicalGroup G]

theorem co_lift_lc {M : Type} [Group M] (N : Subgroup G) [N.Normal] (φ : G →* M) (hφ : IsLocallyConstant φ)
    (hN : N ≤ φ.ker) : IsLocallyConstant (QuotientGroup.lift N φ hN) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro m
  rw [← (QuotientGroup.isQuotientMap_mk N).isOpen_preimage]
  exact hφ.isOpen_fiber m

theorem co_quot_prop (hP : ProP p G) (N : Subgroup G) [N.Normal] : ProP p (G ⧸ N) := by
  intro O hO hOn
  have h1 : IsOpen ((O.comap (QuotientGroup.mk' N) : Subgroup G) : Set G) :=
    hO.preimage QuotientGroup.continuous_mk
  obtain ⟨k, hk⟩ := hP _ h1 (hOn.comap _)
  refine ⟨k, ?_⟩
  rw [← hk, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]

end

end
end AbsoluteGrothendieck.UniformWeights.Core
