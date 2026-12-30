import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.IntegralCombinations

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem valuation_eq_one_of_reduction_ne_zero (G : GoodRed E O F Fb) {h : F} (hA : h ∈ G.A) (hr : G.red h ≠ 0) :
    G.A.valuation h = 1 := by
  rcases ValuationSubring.valuation_lt_one_or_eq_one G.A ⟨h, hA⟩ with h1 | h1
  · exfalso; apply hr
    rw [Defs_red_mem G hA]
    exact (G.res_eq_zero ⟨h, hA⟩).2 h1
  · exact h1

theorem reductionSpan_map_mulLeft_unit (G : GoodRed E O F Fb) {h : F} (hA : h ∈ G.A) (hr : G.red h ≠ 0)
    (L : Submodule E F) :
    ReductionSpan G (L.map (LinearMap.mulLeft E h)) =
      (ReductionSpan G L).map (LinearMap.mulLeft (IsLocalRing.ResidueField O) (G.red h)) := by
  have hv := valuation_eq_one_of_reduction_ne_zero G hA hr
  have hmem : ∀ f : F, h * f ∈ G.A ↔ f ∈ G.A := fun f => by
    rw [← G.A.valuation_le_one_iff, ← G.A.valuation_le_one_iff, map_mul, hv, one_mul]
  unfold ReductionSpan
  rw [Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_setOf_eq, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨x, ⟨⟨f, hf, rfl⟩, hx⟩, rfl⟩
    have hfA := (hmem f).1 hx
    exact ⟨G.red f, ⟨f, ⟨hf, hfA⟩, rfl⟩, (reduction_mul_of_mem G hA hfA).symm⟩
  · rintro ⟨z, ⟨f, ⟨hf, hfA⟩, rfl⟩, rfl⟩
    exact ⟨h * f, ⟨⟨f, hf, rfl⟩, (hmem f).2 hfA⟩, reduction_mul_of_mem G hA hfA⟩

theorem reductionSpan_unit_scaling (G : GoodRed E O F Fb) : RDimCut_Scale G := by
  intro g hg0 L _
  obtain ⟨c, hc⟩ := G.val_surj g
  have hc0 : algebraMap E F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).1 hc)
  set h := (algebraMap E F c)⁻¹ * g with hh
  have hvh : G.A.valuation h = 1 := by
    rw [hh, map_mul, map_inv₀, hc, inv_mul_cancel₀]
    exact (Valuation.ne_zero_iff _).2 hc0
  have hA : h ∈ G.A := (G.A.valuation_le_one_iff h).1 hvh.le
  have hr : G.red h ≠ 0 := by
    rw [Defs_red_mem G hA]
    intro h0
    have := (G.res_eq_zero ⟨h, hA⟩).1 h0
    change G.A.valuation h < 1 at this
    rw [hvh] at this; exact lt_irrefl _ this
  have hcE : c ≠ 0 := fun h0 => hc0 (by rw [h0, map_zero])
  have hmap : L.map (LinearMap.mulLeft E g) = L.map (LinearMap.mulLeft E h) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨c • f, L.smul_mem c hf, ?_⟩
      rw [hh, Algebra.smul_def]; field_simp
    · rintro ⟨f, hf, rfl⟩
      refine ⟨c⁻¹ • f, L.smul_mem _ hf, ?_⟩
      rw [hh, Algebra.smul_def, map_inv₀]; ring
  rw [hmap, reductionSpan_map_mulLeft_unit G hA hr L]
  have hinj : Function.Injective (LinearMap.mulLeft (IsLocalRing.ResidueField O) (G.red h)) := by
    intro x y hxy
    simpa [LinearMap.mulLeft_apply, hr] using hxy
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end K
end PadicSections
