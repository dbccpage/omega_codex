import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.ConjugationPower

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationCentrality

open NrLE

theorem autFiltration_commutator_mem_succ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {ι : Type} {x : ι → G} {i0 : ι} (hG : Gen x) {j : ℕ} (hj : 1 ≤ j) {a de : G ≃ₜ* G}
    (ha : ExistsConjugatorAtDepth x i0 1 a) (hde : ExistsConjugatorAtDepth x i0 j de) :
    ExistsConjugatorAtDepth x i0 (j + 1) ((a.symm.trans (de.trans a)).trans de.symm) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨f, hf⟩ := hde
  have hs := conjugatorFamily_symm hu
  have hbe : ∀ i, a.symm (x i) = a.symm (u i)⁻¹ * x i ^ 1 * (a.symm (u i)⁻¹)⁻¹ := fun i => by
    rw [pow_one]; exact hs.1 i
  obtain ⟨F, hF, hcl⟩ := conjugatorClassUnderConjugation_holds G ι x i0 hG a.symm 1 _ hbe j hj de f hf
  have heq : (a.symm.trans de).trans a.symm.symm = a.symm.trans (de.trans a) := by
    ext y; simp
  rw [heq] at hF
  have hds := conjugatorFamily_symm hf
  have hc := conjugatorFamily_trans hds hF
  refine ⟨_, hc.1, fun i => ?_⟩
  have := closedLowerCentralSeries_normal (G := G) (j + 1)
  have A : ((F i * (F i0)⁻¹ : G) : G ⧸ ClosedLowerCentralTerm G (j + 1)) = ((f i * (f i0)⁻¹ : G) : G ⧸ ClosedLowerCentralTerm G (j + 1)) := by
    have h1 := hcl i
    simp only [one_pow, pow_one] at h1
    exact QuotientGroup.eq.mpr h1
  have B := QuotientGroup.eq.mpr (conjugatorClass_mul_mem_lowerCentral_succ hG hj hds hF i)
  have C := QuotientGroup.eq.mpr (conjugatorClass_mul_mem_lowerCentral_succ hG hj hds hf i)
  rw [← QuotientGroup.eq_one_iff, ← B, QuotientGroup.mk_mul, A, ← QuotientGroup.mk_mul, C]
  simp

end AutFiltrationCentrality
end G
end PadicSections
