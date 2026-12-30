import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace DualityNonvanishing

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_ne {g : ℤ} {K0 : HDiv ka K} {om : (HPlace ka K → K) →ₗ[ka] ka}
    (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K g K0 om) (V : HPlace ka K) :
    ∃ η ∈ PadicSections.K.RepartitionSpace ka K, om η ≠ 0 := by
  have hk := hW.2.2.2.2.2.1 (K0 + Finsupp.single V 1)
  have hnle : ¬ (K0 + Finsupp.single V 1 ≤ K0) := by
    intro h
    have := Finsupp.le_def.1 h V
    simp at this
  rw [← hk] at hnle
  push Not at hnle
  obtain ⟨η, hη, hne⟩ := hnle
  exact ⟨η, Submodule.subset_span (Set.mem_iUnion.2 ⟨_, hη⟩), hne⟩

theorem pair_ne {g : ℤ} {K0 : HDiv ka K} {om : (HPlace ka K → K) →ₗ[ka] ka}
    (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K g K0 om) (V : HPlace ka K) {a : K} (ha : a ≠ 0) :
    ∃ ξ ∈ PadicSections.K.RepartitionSpace ka K, om (a • ξ) ≠ 0 := by
  obtain ⟨η, hη, hne⟩ := exists_ne hW V
  refine ⟨a⁻¹ • η, (PadicSections.K.RepartitionSpace ka K).smul_mem _ hη, ?_⟩
  rwa [smul_smul, mul_inv_cancel₀ ha, one_smul]

end DualityNonvanishing
end G
end PadicSections
