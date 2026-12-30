import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.ProductOfRoots
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

theorem rootProductEqEpsilonSq_of_traceLimits (hR : UniformRootExponentNearOne) (hL : ClassFunctionTraceLimitOfRoots) (hX : TraceDifferenceLimitZero) : RootProductEqEpsilonSq := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv E _ _ _ _ _ j W s hCtx M x0 ch hx0 hd hH hT A hA
  obtain ⟨e, he, hAe, ⟨Bp, Bm, hBt, hBn, hBc, hBpm, hBe⟩, hArt⟩ :=
    hR l p hp hlp ka K g K0 om ψ pi hEnv E j W s hCtx M x0 ch hx0 hd hH hT A hA
  have hLC := hL l p hp hlp ka K g K0 om ψ pi hEnv M x0 ch hx0 hd hH hT e he hArt
  have hlim := hX l p hp hlp ka K g K0 om ψ pi hEnv E j W s hCtx M x0 ch hx0 hd hH hT e he hLC
  obtain ⟨_, hAc, hAt, hAcong⟩ := hA
  refine prod_roots_eq_epsilon_sq padicLogLimitConverges_holds padicLogLimitAdditive_holds padicLogLimitInjective_holds l A Bp Bm _ e he ?_ hBn ?_ hBpm hAcong ?_
  · intro b hb
    rcases Multiset.mem_add.1 hb with hb | hb
    · rcases Multiset.mem_add.1 hb with hb | hb
      · exact hAe b hb
      · exact hBe b (Multiset.mem_add.2 (Or.inl hb))
    · exact hBe b (Multiset.mem_add.2 (Or.inr hb))
  · linarith
  · refine hlim.congr fun n => ?_
    have hm : 1 ≤ e * l ^ n := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero))
    rw [hAt _ hm, hBt _ hm]

end FunctionFieldLFunctionRoots
end G
end PadicSections
