import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField RamanujanSelberg

namespace GeneralLinearForms.JacquetLanglandsSteinberg

theorem Like.sum {H G ι : Type} [Group H] [Group G] {j : H →* G} {φ w : G → ℂ} (h : Like j φ j w) (s : Finset ι) (y : ι → H) (c : ℂ)
    (e : ∀ g, ∑ i ∈ s, φ (g * j (y i)) = c * φ g) (g : G) : ∑ i ∈ s, w (g * j (y i)) = c * w g := by
  have key (u : G → ℂ) (g : G) : ((∑ i ∈ s, .single (y i) 1 - .single 1 c : H →₀ ℂ).sum fun y c => c * u (g * j y)) =
      ∑ i ∈ s, u (g * j (y i)) - c * u g := by
    simpa [Finsupp.linearCombination_apply, -map_sub, -map_sum] using
      show Finsupp.linearCombination ℂ (fun y => u (g * j y)) (∑ i ∈ s, .single (y i) 1 - .single 1 c) = _ by simp
  exact sub_eq_zero.1 ((key w g).symm.trans (h _ (fun g => (key φ g).trans (sub_eq_zero.2 (e g))) g))

theorem s_like (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_like k := fun n v φ w a hs h => by
  refine ⟨fun κ hκ g => ?_, fun ϖ hϖ j h1 hj => ?_⟩
  · simpa using! h.sum {κ} id 1 (fun g => by simpa using! hs.1 κ hκ g) g
  · have e := hs.2 ϖ hϖ j h1 hj
    have f : (MulAction.orbit (RamanujanBound.Statement.maximalCompact n v) ((RamanujanBound.Statement.heckeMatrix ϖ j : GL (Fin n) _) : _ ⧸ RamanujanBound.Statement.maximalCompact n v)).Finite :=
      Main.Top.s_EigenvectorFromZeros_doubleCosetFiniteUnion k v n _
    simp only [finsum_mem_eq_finite_toFinset_sum _ f] at e ⊢
    exact h.sum _ _ _ e

end GeneralLinearForms.JacquetLanglandsSteinberg
