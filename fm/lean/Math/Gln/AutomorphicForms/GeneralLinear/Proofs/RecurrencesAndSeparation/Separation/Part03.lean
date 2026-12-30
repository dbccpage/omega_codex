import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.DegreeOneTraceIndependence

namespace GeneralLinearForms.Proofs₂.SeparationThirdPart
open GeneralLinearForms GeneralLinearForms.RecurrencesAndSeparation

theorem isMultiplier_one {X P : Type} (φ : X → P → ℂ) : MulPreservesSpanInjective φ 1 := by
  intro f hf
  simpa using hf

theorem isMultiplier_mul {X P : Type} (φ : X → P → ℂ) (A B : P → ℂ) (hA : MulPreservesSpanInjective φ A) (hB : MulPreservesSpanInjective φ B) :
    MulPreservesSpanInjective φ (A * B) := by
  intro f hf
  have h1 := hB f hf
  have h2 := hA _ h1.1
  rw [mul_assoc]
  exact ⟨h2.1, fun h => h1.2 (h2.2 h)⟩

theorem keep {X P I : Type} (φ : X → P → ℂ) (ξ : I → P → ℂ) (T : I → Equiv.Perm X)
    (hA : EisensteinSums.Act φ ξ T) (g : I) (f : P → ℂ) (hf : f ∈ Submodule.span ℂ (Set.range φ)) :
    ξ g * f ∈ Submodule.span ℂ (Set.range φ) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [← hA.2 g y]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem main : EisensteinSums.St_in → ActionWithSeparatedPowers := by
  intro hin X P I _ φ ξ T hA hF
  unfold EisensteinSums.DifferenceProduct
  refine Finset.prod_induction _ (MulPreservesSpanInjective φ) (isMultiplier_mul φ) (isMultiplier_one φ) ?_
  intro g _
  refine Finset.prod_induction _ (MulPreservesSpanInjective φ) (isMultiplier_mul φ) (isMultiplier_one φ) ?_
  intro h hh
  have hne : g ≠ h := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact fun e => hh e.symm
  intro f hf
  refine ⟨?_, hin X P I φ ξ T g h hA (hF g h hne) f hf⟩
  rw [sub_mul]
  exact Submodule.sub_mem _ (keep φ ξ T hA g f hf) (keep φ ξ T hA h f hf)

end GeneralLinearForms.Proofs₂.SeparationThirdPart
