import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.UnramifiedCharacters

open NumberField Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedCharacterNorm₂

lemma unitary_character_prod {α : Type} (s : Finset α) (z : α → ℂ) (hz : ∀ a ∈ s, z a ≠ 0) (m : ℤ) (t : ℝ) :
    ((∏ a ∈ s, z a) / conj (∏ a ∈ s, z a)) ^ m * Complex.exp ((t * Real.log ‖∏ a ∈ s, z a‖ : ℝ) * I)
      = ∏ a ∈ s, ((z a / conj (z a)) ^ m * Complex.exp ((t * Real.log ‖z a‖ : ℝ) * I)) := by
  rw [Finset.prod_mul_distrib, map_prod, ← Finset.prod_div_distrib, Finset.prod_zpow, norm_prod,
    Real.log_prod (fun a ha => norm_ne_zero_iff.mpr (hz a ha)), Finset.mul_sum, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.sum_mul]

lemma fib (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ι : F →+* ℂ) (y : E) :
    ∏ σ ∈ Finset.univ.filter (fun σ : E →+* ℂ => σ.comp (algebraMap F E) = ι), σ y
      = ι (Algebra.norm F y) := by
  letI := ι.toAlgebra
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have h := Algebra.norm_eq_prod_embeddings F ℂ y
  rw [show ι (Algebra.norm F y) = algebraMap F ℂ (Algebra.norm F y) from rfl, h]
  symm
  refine Finset.prod_bij (fun (σ : E →ₐ[F] ℂ) _ => (σ : E →+* ℂ)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    exact σ.commutes x
  · intro a _ b _ hab
    ext x
    exact congrArg (fun f : E →+* ℂ => f x) hab
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact ⟨{ σ with commutes' := fun x => congrArg (fun f : F →+* ℂ => f x) hσ }, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

theorem main : GeneralLinearForms.WeakTransferTowers.InfiniteTypeCharacterPullback := by
  intro F E _ _ _ _ _ m t y hy
  unfold GeneralLinearForms.Hk.ac
  rw [← Finset.prod_fiberwise Finset.univ (fun σ : E →+* ℂ => σ.comp (algebraMap F E))]
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [← fib F E ι y, unitary_character_prod _ _ (fun σ _ => (map_ne_zero σ).mpr hy)]
  refine Finset.prod_congr rfl fun σ hσ => ?_
  simp only [(Finset.mem_filter.mp hσ).2]

end GeneralLinearForms.Proofs₂.UnramifiedCharacterNorm₂
