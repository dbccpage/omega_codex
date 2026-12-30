import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.Semilinear
namespace ArtinAllFields.EF.An
open IsLocalRing TensorProduct
variable {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup W] [Module Λ W] [Module.Flat Λ W]

theorem flat_coeff_mem {ι : Type} {v : ι → W} (l : ι → W →ₗ[Λ] ResidueField Λ) (zero : Pairwise fun i j => l i (v j) = 0) (one : ∀ i, l i (v i) = 1)
    {J : Ideal Λ} {x} (h : Finsupp.linearCombination Λ v x ∈ J • (⊤ : Submodule Λ W)) (i) : x i ∈ J := by
  suffices ∀ (Q : Type) [CommRing Q] [Algebra Λ Q], Function.Surjective (algebraMap Λ Q) → (1 : Q) ⊗ₜ[Λ] Finsupp.linearCombination Λ v x = 0 →
      algebraMap Λ Q (x i) = 0 from Ideal.Quotient.eq_zero_iff_mem.1 (this (Λ ⧸ J) Ideal.Quotient.mk_surjective
        ((quotTensorEquivQuotSMul W J).symm.map_eq_zero_iff.2 ((Submodule.Quotient.mk_eq_zero _).2 h)))
  intro Q _ _ su z
  cases subsingleton_or_nontrivial Q
  · exact Subsingleton.elim _ _
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have a : ResidueField Λ →ₐ[Λ] ResidueField Q := IsScalarTower.toAlgHom Λ _ _
  have li := Module.IsLocalRing.linearIndependent_of_flat (R := Q) (fun i => (1 : Q) ⊗ₜ[Λ] v i) (.of_pairwise_dual_eq_zero_one _
    (fun i => ((a.toLinearMap ∘ₗ l i).liftBaseChange Q).liftBaseChange (ResidueField Q)) (fun i j ne => by simp [zero ne]) (by simp [one]))
  by_cases e : x i = 0
  · simp [e]
  exact linearIndependent_iff'.1 li x.support (fun i => algebraMap Λ Q (x i))
    (by simpa [Finsupp.linearCombination_apply, Finsupp.sum, tmul_sum] using z) i (by simpa)

theorem flat_retraction [IsAdicComplete (maximalIdeal Λ) Λ] {w : W} (h : w ∉ maximalIdeal Λ • (⊤ : Submodule Λ W)) : ∃ r : W →ₗ[Λ] Λ, r w = 1 := by
  have iff (x : W) : mk Λ (ResidueField Λ) W 1 x = 0 ↔ x ∈ maximalIdeal Λ • (⊤ : Submodule Λ W) :=
    (quotTensorEquivQuotSMul W (maximalIdeal Λ)).symm.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _ (x := x))
  have su := mk_surjective Λ W (ResidueField Λ) residue_surjective
  generalize mk Λ (ResidueField Λ) W 1 = q at iff su
  obtain ⟨s, -, hw, sp, li⟩ := exists_linearIndepOn_extension (K := ResidueField Λ) (v := q) (.singleton ((iff w).not.2 h)) (Set.subset_univ _)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis s (ResidueField Λ) _, ∀ i : s, q i = b i := ⟨.mk li fun x _ => Submodule.span_mono (Set.image_eq_range q s).le (sp (by simpa using su x)), fun i => (Module.Basis.mk_apply li _ i).symm⟩
  let f := Finsupp.linearCombination Λ ((↑) : s → W)
  have bij := Pat.Ex.bijective_map (J := maximalIdeal Λ) f (fun n x m => by
    rw [← x.sum_single]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem_smul (flat_coeff_mem (fun i => (b.coord i).restrictScalars Λ ∘ₗ q) (fun i j ne => by simp [hb, ne]) (by simp [hb]) m i) trivial)
    fun x => by
      simp only [← iff, map_sub, sub_eq_zero]
      refine Submodule.span_induction (Set.forall_mem_range.2 fun i => ⟨.single i 1, by simp [f, hb]⟩) ⟨0, by simp⟩ ?_ (residue_surjective.forall.2 ?_) (b.mem_span (q x))
      · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by simp⟩
      · rintro a _ _ ⟨x, rfl⟩; exact ⟨a • x, by rw [map_smul, map_smul]; exact (algebraMap_smul (ResidueField Λ) a _).symm⟩
  obtain ⟨g, hg⟩ : ∃ g : W →ₗ[Λ] AdicCompletion (maximalIdeal Λ) (s →₀ Λ), ∀ x, g (f x) = .of _ _ x :=
    ⟨(LinearEquiv.ofBijective _ bij).symm.toLinearMap.restrictScalars Λ ∘ₗ AdicCompletion.of _ _,
      fun x => (LinearEquiv.ofBijective _ bij).symm_apply_apply (.of _ _ x)⟩
  refine ⟨(AdicCompletion.ofLinearEquiv (maximalIdeal Λ) Λ).symm.toLinearMap ∘ₗ (AdicCompletion.map _ (Finsupp.lapply ⟨w, hw rfl⟩)).restrictScalars Λ ∘ₗ g, ?_⟩
  have := hg (.single ⟨w, hw rfl⟩ 1)
  simp only [f, Finsupp.linearCombination_single, one_smul] at this
  simp [this, AdicCompletion.map_of]

end ArtinAllFields.EF.An
