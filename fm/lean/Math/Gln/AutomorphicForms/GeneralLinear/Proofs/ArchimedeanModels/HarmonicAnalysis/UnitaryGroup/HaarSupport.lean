import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AnnihilatingKernels

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitaryReproducingKernel
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothIwasawaBounds (cpt unitary_inv₂ unitary_mul)

theorem exists_sum_inner_smul_eq {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] (cd : InnerProductSpace.Core ℂ F) :
    ∃ (m : ℕ) (b : Fin m → F), ∀ x, ∑ i, cd.inner (b i) x • b i = x := by
  letI : NormedAddCommGroup F := @InnerProductSpace.Core.toNormedAddCommGroup ℂ F _ _ _ cd
  letI : InnerProductSpace ℂ F := InnerProductSpace.ofCore cd.toCore
  exact ⟨_, stdOrthonormalBasis ℂ F, fun x => (stdOrthonormalBasis ℂ F).sum_repr' x⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ν : Measure (GL (Fin n) 𝕜)}

theorem int_c (hν : NuK ν) {f : GL (Fin n) 𝕜 → ℂ} (hf : Continuous f) : Integrable f ν := by
  have := hν.1
  obtain ⟨C, hC⟩ := (cpt (𝕜 := 𝕜) (n := n)).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hν.2.1.mono fun o ho => hC o ho)

theorem continuous_GL_mul_left (κ : GL (Fin n) 𝕜) : Continuous fun x : GL (Fin n) 𝕜 => κ * x := continuous_const.mul continuous_id

theorem int_left (hν : NuK ν) {f : GL (Fin n) 𝕜 → ℂ} (hf : Continuous f) {κ : GL (Fin n) 𝕜} (hκ : IsUnitaryGL κ) : ∫ o, f (κ * o) ∂ν = ∫ o, f o ∂ν := by
  conv_rhs => rw [← (hν.2.2 κ hκ).1]
  rw [integral_map (continuous_GL_mul_left κ).aemeasurable hf.aestronglyMeasurable]

theorem supp (hν : NuK ν) {f : GL (Fin n) 𝕜 → ℂ} (hf : Continuous f) (h0 : ∀ᵐ o ∂ν, f o = 0) : ∀ o, IsUnitaryGL o → f o = 0 := by
  intro o' ho'
  by_contra hne
  have := hν.1
  have hU : IsOpen {x | f x ≠ 0} := isOpen_ne_fun hf continuous_const
  have hU0 : ν {x | f x ≠ 0} = 0 := ae_iff.1 h0
  have hV : ∀ κ, IsUnitaryGL κ → ν ((fun x => o' * κ⁻¹ * x) ⁻¹' {x | f x ≠ 0}) = 0 := fun κ hκ => by
    rw [← Measure.map_apply (continuous_GL_mul_left _).measurable hU.measurableSet, (hν.2.2 _ (unitary_mul ho' (unitary_inv₂ hκ))).1, hU0]
  obtain ⟨t, ht, hsub⟩ := (cpt (𝕜 := 𝕜) (n := n)).elim_nhds_subcover (fun κ => (fun x => o' * κ⁻¹ * x) ⁻¹' {x | f x ≠ 0})
    (fun κ _ => (hU.preimage (continuous_GL_mul_left _)).mem_nhds (by simpa using hne))
  have h1 : ν {x | IsUnitaryGL x} = 0 := measure_mono_null hsub ((measure_biUnion_null_iff t.countable_toSet).2 fun κ hκ => hV κ (ht κ hκ))
  have h2 : ν {x | ¬ IsUnitaryGL x} = 0 := ae_iff.1 hν.2.1
  have h3 : ν Set.univ ≤ ν {x | IsUnitaryGL x} + ν {x | ¬ IsUnitaryGL x} := by
    refine (measure_mono fun x _ => ?_).trans (measure_union_le _ _)
    by_cases h : IsUnitaryGL x
    · exact Or.inl h
    · exact Or.inr h
  rw [h1, h2, measure_univ] at h3
  simp at h3

end GeneralLinearForms.Proofs₂.UnitaryReproducingKernel
