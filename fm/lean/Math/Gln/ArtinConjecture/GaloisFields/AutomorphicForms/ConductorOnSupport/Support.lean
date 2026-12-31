import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorCarrier
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem ae_zero_of_int {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] (g : X → ℂ)
    (hg : Measurable g) (M : ℝ) (hb : ∀ x, ‖g x‖ ≤ M) (h : ∫ x, star (g x) * g x ∂ν = 0) : ∀ᵐ x ∂ν, g x = 0 := by
  have e1 : ∀ x, star (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp_rw [e1] at h
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h
  have hint : Integrable (fun x => ‖g x‖ ^ 2) ν := by
    refine Integrable.of_bound (hg.norm.pow_const 2).aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun x => ?_)
    have h0 : 0 ≤ ‖g x‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ h0 (hb x) 2
  have := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 h
  filter_upwards [this] with x hx
  simpa using hx

theorem carrier : ArtinGalois.AutomorphicHeckeAnalysis.CCCarrier := by
  intro hSMb hTr a ε rec hL k _ _ r Z hr
  obtain ⟨j, hj⟩ := hSMb a ε rec hL k r Z hr
  refine ⟨j, ?_⟩
  intro Sg w L B ν d v U hU hH hL0 hLev hSob hSM hv hUw hUo hUc
  obtain ⟨-, hfr⟩ := hTr a ε rec hL k r Z hr Sg v hv
  obtain ⟨n, m, hmBM, hspan⟩ := hfr U {1} hUo hUc
  have h1 : (1 : (lf v).G r) ∈ ({1} : Finset ((lf v).G r)) := Finset.mem_singleton_self _
  have : IsFiniteMeasure ν := hSM.1
  have hd := hSM.2.1
  have hdb := hSM.2.2.1
  have hw1 : (fun g => ∑ y ∈ ({1} : Finset ((lf v).G r)), (1 : ℂ) * w (g * RamanujanSelberg.finitePlaceEmbedding v y)) = w := by
    funext g; simp
  have hi : ∀ i, ∀ᵐ x ∂ν, m i x ⟨1, h1⟩ * d x = 0 := by
    intro i
    obtain ⟨hmi, M, hM⟩ := hmBM i ⟨1, h1⟩
    have key := hj Sg w L B v U 1 (fun _ x => m i x ⟨1, h1⟩) (fun _ => {1}) (fun _ _ => 1) (fun _ => ν) (fun _ => d)
      hU hH hL0 hLev hSob hv hUw hUo hUc (fun _ => ⟨hmi, M, hM⟩) ?_ (fun _ => by rw [hw1]; exact hSM)
      (fun x => star (m i x ⟨1, h1⟩ * d x)) (continuous_star.measurable.comp (hmi.mul hd)) ⟨M * 1, fun x => ?_⟩
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at key
      refine ae_zero_of_int (fun x => m i x ⟨1, h1⟩ * d x) (hmi.mul hd) (M * 1) (fun x => ?_) ?_
      · rw [norm_mul]; exact mul_le_mul (hM x) (hdb x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))
      · simpa only [mul_assoc] using key
    · intro S x σ σ' hS hσ hσσ' y hy
      have hmem : m i x ∈ Submodule.span ℂ (Set.range fun i => m i x) := Submodule.subset_span ⟨i, rfl⟩
      rw [hspan S x σ σ' hS hσ hσσ'] at hmem
      have hk := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hmem y) hy
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hk
      simp at hk ⊢
      rwa [show (default : ↥({1} : Finset ((lf v).G r))) = ⟨1, h1⟩ from Subsingleton.elim _ _] at hk
    · rw [norm_star, norm_mul]; exact mul_le_mul (hM x) (hdb x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))
  have hall : ∀ᵐ x ∂ν, ∀ i, m i x ⟨1, h1⟩ * d x = 0 := ae_all_iff.2 hi
  filter_upwards [hall] with x hx hdx S σ σ' hS hσ hσσ'
  by_contra hno
  push Not at hno
  have hm0 : ∀ i, m i x = 0 := fun i => by
    funext g
    obtain ⟨g, hg⟩ := g
    rw [Finset.mem_singleton] at hg
    subst hg
    exact (mul_eq_zero.1 (hx i)).resolve_right hdx
  have hsp := hspan S x σ σ' hS hσ hσσ'
  have hbot : Submodule.span ℂ (Set.range fun i => m i x) = ⊥ := by
    simp [hm0]
  have htop : (⨅ y ∈ {y : σ'.V | ∀ u ∈ U, σ'.π u y = y},
      LinearMap.ker (Fintype.linearCombination ℂ fun g : ({1} : Finset ((lf v).G r)) => σ'.π g.1 y)) = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    refine (Submodule.mem_iInf _).2 fun y => (Submodule.mem_iInf _).2 fun hy => ?_
    by_cases hy0 : y = 0
    · subst hy0; simp [Fintype.linearCombination_apply]
    · obtain ⟨u, hu, hne⟩ := hno y hy0
      exact absurd (hy u hu) hne
  rw [hbot, htop] at hsp
  have : (fun _ => (1 : ℂ) : ({1} : Finset ((lf v).G r)) → ℂ) ∈ (⊥ : Submodule ℂ _) := hsp ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨1, h1⟩
  simp at this

end ArtinGaloisProofs.ConductorCarrier
