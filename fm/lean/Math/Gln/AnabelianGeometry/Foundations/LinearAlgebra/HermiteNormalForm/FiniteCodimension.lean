import Gln.AnabelianGeometry.Foundations.LinearAlgebra.HermiteNormalForm.Reduction
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

section
variable {k : Type} [Field k]

theorem finrank_quotient_range_eq_natDegree_det {r : ℕ} (K : Matrix (Fin r) (Fin r) k[X]) (h : IsHermiteNormalForm₂ K) :
    Module.Finite k ((Fin r → k[X]) ⧸ LinearMap.range (Matrix.toLin' K)) ∧
      Module.finrank k ((Fin r → k[X]) ⧸ LinearMap.range (Matrix.toLin' K)) = K.det.natDegree := by
  let n : Fin r → ℕ := fun i => (K i i).natDegree
  have hdeg : ∀ i, (K i i).degree = (n i : WithBot ℕ) := fun i =>
    Polynomial.degree_eq_natDegree (h i).1.ne_zero
  let ψ : ((i : Fin r) → Fin (n i) → k) →ₗ[k] (Fin r → k[X]) :=
    LinearMap.pi fun i => (degreeLT k (n i)).subtype ∘ₗ (degreeLTEquiv k (n i)).symm.toLinearMap
      ∘ₗ LinearMap.proj i
  have hψ : ∀ v i, ψ v i = ((degreeLTEquiv k (n i)).symm (v i) : k[X]) := fun v i => rfl
  let Φ := ((LinearMap.range (Matrix.toLin' K)).mkQ.restrictScalars k) ∘ₗ ψ
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hm : ψ v ∈ LinearMap.range (Matrix.toLin' K) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact hv
    obtain ⟨c, hc⟩ := hm
    rw [Matrix.toLin'_apply] at hc
    have c0 := hermiteNormalForm_eq_zero_of_degree_mulVec_lt r K h c (fun i => by
      rw [hc, hψ, hdeg]
      exact mem_degreeLT.1 ((degreeLTEquiv k (n i)).symm (v i)).2)
    rw [c0, Matrix.mulVec_zero] at hc
    funext i
    have := congrFun hc i
    rw [hψ] at this
    have e : (degreeLTEquiv k (n i)).symm (v i) = 0 := Subtype.ext this.symm
    simpa using e
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c, hc⟩ := hermiteNormalForm_exists_degree_sub_mulVec_lt r K h w
    refine ⟨fun i => degreeLTEquiv k (n i) ⟨w i - (K *ᵥ c) i, mem_degreeLT.2 (by rw [← hdeg]; exact hc i)⟩, ?_⟩
    show Submodule.Quotient.mk (ψ _) = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    have : ψ (fun i => degreeLTEquiv k (n i) ⟨w i - (K *ᵥ c) i,
        mem_degreeLT.2 (by rw [← hdeg]; exact hc i)⟩) = w - K *ᵥ c := by
      funext i
      rw [hψ, LinearEquiv.symm_apply_apply]
      rfl
    rw [this, sub_sub_cancel_left]
    exact Submodule.neg_mem _ ⟨c, rfl⟩
  let e := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_fin_fun]
  rw [hermiteNormalForm_det_eq_prod_diag h, Polynomial.natDegree_prod_of_monic _ _ fun i _ => (h i).1]

theorem exists_ne_zero_smul_mem_of_finite_quotient {r : ℕ} (L : Submodule k[X] (Fin r → k[X]))
    [Module.Finite k ((Fin r → k[X]) ⧸ L)] : ∃ d : k[X], d ≠ 0 ∧ ∀ v, d • v ∈ L := by
  have hex : ∀ i : Fin r, ∃ a : k[X], a ≠ 0 ∧ Pi.single i a ∈ L := by
    intro i
    let φ : k[X] →ₗ[k] (Fin r → k[X]) ⧸ L := (L.mkQ.restrictScalars k) ∘ₗ
      ((LinearMap.single k[X] (fun _ : Fin r => k[X]) i).restrictScalars k)
    by_contra hne
    push Not at hne
    have hi : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      by_contra ha0
      apply hne a ha0
      rw [← Submodule.Quotient.mk_eq_zero]
      exact ha
    have : Module.Finite k k[X] := Module.Finite.of_injective φ hi
    have := Module.Finite.finite_basis (Polynomial.basisMonomials k)
    exact not_finite ℕ
  choose a ha0 haL using hex
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.2 fun i _ => ha0 i, fun v => ?_⟩
  rw [← Finset.univ_sum_single v, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  have : (∏ j, a j) • (Pi.single i (v i) : Fin r → k[X]) = (v i * e) • Pi.single i (a i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, he]
      ring
    · simp [Pi.single_eq_of_ne hj]
  rw [this]
  exact Submodule.smul_mem _ _ (haL i)

end
