import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial Classical
open scoped Matrix

theorem ord_pt {k σ : Type} [Field k] [IsAlgClosed k] [Finite σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hf : f ∉ P) : ∃ y : σ → k, (∀ p ∈ P, eval y p = 0) ∧ eval y f ≠ 0 := by
  by_contra H
  push Not at H
  apply hf
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) P, mem_vanishingIdeal_iff]
  intro y hy
  rw [mem_zeroLocus_iff] at hy
  simpa [aeval_eq_eval] using H y fun p hp => by simpa [aeval_eq_eval] using hy p hp

theorem ord_lift {K σ τ : Type} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ] (φ : σ → MvPolynomial τ K)
    (d : MvPolynomial τ K) (hd : d ≠ 0) : ∃ f : MvPolynomial σ K, aeval φ f ≠ 0 ∧ ∀ y : σ → K,
      (∀ p, aeval φ p = 0 → eval y p = 0) → eval y f ≠ 0 → ∃ g : τ → K, eval g d ≠ 0 ∧ ∀ i, eval g (φ i) = y i := by
  set ψ : MvPolynomial σ K →+* MvPolynomial τ K := (aeval φ).toRingHom with hψ
  have hft : ψ.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial σ K))
    have : ψ.comp (algebraMap K (MvPolynomial σ K)) = algebraMap K _ := by ext; simp [hψ]
    rw [this]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hfp : ψ.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp hft
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_comap_image hfp (PrimeSpectrum.isConstructible_basicOpen (f := d)))
  have h0 : PrimeSpectrum.comap ψ ⟨⊥, Ideal.isPrime_bot⟩ ∈ S.toSet := by
    rw [hS]; exact ⟨_, by simpa using hd, rfl⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at h0
  obtain ⟨B, hB, h1, h2⟩ := h0
  refine ⟨B.f, by simpa [hψ] using h2, fun y hy hf => ?_⟩
  have h3 : (⟨RingHom.ker (eval y), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ S.toSet := by
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
    refine ⟨B, hB, ?_, by simpa using hf⟩
    intro p hp
    exact hy p (by simpa [hψ] using h1 hp)
  rw [hS] at h3
  obtain ⟨q, hq, hq2⟩ := h3
  haveI := q.2
  obtain ⟨g, hg, hg2⟩ := ord_pt q.asIdeal d (by simpa using hq)
  refine ⟨g, hg2, fun i => ?_⟩
  have : X i - MvPolynomial.C (y i) ∈ (PrimeSpectrum.comap ψ q).asIdeal := by
    rw [hq2]; simp [RingHom.mem_ker]
  have := hg _ this
  simpa [hψ, sub_eq_zero] using this

section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]
def mapCoeffLinear (l : K →ₗ[k] k) (f : MvPolynomial σ K) : MvPolynomial σ k := ∑ d ∈ f.support, monomial d (l (f.coeff d))

theorem coeff_mapCoeffLinear (l : K →ₗ[k] k) (f : MvPolynomial σ K) (d) : (mapCoeffLinear l f).coeff d = l (f.coeff d) := by
  simp only [mapCoeffLinear, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp h, map_zero]

theorem eval_mapCoeffLinear (l : K →ₗ[k] k) (f : MvPolynomial σ K) (y : σ → k) :
    eval y (mapCoeffLinear l f) = l (eval (algebraMap k K ∘ y) f) := by
  rw [mapCoeffLinear, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm]
  simp [Finsupp.prod]

theorem mem_of_forall_map_mapCoeffLinear_mem (P : Ideal (MvPolynomial σ K)) (f : MvPolynomial σ K)
    (h : ∀ l : K →ₗ[k] k, map (algebraMap k K) (mapCoeffLinear l f) ∈ P) : f ∈ P := by
  let b := Module.Basis.ofVectorSpace k K
  let S := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have : f = ∑ i ∈ S, MvPolynomial.C (b i) * map (algebraMap k K) (mapCoeffLinear (b.coord i) f) := by
    ext d
    simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_mapCoeffLinear, Module.Basis.coord_apply]
    by_cases hd : d ∈ f.support
    · conv_lhs => rw [← b.linearCombination_repr (f.coeff d), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (s := S) (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
      simp [Algebra.smul_def, mul_comm]
    · simp [notMem_support_iff.mp hd]
  rw [this]
  exact P.sum_mem fun i _ => P.mul_mem_left _ (h _)

theorem exists_subfield_point_eval_ne_zero [IsAlgClosed k] [Finite σ] (P : Ideal (MvPolynomial σ K)) [P.IsPrime] (f : MvPolynomial σ K) (hf : f ∉ P) :
    ∃ y : σ → k, (∀ p, map (algebraMap k K) p ∈ P → eval y p = 0) ∧ eval (algebraMap k K ∘ y) f ≠ 0 := by
  by_contra H
  push Not at H
  refine hf (mem_of_forall_map_mapCoeffLinear_mem (k := k) P f fun l => ?_)
  by_contra h
  obtain ⟨y, hy, hy2⟩ := ord_pt (P.comap (map (algebraMap k K))) (mapCoeffLinear l f) h
  exact hy2 (by rw [eval_mapCoeffLinear, H y hy, map_zero])

theorem eval_algebraMap_comp_map (p : MvPolynomial σ k) (y : σ → k) :
    eval (algebraMap k K ∘ y) (map (algebraMap k K) p) = algebraMap k K (eval y p) := by
  rw [eval_map, ← eval₂_comp]

theorem ord_grid [CharZero k] [Finite σ] (f : MvPolynomial σ K) (R : ℕ) (hR : f.totalDegree ≤ R)
    (h : ∀ μ : σ → Fin (R + 1), eval (fun i => ((μ i : ℕ) : K)) f ∈ (algebraMap k K).range) :
    ∃ p, f = map (algebraMap k K) p := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨l, hl⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  refine ⟨mapCoeffLinear l f, sub_eq_zero.mp ?_⟩
  apply eq_zero_of_eval_zero_at_prod_finset _ fun _ => (Finset.range (R + 1)).image (Nat.cast : ℕ → K)
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    refine (degreeOf_le_totalDegree _ _).trans (le_trans (totalDegree_le_of_support_subset ?_) hR)
    intro d hd
    by_contra h
    simp [coeff_map, coeff_mapCoeffLinear, notMem_support_iff.mp h] at hd
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy
    choose n hn hn2 using hy
    obtain ⟨c, hc⟩ := h fun i => ⟨n i, hn i⟩
    have e : y = algebraMap k K ∘ fun i => (n i : k) := by ext i; simp [hn2]
    have e2 : (fun i => ((n i : ℕ) : K)) = y := funext hn2
    simp only [e2] at hc
    rw [map_sub, ← hc, e, eval_algebraMap_comp_map, eval_mapCoeffLinear, ← e, ← hc]
    have := LinearMap.congr_fun hl c
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_apply] at this
    rw [this, sub_self]

theorem ord_rad [IsAlgClosed k] [Finite σ] (p : MvPolynomial (σ ⊕ σ) k) (c : σ → K)
    (hr : ∀ w : σ → K, (∀ a b, eval (Sum.elim (a + w) b) (map (algebraMap k K) p) = eval (Sum.elim a b) (map (algebraMap k K) p)) → w = 0)
    (h : ∀ a b : σ → k, eval (Sum.elim (algebraMap k K ∘ a + c) (algebraMap k K ∘ b)) (map (algebraMap k K) p) ∈ (algebraMap k K).range) :
    ∃ c0 : σ → k, c = algebraMap k K ∘ c0 := by
  haveI := RingHom.ker_isPrime (eval₂Hom (algebraMap k K) c)
  obtain ⟨c0, h0, -⟩ := ord_pt (RingHom.ker (eval₂Hom (algebraMap k K) c)) 1 (by simp [RingHom.mem_ker])
  let T : (σ → K) → MvPolynomial (σ ⊕ σ) K := fun w => bind₁ (fun i => X i + MvPolynomial.C (Sum.elim w 0 i)) (map (algebraMap k K) p)
  have hT : ∀ w a b, eval (Sum.elim a b) (T w) = eval (Sum.elim (a + w) b) (map (algebraMap k K) p) := by
    intro w a b
    rw [← aeval_eq_eval, aeval_bind₁, aeval_eq_eval]
    congr 2
    ext (i | i) <;> simp
  have e : T c = T (algebraMap k K ∘ c0) := by
    refine funext_set (fun _ => Set.range (algebraMap k K)) (fun _ => Set.infinite_range_of_injective (algebraMap k K).injective) fun y hy => ?_
    choose z hz using fun i => hy i trivial
    have : y = Sum.elim (algebraMap k K ∘ z ∘ Sum.inl) (algebraMap k K ∘ z ∘ Sum.inr) := by
      ext (i | i) <;> simp [hz]
    rw [this, hT, hT]
    obtain ⟨v, hv⟩ := h (z ∘ Sum.inl) (z ∘ Sum.inr)
    have h1 := h0 (bind₁ (Sum.elim (fun i => MvPolynomial.C (z (.inl i)) + X i) fun i => MvPolynomial.C (z (.inr i))) p - MvPolynomial.C v) (by
      rw [RingHom.mem_ker, map_sub, eval₂Hom_bind₁, eval₂Hom_C, hv, eval_map, sub_eq_zero, coe_eval₂Hom]
      congr 1
      ext (i | i) <;> simp)
    rw [map_sub, eval_C, sub_eq_zero, ← aeval_eq_eval, aeval_bind₁, aeval_eq_eval] at h1
    rw [← hv, ← h1, ← eval_algebraMap_comp_map]
    congr 2
    ext (i | i) <;> simp
  refine ⟨c0, sub_eq_zero.mp (hr _ fun a b => ?_)⟩
  have := hT c (a - algebraMap k K ∘ c0) b
  rw [e, hT, sub_add_cancel] at this
  rw [this]
  congr 3
  ring
end
end ProPGrothendieck.SurfaceActionLimitTower.C
