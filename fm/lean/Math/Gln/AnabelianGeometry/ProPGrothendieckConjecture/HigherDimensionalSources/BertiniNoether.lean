import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open MvPolynomial

def BN' : Prop :=
  ∀ (k k' : Type) [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] (σ : Type) [Finite σ]
    (f : MvPolynomial σ (Polynomial k)) (u : Polynomial k →+* k'), Function.Injective u →
    Irreducible (MvPolynomial.map u f) →
    {a : k | ¬ Irreducible (MvPolynomial.map (Polynomial.evalRingHom a) f)}.Finite

example : BN' ↔ BertiniNoether₂ :=
  ⟨fun h k k' σ _ _ _ _ _ u f => h k k' σ f u, fun h k k' _ _ _ _ σ _ f u => h k k' σ u f⟩

attribute [local instance] algebraMvPolynomial in
theorem exists_common_zero_of_C_not_mem {A F ι : Type} [CommRing A] [IsDomain A] [Field F] [IsAlgClosed F] [Finite ι]
    (u : A →+* F) (hu : Function.Injective u) (I : Ideal (MvPolynomial ι A))
    (hI : ∀ D : A, D ≠ 0 → C D ∉ I) : ∃ x : ι → F, ∀ p ∈ I, eval₂Hom u x p = 0 := by
  let K := FractionRing A
  let _ : Algebra K F := (IsFractionRing.lift hu : K →+* F).toAlgebra
  have hne : I.map (algebraMap (MvPolynomial ι A) (MvPolynomial ι K)) ≠ ⊤ := by
    rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint ((nonZeroDivisors A).map (C (σ := ι)))]
    rw [Set.disjoint_left]
    rintro _ ⟨D, hD, rfl⟩
    exact hI D (nonZeroDivisors.ne_zero hD)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal F hm
  refine ⟨x, fun p hp => ?_⟩
  have h := hle (Ideal.mem_map_of_mem _ hp) x rfl
  rw [algebraMap_def, aeval_def, eval₂_map] at h
  have e : (algebraMap K F).comp (algebraMap A K) = u := by
    ext a
    exact IsFractionRing.lift_algebraMap hu a
  rwa [e] at h

theorem irreducible_iff_totalDegree {F σ : Type} [Field F] (p : MvPolynomial σ F) : Irreducible p ↔
    p.totalDegree ≠ 0 ∧ ∀ g h : MvPolynomial σ F, g.totalDegree < p.totalDegree →
      h.totalDegree < p.totalDegree → g * h ≠ p := by
  have hun : ∀ g : MvPolynomial σ F, g ≠ 0 → (IsUnit g ↔ g.totalDegree = 0) := fun g hg => by
    refine ⟨fun h => (isUnit_iff_totalDegree_of_isReduced.1 h).2, fun h => ?_⟩
    rw [totalDegree_eq_zero_iff_eq_C] at h
    rw [h] at hg ⊢
    exact (IsUnit.mk0 _ (fun h0 => hg (by rw [h0, C_0]))).map C
  constructor
  · intro hp
    refine ⟨fun h => hp.not_isUnit ((hun p hp.ne_zero).2 h), ?_⟩
    rintro g h hg hh rfl
    have h0 := hp.ne_zero
    have g0 := left_ne_zero_of_mul h0
    have h0' := right_ne_zero_of_mul h0
    rw [totalDegree_mul_of_isDomain g0 h0'] at hg hh
    rcases hp.isUnit_or_isUnit rfl with h1 | h1
    · rw [hun _ g0] at h1; omega
    · rw [hun _ h0'] at h1; omega
  · rintro ⟨h1, h2⟩
    have h0 : p ≠ 0 := by rintro rfl; simp at h1
    refine ⟨fun h => h1 ((hun p h0).1 h), ?_⟩
    rintro g h rfl
    have g0 := left_ne_zero_of_mul h0
    have h0' := right_ne_zero_of_mul h0
    rw [hun _ g0, hun _ h0']
    by_contra hc
    have := totalDegree_mul_of_isDomain g0 h0'
    exact h2 g h (by omega) (by omega) rfl

theorem totalDegree_map_of_coeff_ne_zero {A F σ : Type} [CommRing A] [CommRing F] (v : A →+* F) (f : MvPolynomial σ A)
    (h : ∀ s ∈ f.support, v (f.coeff s) ≠ 0) : (f.map v).totalDegree = f.totalDegree := by
  have : (f.map v).support = f.support := by
    refine Finset.Subset.antisymm (support_map_subset _ _) fun s hs => ?_
    rw [mem_support_iff, coeff_map]
    exact h s hs
  simp only [totalDegree, this]

def polynomialOfSupportCoeffs {R σ : Type} [CommRing R] (S : Finset (σ →₀ ℕ)) (c : S → R) : MvPolynomial σ R :=
  ∑ s : S, monomial s.1 (c s)

theorem map_polynomialOfSupportCoeffs {R F σ : Type} [CommRing R] [CommRing F] (S : Finset (σ →₀ ℕ)) (c : S → R)
    (ψ : R →+* F) : (polynomialOfSupportCoeffs S c).map ψ = polynomialOfSupportCoeffs S fun s => ψ (c s) := by
  simp [polynomialOfSupportCoeffs, map_monomial]

theorem totalDegree_polynomialOfSupportCoeffs_lt {R σ : Type} [CommRing R] (S : Finset (σ →₀ ℕ)) (c : S → R) (d : ℕ) (hd : d ≠ 0)
    (hS : ∀ s ∈ S, s.degree < d) : (polynomialOfSupportCoeffs S c).totalDegree < d := by
  refine lt_of_le_of_lt (totalDegree_finsetSum_le (d := d - 1) fun s _ => ?_) (by omega)
  refine (totalDegree_monomial_le _ _).trans ?_
  have := hS s.1 s.2
  change s.1.degree ≤ _
  omega

theorem polynomialOfSupportCoeffs_coeff_eq {R σ : Type} [CommRing R] (S : Finset (σ →₀ ℕ)) (g : MvPolynomial σ R) (d : ℕ)
    (hS : ∀ s, s.degree < d → s ∈ S) (hg : g.totalDegree < d) :
    polynomialOfSupportCoeffs S (fun s => g.coeff s.1) = g := by
  rw [polynomialOfSupportCoeffs, Finset.sum_coe_sort S (fun s => monomial s (g.coeff s))]
  conv_rhs => rw [g.as_sum]
  symm
  refine Finset.sum_subset (fun s hs => hS s (lt_of_le_of_lt (le_totalDegree hs) hg)) fun s _ hs => ?_
  rw [notMem_support_iff.1 hs, monomial_zero]

theorem bn : BertiniNoether₂ := by
  intro k k' σ _ _ _ _ _ u f hu hf
  have hdu : (f.map u).totalDegree = f.totalDegree :=
    totalDegree_map_of_coeff_ne_zero u f fun s hs => (map_ne_zero_iff u hu).2 (mem_support_iff.1 hs)
  rw [irreducible_iff_totalDegree, hdu] at hf
  set d := f.totalDegree with hd
  let S := (Finsupp.finite_of_degree_lt (σ := σ) d).toFinset
  have hS : ∀ s, s ∈ S ↔ s.degree < d := fun s => by simp [S]
  let P : MvPolynomial σ (MvPolynomial (S ⊕ S) (Polynomial k)) :=
    polynomialOfSupportCoeffs S (fun s => X (Sum.inl s)) * polynomialOfSupportCoeffs S (fun s => X (Sum.inr s)) - f.map C
  let I : Ideal (MvPolynomial (S ⊕ S) (Polynomial k)) := Ideal.span (Set.range fun s => P.coeff s)
  have key : ∀ {F : Type} [CommRing F] (v : Polynomial k →+* F) (x : S ⊕ S → F),
      (∀ p ∈ I, eval₂Hom v x p = 0) ↔
        polynomialOfSupportCoeffs S (fun s => x (Sum.inl s)) * polynomialOfSupportCoeffs S (fun s => x (Sum.inr s)) = f.map v := by
    intro F _ v x
    have e : P.map (eval₂Hom v x) =
        polynomialOfSupportCoeffs S (fun s => x (Sum.inl s)) * polynomialOfSupportCoeffs S (fun s => x (Sum.inr s)) - f.map v := by
      have e2 : (eval₂Hom v x).comp C = v := by ext <;> simp
      simp only [P, map_sub, map_mul, map_polynomialOfSupportCoeffs, map_map, e2, eval₂Hom_X']
    rw [← sub_eq_zero, ← e]
    change I ≤ RingHom.ker (eval₂Hom v x) ↔ _
    rw [Ideal.span_le, Set.range_subset_iff, CompatibilityTheory.MvPolynomial.ext_iff]
    simp only [coeff_map, coeff_zero, SetLike.mem_coe, RingHom.mem_ker]
  have hD : ∃ D : Polynomial k, D ≠ 0 ∧ C D ∈ I := by
    by_contra hc
    obtain ⟨x, hx⟩ := exists_common_zero_of_C_not_mem u hu I fun D h0 hI => hc ⟨D, h0, hI⟩
    exact hf.2 _ _ (totalDegree_polynomialOfSupportCoeffs_lt S _ d hf.1 fun s => (hS s).1)
      (totalDegree_polynomialOfSupportCoeffs_lt S _ d hf.1 fun s => (hS s).1) ((key u x).1 hx)
  obtain ⟨D, hD0, hDI⟩ := hD
  have hE : D * ∏ s ∈ f.support, f.coeff s ≠ 0 :=
    mul_ne_zero hD0 (Finset.prod_ne_zero_iff.2 fun s hs => mem_support_iff.1 hs)
  refine (Polynomial.finite_setOfPred_isRoot hE).subset fun a ha => ?_
  by_contra hr
  have hr' : Polynomial.evalRingHom a (D * ∏ s ∈ f.support, f.coeff s) ≠ 0 := hr
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hr'
  refine ha ((irreducible_iff_totalDegree _).2 ?_)
  rw [totalDegree_map_of_coeff_ne_zero _ f hr'.2]
  refine ⟨hf.1, fun g h hg hh e => hr'.1 ?_⟩
  have := (key (Polynomial.evalRingHom a)
    (Sum.elim (fun s => g.coeff s.1) (fun s => h.coeff s.1))).2 (by
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [polynomialOfSupportCoeffs_coeff_eq S g d (fun s => (hS s).2) hg, polynomialOfSupportCoeffs_coeff_eq S h d (fun s => (hS s).2) hh, e]) _ hDI
  rwa [eval₂Hom_C] at this

theorem exists_injective_irreducible_map : ∃ (u : Polynomial ℂ →+* AlgebraicClosure (RatFunc ℂ))
    (f : MvPolynomial Unit (Polynomial ℂ)), Function.Injective u ∧ Irreducible (f.map u) :=
  ⟨(algebraMap (RatFunc ℂ) _).comp (algebraMap _ _), X (),
    (algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))).injective.comp
      (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)),
    by rw [map_X]; exact X_prime.irreducible⟩

end ProPGrothendieck.HigherDimensionalSources
