import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.TranscendenceDegree
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open Polynomial

noncomputable section

theorem nonempty_algHom_of_finiteType_isAlgClosed {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Nontrivial A] [Algebra K A]
    [Algebra.FiniteType K A] : Nonempty (A →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩

theorem linear_relation_specialization {K A Ω : Type} [Field K] [CommRing A] [Field Ω] [Algebra K A] [Algebra K Ω] (j : A →ₐ[K] Ω)
    (φ : A →ₐ[K] K) (F : IntermediateField K Ω) {τ : Ω} (hτ : τ ∈ F)
    (hinj : Function.Injective (eval₂RingHom j.toRingHom τ))
    (hrel : ∀ u ∈ F, u ≠ 0 → ∃ r : Polynomial (Polynomial K), r.coeff 0 ≠ 0 ∧ r.eval₂ (aeval τ).toRingHom u = 0)
    {ι : Type} [Fintype ι] (v : ι → Ω) (hv : ∀ i, v i ∈ F) (c : ι → A) (hc : ∑ i, j (c i) * v i = 0) :
    ∑ i, algebraMap K Ω (φ (c i)) * v i = 0 := by
  classical
  letI : Algebra (Polynomial A) Ω := (eval₂RingHom j.toRingHom τ).toAlgebra
  have halg : ∀ q, algebraMap (Polynomial A) Ω q = eval₂ j.toRingHom τ q := fun _ => rfl
  let e : Polynomial K →+* Polynomial A := mapRingHom (algebraMap K A)
  have he : (algebraMap (Polynomial A) Ω).comp e = (aeval τ).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp [e, halg]
  have hφe : ∀ q, mapRingHom φ.toRingHom (e q) = q := by
    intro q
    have : φ.toRingHom.comp (algebraMap K A) = RingHom.id K := RingHom.ext fun a => φ.commutes a
    simp only [e, coe_mapRingHom, Polynomial.map_map, this, Polynomial.map_id]
  have hint : ∀ i, ∃ s : Polynomial K, s ≠ 0 ∧ IsIntegral (Polynomial A) (aeval τ s * v i) := by
    intro i
    by_cases h0 : v i = 0
    · exact ⟨1, one_ne_zero, by rw [h0, mul_zero]; exact isIntegral_zero⟩
    obtain ⟨r, hr0, hr⟩ := hrel _ (hv i) h0
    letI : Algebra (Polynomial K) Ω := (aeval τ).toRingHom.toAlgebra
    have h1 : IsIntegral (Polynomial K) (r.leadingCoeff • v i) := isIntegral_leadingCoeff_smul r (v i) hr
    refine ⟨r.leadingCoeff, leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hr0), ?_⟩
    obtain ⟨g, hg, hg0⟩ := h1
    refine ⟨g.map e, hg.map e, ?_⟩
    rw [eval₂_map, he]; exact hg0
  choose s hs0 hs using hint
  have hsI : ∀ q : Polynomial K, IsIntegral (Polynomial A) (aeval τ q) := fun q => by
    have : aeval τ q = algebraMap (Polynomial A) Ω (e q) := (RingHom.congr_fun he q).symm
    rw [this]; exact isIntegral_algebraMap
  set σ : Ω := aeval τ (∏ i, s i) with hσ
  have hσ0 : σ ≠ 0 := by
    intro h
    have h1 : algebraMap (Polynomial A) Ω (e (∏ i, s i)) = 0 := (RingHom.congr_fun he _).trans h
    have h2 : e (∏ i, s i) = 0 := hinj (h1.trans (map_zero _).symm)
    have h3 := hφe (∏ i, s i)
    rw [h2, map_zero] at h3
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hs0 i) h3.symm
  have hσF : σ ∈ F := by
    have : Algebra.adjoin K {τ} ≤ F.toSubalgebra := Algebra.adjoin_le (by simpa using hτ)
    exact this (aeval_mem_adjoin_singleton K τ)
  have hvI : ∀ i, IsIntegral (Polynomial A) (σ * v i) := by
    intro i
    rw [hσ, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc]
    exact (hsI _).mul (hs i)
  let T := integralClosure (Polynomial A) Ω
  let V : ι → T := fun i => ⟨σ * v i, hvI i⟩
  have hp : (RingHom.ker (mapRingHom φ.toRingHom)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := T)
    (RingHom.ker (mapRingHom φ.toRingHom)) (by
      intro q hq
      have h1 : algebraMap (Polynomial A) Ω q = 0 := congrArg Subtype.val hq
      rw [hinj (h1.trans (map_zero _).symm)]; exact zero_mem _)
  let W : T := ∑ i, algebraMap (Polynomial A) T (C (algebraMap K A (φ (c i)))) * V i
  have hWv : (W : Ω) = σ * ∑ i, algebraMap K Ω (φ (c i)) * v i := by
    simp only [W, V, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((algebraMap (Polynomial A) T (C (algebraMap K A (φ (c i)))) : T) : Ω) = algebraMap K Ω (φ (c i)) := by
      change algebraMap (Polynomial A) Ω _ = _
      rw [halg, eval₂_C]; exact j.commutes _
    rw [this]; ring
  have hWQ : W ∈ Q := by
    have h0 : (∑ i, algebraMap (Polynomial A) T (C (c i)) * V i) = 0 := by
      apply Subtype.ext
      simp only [V, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ZeroMemClass.coe_zero]
      rw [← mul_zero σ, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((algebraMap (Polynomial A) T (C (c i)) : T) : Ω) = j (c i) := by
        change algebraMap (Polynomial A) Ω _ = _
        rw [halg, eval₂_C]; rfl
      rw [this]; ring
    rw [← sub_zero W, ← h0, ← Finset.sum_sub_distrib]
    refine Q.sum_mem fun i _ => ?_
    rw [← sub_mul, ← map_sub]
    refine Q.mul_mem_right _ ?_
    rw [← Ideal.mem_comap, hQc, RingHom.mem_ker]
    simp
  by_contra hne
  have hW0 : (W : Ω) ≠ 0 := by rw [hWv]; exact mul_ne_zero hσ0 hne
  have hWF : (W : Ω) ∈ F := by
    rw [hWv]; exact mul_mem hσF (sum_mem fun i _ => mul_mem (F.algebraMap_mem _) (hv i))
  obtain ⟨r, hr0, hr⟩ := hrel _ hWF hW0
  have h1 : r.eval₂ ((algebraMap (Polynomial A) T).comp e) W = 0 := by
    apply Subtype.ext
    have := hom_eval₂ r ((algebraMap (Polynomial A) T).comp e) T.val.toRingHom W
    refine this.trans (Eq.trans ?_ hr)
    rw [← he]; rfl
  have h2 := congrArg (Ideal.Quotient.mk Q) h1
  erw [hom_eval₂, Ideal.Quotient.eq_zero_iff_mem.mpr hWQ, eval₂_at_zero, map_zero (F := _ →+* _), RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem, RingHom.comp_apply, ← Ideal.mem_comap, hQc, RingHom.mem_ker, hφe] at h2
  exact hr0 h2

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
