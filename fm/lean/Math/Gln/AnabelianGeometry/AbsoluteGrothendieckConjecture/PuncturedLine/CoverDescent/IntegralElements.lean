import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open Polynomial
variable {K : Type} [Field K] {L : Type} [Field L]

theorem dn_hom [IsAlgClosed K] [Algebra K[X] L] (hinj : Function.Injective (algebraMap K[X] L)) (a : K) :
    ∃ φ : integralClosure K[X] L →+* K, ∀ q : K[X], φ (algebraMap K[X] _ q) = q.eval a := by
  have hm : (RingHom.ker (evalRingHom a)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, by simp⟩
  obtain ⟨Q, hQ, h⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure K[X] L)
    (RingHom.ker (evalRingHom a)) (by
      intro q hq
      have h1 : algebraMap K[X] L q = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hq)
      rw [hinj (h1.trans (map_zero _).symm)]
      exact zero_mem _)
  let g : K[X] →+* integralClosure K[X] L ⧸ Q := (Ideal.Quotient.mk Q).comp (algebraMap K[X] _)
  let f : K →+* integralClosure K[X] L ⧸ Q := g.comp C
  have hg : ∀ q : K[X], g q = f (q.eval a) := fun q => by
    have : q - C (q.eval a) ∈ Q.comap (algebraMap K[X] (integralClosure K[X] L)) := by
      rw [h, RingHom.mem_ker]; simp
    have h2 : g (q - C (q.eval a)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 this
    rw [map_sub] at h2
    exact sub_eq_zero.1 h2
  have hgf : g = f.comp (evalRingHom a) := RingHom.ext hg
  have hi : g.IsIntegral := RingHom.IsIntegral.trans _ _ (Algebra.IsIntegral.isIntegral (R := K[X]))
    (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [hgf] at hi
  have hb := IsAlgClosed.ringHom_bijective_of_isIntegral f (RingHom.IsIntegral.tower_top _ _ hi)
  let e := RingEquiv.ofBijective f hb
  refine ⟨(e.symm : _ →+* K).comp (Ideal.Quotient.mk Q), fun q => ?_⟩
  show e.symm (g q) = _
  rw [hg]
  exact e.symm_apply_apply _

theorem eq_zero_of_X_mul_integral_eq_C [IsAlgClosed K] (f : K[X] →+* L) (hf : Function.Injective f) (b : L) (hb : f.IsIntegralElem b)
    (c : K) (h : f X * b = f (C c)) : c = 0 := by
  letI := f.toAlgebra
  obtain ⟨φ, hφ⟩ := dn_hom (L := L) hf 0
  have h1 : algebraMap K[X] (integralClosure K[X] L) X * ⟨b, hb⟩ = algebraMap K[X] _ (C c) := Subtype.ext h
  have h2 := congrArg φ h1
  rw [map_mul, hφ, hφ] at h2
  simpa using h2.symm

theorem dn_tr (f : K[X] →+* L) (S : L →+* L) (σ : K[X] →+* K[X]) (h : ∀ q : K[X], S (f q) = f (σ q)) (z : L)
    (hz : f.IsIntegralElem z) : f.IsIntegralElem (S z) := by
  obtain ⟨p, hp, h0⟩ := hz
  refine ⟨p.map σ, hp.map σ, ?_⟩
  rw [eval₂_map, ← show S.comp f = f.comp σ from RingHom.ext h, ← hom_eval₂, h0, map_zero]

theorem dn_refl (i : K →+* L) (t : L) (ht : t ≠ 0) (q : K[X]) (N : ℕ) (h : q.natDegree ≤ N) :
    eval₂ i t q * t⁻¹ ^ N = eval₂RingHom i t⁻¹ (reflect N q) := by
  letI := invertibleOfNonzero ht
  rw [← eval₂_reflect_mul_pow i t N q h, invOf_eq_inv, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
  rfl

theorem dn_deg [IsAlgClosed K] (i : K →+* L) (t : L) (ht : t ≠ 0) (hf : Function.Injective (eval₂RingHom i t⁻¹))
    (q : K[X]) (M : ℕ) (h : (eval₂RingHom i t⁻¹).IsIntegralElem (eval₂ i t q * t⁻¹ ^ M)) : q.natDegree ≤ M := by
  by_contra hM
  obtain ⟨d, hd⟩ : ∃ d : ℕ, q.natDegree = M + d + 1 := ⟨q.natDegree - M - 1, by omega⟩
  have hq : q ≠ 0 := by rintro rfl; simp at hd
  have h1 := dn_refl i t ht q _ le_rfl
  have h2 : reflect q.natDegree q = X * divX (reverse q) + C q.leadingCoeff := by
    rw [← coeff_zero_reverse, X_mul_divX_add]; rfl
  have hX : eval₂RingHom i t⁻¹ X = t⁻¹ := by simp
  refine leadingCoeff_ne_zero.2 hq (eq_zero_of_X_mul_integral_eq_C _ hf
    (eval₂RingHom i t⁻¹ (X ^ d) * (eval₂ i t q * t⁻¹ ^ M) - eval₂RingHom i t⁻¹ (divX (reverse q))) ?_ _ ?_)
  · exact ((RingHom.isIntegralElem_map _).mul _ h).sub _ (RingHom.isIntegralElem_map _)
  · rw [h2, map_add, map_mul, hX, hd] at h1
    rw [map_pow, hX]
    linear_combination h1

theorem dn_exN (i : K →+* L) (t : L) (ht : t ≠ 0) (z : L) (hz : (eval₂RingHom i t).IsIntegralElem z) :
    ∃ N : ℕ, (eval₂RingHom i t⁻¹).IsIntegralElem (z * t⁻¹ ^ N) := by
  obtain ⟨p, hp, h0⟩ := hz
  let N := p.support.sup fun k => (p.coeff k).natDegree
  have hN : ∀ k : ℕ, (p.coeff k).natDegree ≤ N := fun k => by
    by_cases h : k ∈ p.support
    · exact Finset.le_sup (f := fun k => (p.coeff k).natDegree) h
    · rw [notMem_support_iff.1 h]; simp
  let P := (p.map (eval₂RingHom i t)).scaleRoots (t⁻¹ ^ N)
  have hP : P.Monic := (monic_scaleRoots_iff _).2 (hp.map _)
  have hl : P ∈ lifts (eval₂RingHom i t⁻¹) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, hp.natDegree_map, coeff_map, ← pow_mul]
    rcases lt_trichotomy k p.natDegree with h | h | h
    · exact ⟨_, (dn_refl i t ht (p.coeff k) _ ((hN k).trans (Nat.le_mul_of_pos_right _ (by omega)))).symm⟩
    · rw [h, hp.coeff_natDegree]; exact ⟨1, by simp⟩
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact ⟨0, by simp⟩
  obtain ⟨Q, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic hl hP
  refine ⟨N, Q, h2, ?_⟩
  rw [← eval_map, h1, mul_comm, scaleRoots_eval_mul, eval_map, h0, mul_zero]

end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
