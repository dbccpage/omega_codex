import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem irreducible_X_pow_sub_C_of_prime_of_not_pow {K : Type} [Field K] {l : ℕ} (hl : l.Prime) {a : K}
    (h : ¬ ∃ c : K, c ^ l = a) : Irreducible (X ^ l - C a) :=
  X_pow_sub_C_irreducible_of_prime hl fun b hb => h ⟨b, hb⟩

theorem coeff_eq_zero_of_sum_root_pow_eq_zero {K L : Type} [Field K] [Field L] (φ : K →+* L) {l : ℕ} {a : K} {t : L}
    (hirr : Irreducible (X ^ l - C a)) (ht : t ^ l = φ a) (c : Fin l → K)
    (h : ∑ i, φ (c i) * t ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  classical
  set p : K[X] := ∑ i : Fin l, C (c i) * X ^ (i : ℕ) with hp
  have hev : p.eval₂ φ t = 0 := by
    rw [hp, eval₂_finsetSum]
    simpa using h
  have hcoeff : ∀ i : Fin l, p.coeff i = c i := by
    intro i
    rw [hp, finsetSum_coeff]
    simp [Fin.val_inj]
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  have hp0 : p ≠ 0 := fun h0 => hi (by rw [← hcoeff i, h0, coeff_zero])
  have hdeg : p.degree < l := degree_sum_fin_lt c
  have hnd : ¬ (X ^ l - C a) ∣ p := by
    intro hd
    have h1 := natDegree_le_of_dvd hd hp0
    rw [natDegree_X_pow_sub_C] at h1
    have h2 := (natDegree_lt_iff_degree_lt hp0).2 hdeg
    omega
  obtain ⟨u, w, huw⟩ := (hirr.coprime_iff_not_dvd).2 hnd
  have hq : (X ^ l - C a).eval₂ φ t = 0 := by simp [ht]
  have := congrArg (eval₂ φ t) huw
  rw [eval₂_add, eval₂_mul, eval₂_mul, hq, hev, eval₂_one] at this
  simp at this

end G
end PadicSections

namespace PadicSections
namespace G

open Polynomial

theorem isIntegral_of_pow_eq_algebraMap {F F' : Type} [Field F] [Field F'] [Algebra F F'] {l : ℕ} (hl : 0 < l)
    {f : F} {y : F'} (hy : y ^ l = algebraMap F F' f) : IsIntegral F y :=
  ⟨X ^ l - C f, monic_X_pow_sub_C f hl.ne', by simp [hy]⟩

theorem exists_eq_sum_mul_root_pow {F F' : Type} [Field F] [Field F'] [Algebra F F'] {l : ℕ} (hl : 0 < l)
    {f : F} {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hyF : IntermediateField.adjoin F ({y} : Set F') = ⊤) (z : F') :
    ∃ a : Fin l → F, z = ∑ i, algebraMap F F' (a i) * y ^ (i : ℕ) := by
  have hint := isIntegral_of_pow_eq_algebraMap hl hy
  have hz : z ∈ Algebra.adjoin F ({y} : Set F') := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hyF]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have hm : (X ^ l - C f).Monic := monic_X_pow_sub_C f hl.ne'
  have hroot : aeval y (X ^ l - C f) = 0 := by simp [hy]
  have e1 : aeval y p = aeval y (p %ₘ (X ^ l - C f)) := by
    conv_lhs => rw [← modByMonic_add_div p (X ^ l - C f)]
    simp [hroot]
  have hdeg : (p %ₘ (X ^ l - C f)).degree < l := by
    have := degree_modByMonic_lt p hm
    rwa [degree_X_pow_sub_C hl] at this
  refine ⟨fun i => (p %ₘ (X ^ l - C f)).coeff i, ?_⟩
  show aeval y p = _
  rw [e1]
  have hnd : (p %ₘ (X ^ l - C f)).natDegree < l := by
    by_cases h0 : p %ₘ (X ^ l - C f) = 0
    · rw [h0, natDegree_zero]; exact hl
    · exact (natDegree_lt_iff_degree_lt h0).2 hdeg
  rw [aeval_eq_sum_range' hnd, ← Fin.sum_univ_eq_sum_range]
  simp only [Algebra.smul_def]

end G
end PadicSections

namespace PadicSections
namespace G

open Polynomial

theorem kummerExtensionDegree_holds : KummerExtensionDegree := by
  intro K L _ _ _ l a y hl hna hy hyF
  have hint := isIntegral_of_pow_eq_algebraMap hl.pos hy
  have hirr := irreducible_X_pow_sub_C_of_prime_of_not_pow hl hna
  have hmin : X ^ l - C a = minpoly K y :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hy]) (monic_X_pow_sub_C a hl.ne_zero)
  have h := IntermediateField.adjoin.finrank hint
  rw [hyF, IntermediateField.finrank_top', ← hmin, natDegree_X_pow_sub_C] at h
  exact ⟨Module.finite_of_finrank_pos (by rw [h]; exact hl.pos), h⟩

end G
end PadicSections
