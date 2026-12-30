import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.BoundedExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.Statement

noncomputable section

namespace PadicSections
namespace G
namespace LimitPlaneEquation

open B UltralimitFunctionField Polynomial

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

def limPoly (n : ℕ) (P : ∀ i, (k i)[X]) : (UP U k)[X] :=
  ∑ a ∈ Finset.range n, monomial a (mk U (fun i => (P i).coeff a))

theorem mk_sum {R : ℕ → Type} [∀ i, CommRing (R i)] {ι : Type} (s : Finset ι) (f : ι → ∀ i, R i) :
    mk U (∑ a ∈ s, f a) = ∑ a ∈ s, mk U (f a) := map_sum (Ideal.Quotient.mk _) f s

theorem mk_mul {R : ℕ → Type} [∀ i, CommRing (R i)] (a b : ∀ i, R i) :
    mk U (a * b) = mk U a * mk U b := map_mul (Ideal.Quotient.mk _) a b

theorem mk_pow {R : ℕ → Type} [∀ i, CommRing (R i)] (a : ∀ i, R i) (n : ℕ) :
    mk U (a ^ n) = mk U a ^ n := map_pow (Ideal.Quotient.mk _) a n

theorem alg_mk (c : ∀ i, k i) :
    algebraMap (UP U k) (UP U L) (mk U c) = mk U (fun i => algebraMap (k i) (L i) (c i)) := rfl

theorem aeval_lim (n : ℕ) (P : ∀ i, (k i)[X]) (hP : ∀ i, (P i).natDegree < n) (w : ∀ i, L i) :
    aeval (mk U w) (limPoly U n P) = mk U (fun i => aeval (w i) (P i)) := by
  have e1 : (fun i => aeval (w i) (P i)) =
      ∑ a ∈ Finset.range n, (fun i => algebraMap (k i) (L i) ((P i).coeff a) * w i ^ a) := by
    funext i
    rw [Finset.sum_apply, aeval_eq_sum_range' (hP i)]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def]
  rw [e1, mk_sum, limPoly, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, alg_mk, ← mk_pow, ← mk_mul]
  rfl

theorem coeff_lim (n : ℕ) (P : ∀ i, (k i)[X]) (j : ℕ) :
    (limPoly U n P).coeff j = if j < n then mk U (fun i => (P i).coeff j) else 0 := by
  simp [limPoly, coeff_monomial]

theorem lim_ne_zero (n : ℕ) (P : ∀ i, (k i)[X]) (hP : ∀ i, (P i).natDegree < n)
    (h0 : ∀ᶠ i in (U : Filter ℕ), P i ≠ 0) : limPoly U n P ≠ 0 := by
  intro h
  have hc : ∀ j ∈ Finset.range n, ∀ᶠ i in (U : Filter ℕ), (P i).coeff j = 0 := by
    intro j hj
    have := congrArg (fun q => q.coeff j) h
    simp only [coeff_lim, coeff_zero, if_pos (Finset.mem_range.1 hj)] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have hall := (Filter.eventually_all_finset (Finset.range n)).2 hc
  obtain ⟨i, hi0, hi⟩ := (h0.and hall).exists
  apply hi0
  ext j
  by_cases hj : j < n
  · simpa using hi j (Finset.mem_range.2 hj)
  · rw [coeff_zero]
    have := hP i
    exact coeff_eq_zero_of_natDegree_lt (by omega)


theorem natDeg_lt_of_mem {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {P : K[X]}
    (hP : P ∈ degreeLT K n) : P.natDegree < n := by
  by_cases h0 : P = 0
  · simp [h0, hn]
  · exact (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hP)

theorem transc {t : ∀ i, L i} (ht : ∀ i, Transcendental (k i) (t i)) :
    Transcendental (UP U k) (mk U t) := by
  rintro ⟨p, hp0, hp⟩
  obtain ⟨n, hn⟩ : ∃ n, n = p.natDegree + 1 := ⟨_, rfl⟩
  have hc : ∀ a, ∃ c : ∀ i, k i, mk U c = p.coeff a := fun a =>
    Ideal.Quotient.mk_surjective (p.coeff a)
  choose c hc using hc
  let P : ∀ i, (k i)[X] := fun i => ∑ a ∈ Finset.range n, monomial a (c a i)
  have hPc : ∀ i j, (P i).coeff j = if j < n then c j i else 0 := fun i j => by
    simp [P, coeff_monomial]
  have hPd : ∀ i, (P i).natDegree < n := fun i => by
    refine natDeg_lt_of_mem (by omega) (Submodule.sum_mem _ fun a ha => ?_)
    exact mem_degreeLT.2 ((degree_monomial_le a _).trans_lt
      (by exact_mod_cast Finset.mem_range.1 ha))
  have hlim : limPoly U n P = p := by
    ext j
    rw [coeff_lim]
    by_cases hj : j < n
    · rw [if_pos hj, ← hc j]
      congr 1
      funext i
      rw [hPc, if_pos hj]
    · rw [if_neg hj]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [← hlim, aeval_lim U n P hPd t] at hp
  have hz : ∀ᶠ i in (U : Filter ℕ), aeval (t i) (P i) = 0 := Ideal.Quotient.eq_zero_iff_mem.1 hp
  have hz2 : ∀ᶠ i in (U : Filter ℕ), c p.natDegree i = 0 := hz.mono fun i hi => by
    have h1 := (transcendental_iff.1 (ht i)) _ hi
    have h2 := hPc i p.natDegree
    rw [h1, coeff_zero, if_pos (by omega)] at h2
    exact h2.symm
  apply hp0
  apply leadingCoeff_eq_zero.1
  rw [leadingCoeff, ← hc]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hz2

theorem limitPolynomialStatement_holds : SpecialisationStatements.LimitPolynomialStatement := by
  intro U k L _ _ _ g m e t y hs hm ht hy hind
  have htr_i : ∀ i, Transcendental (k i) (t i) := fun i =>
    RiemannRochSpaceProducts₂.transc (hs i).2.1 (by rw [ht i]; exact hm)
  have htr := transc U htr_i
  refine ⟨htr, ?_⟩
  rintro x ⟨f, rfl, N, hN⟩
  have hex : ∀ i, ∃ P : (k i)[X], ∃ Q : Fin m → (k i)[X], P.natDegree ≤ N + m * e ∧
      (∀ b, (Q b).natDegree ≤ N + m * e) ∧ (functionDegree₂ (k i) (L i) (f i) ≤ N →
        P ≠ 0 ∧ aeval (t i) P * f i = ∑ b, aeval (t i) (Q b) * y i ^ (b : ℕ)) := by
    intro i
    by_cases h : functionDegree₂ (k i) (L i) (f i) ≤ N
    · obtain ⟨P, hP0, hPd, Q, hQd, hPQ⟩ :=
        PolynomialDegreeDimensionCount.count (hs i).1 (hs i).2.1 (hs i).2.2 hm (ht i) (hy i) (hind i) h
      exact ⟨P, Q, hPd, hQd, fun _ => ⟨hP0, hPQ⟩⟩
    · exact ⟨0, fun _ => 0, by simp, fun _ => by simp, fun h' => absurd h' h⟩
  choose P Q hPd hQd hPQ using hex
  have hPd' : ∀ i, (P i).natDegree < N + m * e + 1 := fun i => Nat.lt_succ_of_le (hPd i)
  have hQd' : ∀ b i, (Q i b).natDegree < N + m * e + 1 := fun b i => Nat.lt_succ_of_le (hQd i b)
  have hPl0 : limPoly U (N + m * e + 1) P ≠ 0 :=
    lim_ne_zero U _ P hPd' (hN.mono fun i hi => (hPQ i hi).1)
  have hrel : aeval (mk U t) (limPoly U (N + m * e + 1) P) * mk U f =
      ∑ b, aeval (mk U t) (limPoly U (N + m * e + 1) (fun i => Q i b)) * (mk U y) ^ (b : ℕ) := by
    rw [aeval_lim U _ P hPd' t, ← mk_mul]
    have e2 : ∑ b, aeval (mk U t) (limPoly U (N + m * e + 1) (fun i => Q i b)) * (mk U y) ^ (b : ℕ) =
        mk U (∑ b : Fin m, fun i => aeval (t i) (Q i b) * y i ^ (b : ℕ)) := by
      rw [mk_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [aeval_lim U _ (fun i => Q i b) (hQd' b) t, ← mk_pow, ← mk_mul]
      rfl
    rw [e2]
    refine Ideal.Quotient.eq.2 ?_
    show ∀ᶠ i in (U : Filter ℕ), _ = 0
    filter_upwards [hN] with i hi
    simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
    rw [(hPQ i hi).2, sub_self]
  have hne : aeval (mk U t) (limPoly U (N + m * e + 1) P) ≠ 0 := fun h =>
    hPl0 ((transcendental_iff.1 htr) _ h)
  have hx : mk U f = (∑ b, aeval (mk U t) (limPoly U (N + m * e + 1) (fun i => Q i b)) *
      (mk U y) ^ (b : ℕ)) / aeval (mk U t) (limPoly U (N + m * e + 1) P) := by
    rw [← hrel]
    field_simp
  rw [hx]
  set S := IntermediateField.adjoin (UP U k) ({mk U t, mk U y} : Set (UP U L))
  have hts : mk U t ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
  have hys : mk U y ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
  have hev : ∀ q : (UP U k)[X], aeval (mk U t) q ∈ S := fun q => by
    rw [aeval_eq_sum_range]
    exact S.sum_mem fun i _ => S.smul_mem (pow_mem hts i)
  exact S.div_mem (S.sum_mem fun b _ => S.mul_mem (hev _) (pow_mem hys _)) (hev _)

end LimitPlaneEquation
end G
end PadicSections
