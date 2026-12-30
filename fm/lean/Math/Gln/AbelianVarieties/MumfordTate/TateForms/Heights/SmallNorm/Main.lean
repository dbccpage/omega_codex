import Mathlib
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallNorm.PolynomialLength
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallNorm.Nonvanishing

open NumberField
namespace MumfordTateTateForms.LU
theorem norm_small (K : Type) [Field K] [NumberField K] {B : Type} [Fintype B] (ω : Module.Basis B ℤ (𝓞 K)) (f : MvPolynomial Bool (𝓞 K)) (δ : ℕ)
    (hp : Prime (f.map (algebraMap _ K))) (h0 : 0 < δ) (hd : (f - .X true ^ δ).degreeOf true < δ) :
    ∃ C : ℕ, ∀ (n t : ℕ) (c : (Fin n × Fin δ) × B → ℤ), c ≠ 0 → (∀ z, |c z| ≤ 2 ^ t) → ∃ (P : Polynomial ℤ) (g h : MvPolynomial Bool (𝓞 K)),
      P ≠ 0 ∧ P.natDegree ≤ C * (n + 1) ∧ (∀ k, |P.coeff k| ≤ 2 ^ (C * (n + t + 1))) ∧
      (∑ z, c z • (.X false ^ (z.1.1 : ℕ) * .X true ^ (z.1.2 : ℕ) * .C (ω z.2))) * g + f * h = Polynomial.aeval (.X false) P := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hgood : ∀ u v : Fin δ × B, ∃ a : Fin δ × B → Polynomial ℤ,
      MonomialBasisElement ω u * MonomialBasisElement ω v - ∑ w, Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool (𝓞 K)) (a w) * MonomialBasisElement ω w ∈ Ideal.span {f} :=
    fun u v => isCongruentToBasisCombination_of_degreeOf_sub_lt ω f h0 hd _
  choose T hT using hgood
  obtain ⟨Dg, hDg⟩ : ∃ D : ℕ, ∀ u v w, (T u v w).natDegree ≤ D :=
    ⟨∑ x : (Fin δ × B) × (Fin δ × B) × (Fin δ × B), (T x.1 x.2.1 x.2.2).natDegree, fun u v w =>
      Finset.single_le_sum (f := fun x : (Fin δ × B) × (Fin δ × B) × (Fin δ × B) =>
        (T x.1 x.2.1 x.2.2).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (u, v, w))⟩
  obtain ⟨Mg, hMg⟩ : ∃ M : ℕ, ∀ u v w, IntPolynomialLength (T u v w) ≤ M :=
    ⟨∑ x : (Fin δ × B) × (Fin δ × B) × (Fin δ × B), IntPolynomialLength (T x.1 x.2.1 x.2.2), fun u v w =>
      Finset.single_le_sum (f := fun x : (Fin δ × B) × (Fin δ × B) × (Fin δ × B) =>
        IntPolynomialLength (T x.1 x.2.1 x.2.2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (u, v, w))⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Fin δ × B) := ⟨_, rfl⟩
  refine ⟨N.factorial + N * (N + Mg) + N * (Dg + 1) + N, ?_⟩
  intro n t c hc hcb
  have hg : (∑ z, c z • (MvPolynomial.X false ^ (z.1.1 : ℕ) * MvPolynomial.X true ^ (z.1.2 : ℕ) *
      MvPolynomial.C (ω z.2)) : MvPolynomial Bool (𝓞 K)) =
      ∑ z : (Fin n × Fin δ) × B, Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool (𝓞 K)) (Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ)) *
        MonomialBasisElement ω (z.1.2, z.2) :=
    Finset.sum_congr rfl fun z _ => monomial_term_eq_aeval_mul_monomialBasisElement ω (c z) _ z.1.2 z.2
  have hyp408 := sum_aeval_C_mul_X_pow_mul_element_ne_zero ω c hc
  rw [hg]
  obtain ⟨g0, hg0⟩ : ∃ g : MvPolynomial Bool (𝓞 K), g = ∑ z : (Fin n × Fin δ) × B,
      Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool (𝓞 K)) (Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ)) * MonomialBasisElement ω (z.1.2, z.2) := ⟨_, rfl⟩
  rw [← hg0]
  rw [← hg0] at hyp408
  let G : Matrix (Fin δ × B) (Fin δ × B) (Polynomial ℤ) := fun v w =>
    ∑ z : (Fin n × Fin δ) × B, Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ) * T (z.1.2, z.2) v w
  have hG : ∀ v, g0 * MonomialBasisElement ω v - ∑ w, Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool (𝓞 K)) (G v w) * MonomialBasisElement ω w ∈ Ideal.span {f} := by
    intro v
    have hB : ∑ w, Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool (𝓞 K)) (G v w) * MonomialBasisElement ω w =
        ∑ z : (Fin n × Fin δ) × B, Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool (𝓞 K)) (Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ)) *
          ∑ w, Polynomial.aeval (MvPolynomial.X false : MvPolynomial Bool (𝓞 K)) (T (z.1.2, z.2) v w) * MonomialBasisElement ω w := by
      simp only [G, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_)
      simp only [map_mul]; ring
    rw [hB, hg0, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun z _ => ?_
    rw [mul_assoc, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (hT _ _)
  have hmem := aeval_det_mem_span_pair h0 ω f g0 G hG
  have hP0 : G.det ≠ 0 := by
    intro hdet
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hdvd := dvd_mul_basisCombination_of_vecMul_eq_zero ω f g0 G hG z hz
    have hdvdK := map_dvd (MvPolynomial.map (algebraMap (𝓞 K) K)) hdvd
    rw [map_mul] at hdvdK
    have hmapne : ∀ q : MvPolynomial Bool (𝓞 K), q ≠ 0 →
        MvPolynomial.map (algebraMap (𝓞 K) K) q ≠ 0 := by
      intro q hq h
      exact hq (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
    rcases hp.dvd_or_dvd hdvdK with h | h
    · have hdeg := degreeOf_map_basisCombination_lt h0 (algebraMap (𝓞 K) K) ω
        (fun z : (Fin n × Fin δ) × B => Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ))
        (fun z => (z.1.2, z.2))
      beta_reduce at hdeg
      rw [← hg0] at hdeg
      exact not_dvd_of_degreeOf_true_lt _ _ (le_degreeOf_map_of_degreeOf_sub_X_pow_lt (algebraMap (𝓞 K) K) f hd) (hmapne _ hyp408) hdeg h
    · have hdeg := degreeOf_map_basisCombination_lt h0 (algebraMap (𝓞 K) K) ω z (fun v => v)
      beta_reduce at hdeg
      exact not_dvd_of_degreeOf_true_lt _ _ (le_degreeOf_map_of_degreeOf_sub_X_pow_lt (algebraMap (𝓞 K) K) f hd)
        (hmapne _ (basisCombination_ne_zero_of_ne_zero ω z hz0)) hdeg h
  have hZ : Fintype.card ((Fin n × Fin δ) × B) = n * N := by
    rw [hN]; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hent : ∀ v w, (G v w).natDegree ≤ n + Dg ∧ IntPolynomialLength (G v w) ≤ n * N * (2 ^ t * Mg) := by
    intro v w
    have := natDegree_and_length_sum_C_mul_X_pow_le c (fun z => (z.1.1 : ℕ)) (fun z => T (z.1.2, z.2) v w) n Dg Mg t
      (fun z => z.1.1.isLt) hcb (fun z => hDg _ _ _) (fun z => hMg _ _ _)
    rw [hZ] at this
    exact this
  have hdegP : G.det.natDegree ≤ N * (n + Dg) := by
    have := natDegree_det_le_card_mul G (n + Dg) (fun v w => (hent v w).1)
    rwa [← hN] at this
  have hl1P : IntPolynomialLength G.det ≤ N.factorial * (n * N * (2 ^ t * Mg)) ^ N := by
    have := intPolynomialLength_det_le G (n * N * (2 ^ t * Mg)) (fun v w => (hent v w).2)
    rwa [← hN] at this
  obtain ⟨ha1, ha2⟩ := factorial_mul_pow_le_two_pow_bound N Dg Mg n t (N.factorial + N * (N + Mg) + N * (Dg + 1) + N)
    (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  obtain ⟨a1, b1, hab⟩ := Ideal.mem_span_pair.mp hmem
  refine ⟨G.det, a1, b1, hP0, hdegP.trans ha1, fun k => ?_, ?_⟩
  · have h1 := (natAbs_coeff_le_intPolynomialLength G.det k).trans (hl1P.trans ha2)
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  · rw [← hab]; ring
end MumfordTateTateForms.LU
