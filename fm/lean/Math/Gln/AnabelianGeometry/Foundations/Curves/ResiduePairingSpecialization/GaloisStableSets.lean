import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.PrescribedVanishing
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Congruences

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem coeff_prod_X_sub_C_mem_subring {Ω : Type} [Field Ω] (R : Subring Ω) (A : Finset Ω)
    (hA : ∀ a ∈ A, a ∈ R) : ∀ i, (∏ a ∈ A, (X - C a)).coeff i ∈ R := by
  induction A using Finset.induction_on with
  | empty => intro i; simp only [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert b A hb ih =>
    intro i
    rw [Finset.prod_insert hb, mul_comm]
    have ih' := ih (fun a ha => hA a (Finset.mem_insert_of_mem ha))
    have hbR := hA b (Finset.mem_insert_self b A)
    cases i with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
      exact R.mul_mem (ih' 0) (R.neg_mem hbR)
    | succ n =>
      rw [coeff_mul_X_sub_C]
      exact R.sub_mem (ih' n) (R.mul_mem (ih' (n + 1)) hbR)

theorem exists_finset_integral_iff_of_galoisStable (hC0 : C0) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (E : IntermediateField K Ω) (A : Finset Ω)
    (hAalg : ∀ a ∈ A, IsAlgebraic E a)
    (hAσ : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ E, σ c = c) → ∀ a ∈ A, σ a ∈ A) :
    ∃ S : Finset Ω, (∀ b ∈ S, b ∈ E) ∧
      ∀ w : ValuationSubring Ω, ((∀ a ∈ A, a ∈ w) ↔ ∀ b ∈ S, b ∈ w) := by
  have := Fact.mk hp
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have : ExpChar E p := ExpChar.prime hp
  set Q : Polynomial Ω := ∏ a ∈ A, (X - C a) with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ E, σ c = c) → ∀ i, σ (Q.coeff i) = Q.coeff i := by
    intro σ hσ i
    have himg : A.image σ = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact hAσ σ hσ a ha
      · rw [Finset.card_image_of_injective _ σ.injective]
    have hmap : Q.map (σ : Ω →+* Ω) = Q := by
      rw [hQ, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      conv_rhs => rw [← himg]
      rw [Finset.prod_image (fun x _ y _ h => σ.injective h)]
      rfl
    have := congrArg (fun q => q.coeff i) hmap
    simpa [coeff_map] using this
  have halg : ∀ i, IsAlgebraic E (Q.coeff i) := by
    intro i
    have h := coeff_prod_X_sub_C_mem_subring (integralClosure E Ω).toSubring A
      (fun a ha => (hAalg a ha).isIntegral) i
    exact (show IsIntegral E (Q.coeff i) from h).isAlgebraic
  have hpow : ∀ i, ∃ n : ℕ, Q.coeff i ^ (p ^ n) ∈ E := by
    intro i
    set c := Q.coeff i
    have hci : IsIntegral E c := (halg i).isIntegral
    obtain ⟨n, g, hg, hge⟩ := exists_separable_of_irreducible p (minpoly.irreducible hci) hp.ne_zero
    refine ⟨n, ?_⟩
    have hroot : aeval (c ^ (p ^ n)) g = 0 := by
      have h0 := minpoly.aeval E c
      rw [← hge, expand_aeval] at h0
      exact h0
    have hsep : IsSeparable E (c ^ (p ^ n)) :=
      Polynomial.Separable.of_dvd hg (minpoly.dvd E _ hroot)
    refine (hC0 p K k Ω hp hU).2.2.2 E _ (fun σ hσ => ?_) hsep
    rw [map_pow, hfix σ hσ i]
  choose n hn using hpow
  refine ⟨(Finset.range (A.card + 1)).image (fun i => Q.coeff i ^ (p ^ n i)), ?_, ?_⟩
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact hn i
  intro w
  constructor
  · intro hA b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact pow_mem (coeff_prod_X_sub_C_mem_subring w.toSubring A hA i) _
  · intro hS a ha
    have hc : ∀ i, Q.coeff i ∈ w := by
      intro i
      by_cases hi : i ≤ A.card
      · have h1 := hS _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
        apply (ValuationSubring.valuation_le_one_iff _ _).1
        have h2 := (ValuationSubring.valuation_le_one_iff _ _).2 h1
        rw [map_pow] at h2
        exact (pow_le_one_iff_of_nonneg zero_le (pow_ne_zero _ hp.ne_zero)).1 h2
      · have hdeg : Q.natDegree = A.card := by
          rw [hQ, natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
          simp
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        exact zero_mem _
    refine RootReductionIntegrality.root_mem w Q hQm hc ?_
    rw [hQ, eval_prod]
    exact Finset.prod_eq_zero ha (by simp)

end PadicSections.G.Mv
