import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ConjugateSymmetricCoefficients

variable {E : Type} [CommRing E] (S : Subring E) (J : E → Prop)

theorem prod_mem (_hJ0 : J 0) (hJmul : ∀ a ∈ S, ∀ b, J b → J (a * b)) :
    ∀ t : Multiset E, (∀ r ∈ t, r ∈ S ∧ J r) → t.prod ∈ S ∧ (t ≠ 0 → J t.prod) := by
  intro t
  induction t using Multiset.induction_on with
  | empty => intro _; exact ⟨by simpa using S.one_mem, fun h => absurd rfl h⟩
  | cons r t ih =>
    intro h
    have hr := h r (Multiset.mem_cons_self r t)
    have ht := ih fun r' hr' => h r' (Multiset.mem_cons_of_mem hr')
    rw [Multiset.prod_cons]
    refine ⟨S.mul_mem hr.1 ht.1, fun _ => ?_⟩
    rw [mul_comm]
    exact hJmul _ ht.1 _ hr.2

theorem esymm_mem (hJ0 : J 0) (hJadd : ∀ a b, J a → J b → J (a + b))
    (hJmul : ∀ a ∈ S, ∀ b, J b → J (a * b)) (s : Multiset E) (hs : ∀ r ∈ s, r ∈ S ∧ J r) (n : ℕ) :
    s.esymm n ∈ S ∧ (1 ≤ n → J (s.esymm n)) := by
  unfold Multiset.esymm
  have key : ∀ t ∈ (s.powersetCard n).map Multiset.prod, t ∈ S ∧ (1 ≤ n → J t) := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := Multiset.mem_map.1 ht
    obtain ⟨hle, hcard⟩ := Multiset.mem_powersetCard.1 ht'
    have := prod_mem S J hJ0 hJmul t' fun r hr => hs r (Multiset.mem_of_le hle hr)
    refine ⟨this.1, fun hn => this.2 ?_⟩
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  generalize (s.powersetCard n).map Multiset.prod = m at key
  induction m using Multiset.induction_on with
  | empty => exact ⟨by simpa using S.zero_mem, fun _ => by simpa using hJ0⟩
  | cons r m ih =>
    have h1 := key r (Multiset.mem_cons_self r m)
    have h2 := ih fun t ht => key t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.sum_cons]
    exact ⟨S.add_mem h1.1 h2.1, fun hn => hJadd _ _ (h1.2 hn) (h2.2 hn)⟩

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Normal F K]

theorem coeff_mem (S : Subring K) (J : K → Prop) (hJ0 : J 0) (hJadd : ∀ a b, J a → J b → J (a + b))
    (hJmul : ∀ a ∈ S, ∀ b, J b → J (a * b)) (x : K) (hS : ∀ σ : K ≃ₐ[F] K, σ x ∈ S)
    (hJ : ∀ σ : K ≃ₐ[F] K, J (σ x)) (j : ℕ) :
    algebraMap F K ((minpoly F x).coeff j) ∈ S ∧
      (j < (minpoly F x).natDegree → J (algebraMap F K ((minpoly F x).coeff j))) := by
  set f := (minpoly F x).map (algebraMap F K) with hf
  have hsp : Polynomial.Splits f := Normal.splits inferInstance x
  have hint : IsIntegral F x := Normal.isIntegral inferInstance x
  have hmon : f.Monic := (minpoly.monic hint).map _
  have hroots : ∀ r ∈ f.roots, r ∈ S ∧ J r := by
    intro r hr
    have hr0 : Polynomial.aeval r (minpoly F x) = 0 := by
      have := (Polynomial.mem_roots (hmon.ne_zero)).1 hr
      rw [Polynomial.IsRoot, hf, Polynomial.eval_map] at this
      rw [Polynomial.aeval_def]
      exact this
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (hint.isAlgebraic) hr0
    rw [← hσ]
    exact ⟨hS σ, hJ σ⟩
  have hcoef : algebraMap F K ((minpoly F x).coeff j) = f.coeff j := by
    rw [hf, Polynomial.coeff_map]
  have hdeg : f.natDegree = (minpoly F x).natDegree := by
    rw [hf, Polynomial.natDegree_map]
  have hcard : Multiset.card f.roots = f.natDegree := hsp.natDegree_eq_card_roots.symm
  rw [hcoef]
  by_cases hj : j ≤ Multiset.card f.roots
  · have e := hsp.eq_prod_roots_of_monic hmon
    rw [e, Multiset.prod_X_sub_C_coeff _ hj]
    have hes := esymm_mem S J hJ0 hJadd hJmul f.roots hroots (Multiset.card f.roots - j)
    have hneg : ((-1 : K) ^ (Multiset.card f.roots - j)) ∈ S := S.pow_mem (S.neg_mem S.one_mem) _
    refine ⟨S.mul_mem hneg hes.1, fun hjd => hJmul _ hneg _ (hes.2 ?_)⟩
    rw [hcard, hdeg]
    omega
  · push Not at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← hcard]; exact hj)]
    exact ⟨S.zero_mem, fun _ => hJ0⟩

end ConjugateSymmetricCoefficients
end G
end PadicSections
