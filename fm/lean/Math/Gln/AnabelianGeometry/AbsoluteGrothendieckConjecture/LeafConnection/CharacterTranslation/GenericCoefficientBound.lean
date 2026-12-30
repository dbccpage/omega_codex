import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.GenericVariables
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

open Classical in
def exponentsOutside (E : Set (Fin g)) (J : Fin g → ℕ) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if k ∈ E then 0 else J k

open Classical in
theorem exponentsOutside_apply (E : Set (Fin g)) (J : Fin g → ℕ) (k : Fin g) : exponentsOutside E J k = if k ∈ E then 0 else J k := rfl

open Classical in
theorem tr_split (E : Set (Fin g)) (J : Fin g → ℕ) :
    ∏ k, G.θ k ^ J k = (∏ k, G.θ k ^ exponentsOutside E J k) * ∏ k, G.θ k ^ (if k ∈ E then J k else 0) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [← pow_add]
  congr 1
  rw [exponentsOutside_apply]
  split_ifs <;> simp

theorem tr_coeff_Q {E : Set (Fin g)} (𝒥 : Finset (Fin g → ℕ))
    (hinj : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, (∀ k ∉ E, J k = J' k) → J = J')
    (P : (Fin g → ℕ) → MvPolynomial (Fin g) G.C') (hP : ∀ J ∈ 𝒥, ∀ n ∈ (P J).support, ∀ k ∉ E, n k = 0)
    {J0 : Fin g → ℕ} (hJ0 : J0 ∈ 𝒥) {n0 : Fin g →₀ ℕ} (hn0 : n0 ∈ (P J0).support) :
    (∑ J ∈ 𝒥, MvPolynomial.monomial (exponentsOutside E J) 1 * P J).coeff (exponentsOutside E J0 + n0) = (P J0).coeff n0 := by
  classical
  rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single J0]
  · rw [CompatibilityTheory.MvPolynomial.coeff_monomial_mul', if_pos le_self_add, one_mul, add_tsub_cancel_left]
  · intro J hJ hne
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]
      by_contra hc
      refine hne (hinj J hJ J0 hJ0 fun k hk => ?_)
      have h1 := hP J hJ _ (CompatibilityTheory.MvPolynomial.mem_support_iff.2 hc) k hk
      have h2 := hP J0 hJ0 n0 hn0 k hk
      have h3 := hle k
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply] at h1 h3
      simp only [exponentsOutside_apply, if_neg hk, h2, add_zero] at h1 h3
      omega
    · rfl
  · intro h; exact absurd hJ0 h

theorem tr_gen (E : Set (Fin g)) (𝒥 : Finset (Fin g → ℕ))
    (hinj : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, (∀ k ∉ E, J k = J' k) → J = J')
    (A : (Fin g → ℕ) → G.CC) (hA : ∀ J ∈ 𝒥, A J ∈ tr_C1 G E) {J0 : Fin g → ℕ} (hJ0 : J0 ∈ 𝒥) :
    ‖A J0‖ ≤ ‖∑ J ∈ 𝒥, (∏ k, G.θ k ^ J k) * A J‖ := by
  classical
  set A' : (Fin g → ℕ) → G.CC := fun J => (∏ k, G.θ k ^ (if k ∈ E then J k else 0)) * A J
  have hA' : ∀ J ∈ 𝒥, A' J ∈ tr_C1 G E := by
    intro J hJ
    refine mul_mem (prod_mem fun k _ => ?_) (hA J hJ)
    split_ifs with hk
    · exact pow_mem (show G.θ k ∈ tr_C1 G E from Subring.subset_closure (Or.inr ⟨k, hk, rfl⟩)) _
    · rw [pow_zero]; exact one_mem _
  have hnA : ∀ J, ‖A' J‖ = ‖A J‖ := fun J => by
    simp only [A', norm_mul, norm_prod, norm_pow, tr_norm_θ, one_pow, prod_const_one, one_mul]
  have polarization_condition : ∀ J, ∃ P : MvPolynomial (Fin g) G.C', J ∈ 𝒥 → (∀ n ∈ P.support, ∀ k ∉ E, n k = 0) ∧
      MvPolynomial.eval₂ G.C'.subtype G.θ P = A' J := fun J => by
    by_cases hJ : J ∈ 𝒥
    · obtain ⟨P, h1, h2⟩ := isPolynomialInThetaVariables_of_mem G (hA' J hJ); exact ⟨P, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hJ⟩
  choose P hP using polarization_condition
  set Q := ∑ J ∈ 𝒥, MvPolynomial.monomial (exponentsOutside E J) 1 * P J
  have hsum : ∑ J ∈ 𝒥, (∏ k, G.θ k ^ J k) * A J = MvPolynomial.eval₂ G.C'.subtype G.θ Q := by
    rw [MvPolynomial.eval₂_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_monomial, (hP J hJ).2, tr_split G E J,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [A', map_one, one_mul]; ring
  rw [hsum, G.gauss, ← hnA, ← (hP J0 hJ0).2, G.gauss]
  unfold mvPolynomialGaussNorm
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun n hn => ?_)
  have hc := tr_coeff_Q G 𝒥 hinj P (fun J hJ => (hP J hJ).1) hJ0 hn
  ((first | rewrite [← hc] | (unfold MvPolynomial.coeff; rewrite [← hc]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← hc]) | (have hh_ := hc; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @hc; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← hc] | simp only [← hc] | skip); (try with_reducible rfl))
  refine Finset.le_sup (f := fun m => ‖((Q.coeff m : G.C') : G.CC)‖₊) ?_
  rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hc]
  exact CompatibilityTheory.MvPolynomial.mem_support_iff.1 hn

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
