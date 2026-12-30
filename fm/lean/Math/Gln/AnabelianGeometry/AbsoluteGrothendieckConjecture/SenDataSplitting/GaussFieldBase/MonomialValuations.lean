import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.Setting

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem norm_gaussVariable₂ (k : Fin g) : ‖G.θ k‖ = 1 := by
  have h := G.gauss (MvPolynomial.X k)
  rw [MvPolynomial.eval₂_X] at h
  rw [h, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.mvPolynomialGaussNorm_eq_iSup]
  refine le_antisymm (ciSup_le fun m => ?_) ?_
  · rw [CompatibilityTheory.MvPolynomial.coeff_X]
    split_ifs <;> simp
  · refine le_trans ?_ (le_ciSup (AbsoluteGrothendieck.GaussPointSenTheory.G.bddAbove_range_norm_coeff (MvPolynomial.X k : MvPolynomial (Fin g) G.C'))
      (Finsupp.single k 1))
    simp

theorem gaussVariable_ne_zero₃ (k : Fin g) : G.θ k ≠ 0 := fun h => by
  have := norm_gaussVariable₂ G k
  rw [h, norm_zero] at this
  exact zero_ne_one this

variable {n : ℕ} (τ : Fin n ≃ Fin g) (d0 : Fin n) (D : Finset (Fin n))

def gaussVariableRatio (k : Fin n) : G.CC := G.θ (τ k) * (if k ∈ D then (G.θ (τ d0))⁻¹ else 1)

theorem norm_gaussVariableRatio_eq_one (k : Fin n) : ‖gaussVariableRatio G τ d0 D k‖ = 1 := by
  rw [gaussVariableRatio, norm_mul, norm_gaussVariable₂]
  split_ifs <;> simp [norm_gaussVariable₂]

theorem gaussVariableRatio_ne_zero (k : Fin n) : gaussVariableRatio G τ d0 D k ≠ 0 := fun h => by
  have := norm_gaussVariableRatio_eq_one G τ d0 D k
  rw [h, norm_zero] at this
  exact zero_ne_one this

def ratioMonomialExponent (N : ℕ) (I : Fin n →₀ ℕ) : Fin g →₀ ℕ :=
  Finsupp.equivMapDomain τ I + Finsupp.single (τ d0) (N - ∑ k ∈ D, I k)

theorem ratioMonomialExponent_apply (N : ℕ) (I : Fin n →₀ ℕ) (k : Fin n) :
    ratioMonomialExponent τ d0 D N I (τ k) = I k + if d0 = k then N - ∑ k ∈ D, I k else 0 := by
  rw [ratioMonomialExponent, Finsupp.add_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply,
    Finsupp.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem ratioMonomialExponent_injective (hd : d0 ∉ D) (N : ℕ) (I I' : Fin n →₀ ℕ)
    (h : ratioMonomialExponent τ d0 D N I = ratioMonomialExponent τ d0 D N I') : I = I' := by
  have h1 : ∀ k, k ≠ d0 → I k = I' k := fun k hk => by
    have := congrArg (fun f => f (τ k)) h
    simp only [ratioMonomialExponent_apply, if_neg (Ne.symm hk), add_zero] at this
    exact this
  have hs : ∑ k ∈ D, I k = ∑ k ∈ D, I' k :=
    Finset.sum_congr rfl fun k hk => h1 k (fun e => hd (e ▸ hk))
  ext k
  by_cases hk : k = d0
  · subst hk
    have : ratioMonomialExponent τ k D N I (τ k) = ratioMonomialExponent τ k D N I' (τ k) := by rw [h]
    rw [ratioMonomialExponent_apply, ratioMonomialExponent_apply, if_pos rfl, if_pos rfl] at this
    omega
  · exact h1 k hk

def ratioDenominatorDegree (P : MvPolynomial (Fin n) G.CC) : ℕ := P.support.sup fun I => ∑ k ∈ D, I k

def clearedRatioPolynomial (P : MvPolynomial (Fin n) G.CC) (hP : ∀ I, P.coeff I ∈ G.C') : MvPolynomial (Fin g) G.C' :=
  ∑ I ∈ P.support, monomial (ratioMonomialExponent τ d0 D (ratioDenominatorDegree G D P) I) (⟨P.coeff I, hP I⟩ : G.C')

theorem eval_Q (P : MvPolynomial (Fin n) G.CC) (hP : ∀ I, P.coeff I ∈ G.C') :
    MvPolynomial.eval₂ G.C'.subtype G.θ (clearedRatioPolynomial G τ d0 D P hP) =
      G.θ (τ d0) ^ ratioDenominatorDegree G D P * MvPolynomial.eval (gaussVariableRatio G τ d0 D) P := by
  rw [MvPolynomial.eval_eq' (gaussVariableRatio G τ d0 D) P, Finset.mul_sum, clearedRatioPolynomial,
    show ∀ Q : MvPolynomial (Fin g) G.C', MvPolynomial.eval₂ G.C'.subtype G.θ Q =
      MvPolynomial.eval₂Hom G.C'.subtype G.θ Q from fun Q => rfl, map_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hc : (G.C'.subtype ⟨P.coeff I, hP I⟩ : G.CC) = P.coeff I := rfl
  rw [hc]
  have hs : ∑ k ∈ D, I k ≤ ratioDenominatorDegree G D P := Finset.le_sup (f := fun I => ∑ k ∈ D, I k) hI
  have e1 : ∏ m, G.θ m ^ (ratioMonomialExponent τ d0 D (ratioDenominatorDegree G D P) I m) =
      (∏ k, G.θ (τ k) ^ I k) * G.θ (τ d0) ^ (ratioDenominatorDegree G D P - ∑ k ∈ D, I k) := by
    rw [← Equiv.prod_comp τ]
    simp only [ratioMonomialExponent_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single d0 (fun k hk => by rw [if_neg (Ne.symm hk), pow_zero]), if_pos rfl]
  have e2 : ∏ k, gaussVariableRatio G τ d0 D k ^ I k =
      (∏ k, G.θ (τ k) ^ I k) * ((G.θ (τ d0))⁻¹) ^ (∑ k ∈ D, I k) := by
    simp only [gaussVariableRatio, mul_pow, Finset.prod_mul_distrib, ite_pow, one_pow]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]
  rw [e1, e2]
  have h0 := gaussVariable_ne_zero₃ G (τ d0)
  have h3 : G.θ (τ d0) ^ (∑ k ∈ D, I k) * ((G.θ (τ d0))⁻¹) ^ (∑ k ∈ D, I k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  have h4 : G.θ (τ d0) ^ ratioDenominatorDegree G D P =
      G.θ (τ d0) ^ (ratioDenominatorDegree G D P - ∑ k ∈ D, I k) * G.θ (τ d0) ^ (∑ k ∈ D, I k) := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [h4]
  linear_combination (-(P.coeff I) * (∏ k, G.θ (τ k) ^ I k) *
    G.θ (τ d0) ^ (ratioDenominatorDegree G D P - ∑ k ∈ D, I k)) * h3

theorem coeff_clearedRatioPolynomial (hd : d0 ∉ D) (P : MvPolynomial (Fin n) G.CC) (hP : ∀ I, P.coeff I ∈ G.C')
    (I : Fin n →₀ ℕ) (hI : I ∈ P.support) :
    (clearedRatioPolynomial G τ d0 D P hP).coeff (ratioMonomialExponent τ d0 D (ratioDenominatorDegree G D P) I) = ⟨P.coeff I, hP I⟩ := by
  rw [clearedRatioPolynomial, CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single I]
  · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
  · intro I' _ hne
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (fun e => hne (ratioMonomialExponent_injective τ d0 D hd _ _ _ e))]
  · intro h; exact absurd hI h

theorem Q_coeff_zero (P : MvPolynomial (Fin n) G.CC) (hP : ∀ I, P.coeff I ∈ G.C')
    (m : Fin g →₀ ℕ) (hm : ∀ I ∈ P.support, ratioMonomialExponent τ d0 D (ratioDenominatorDegree G D P) I ≠ m) :
    (clearedRatioPolynomial G τ d0 D P hP).coeff m = 0 := by
  rw [clearedRatioPolynomial, CompatibilityTheory.MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun I hI => by rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (hm I hI)]

theorem norm_eval_gaussVariableRatio_eq_iSup (hd : d0 ∉ D) (P : MvPolynomial (Fin n) G.CC) (hP : ∀ I, P.coeff I ∈ G.C') :
    ‖MvPolynomial.eval (gaussVariableRatio G τ d0 D) P‖ = ⨆ I, ‖P.coeff I‖ := by
  have h1 := G.gauss (clearedRatioPolynomial G τ d0 D P hP)
  rw [eval_Q, norm_mul, norm_pow, norm_gaussVariable₂, one_pow, one_mul, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.mvPolynomialGaussNorm_eq_iSup] at h1
  rw [h1]
  apply le_antisymm
  · refine ciSup_le fun m => ?_
    by_cases hm : ∃ I ∈ P.support, ratioMonomialExponent τ d0 D (ratioDenominatorDegree G D P) I = m
    · obtain ⟨I, hI, rfl⟩ := hm
      rw [coeff_clearedRatioPolynomial G τ d0 D hd P hP I hI]
      exact le_ciSup (AbsoluteGrothendieck.GaussPointSenTheory.G.bddAbove_range_norm_coeff P) I
    · push_neg at hm
      rw [Q_coeff_zero G τ d0 D P hP m hm, norm_zero]
      exact Real.iSup_nonneg fun _ => norm_nonneg _
  · refine ciSup_le fun I => ?_
    by_cases hI : I ∈ P.support
    · calc ‖P.coeff I‖ = ‖(clearedRatioPolynomial G τ d0 D P hP).coeff (ratioMonomialExponent τ d0 D (ratioDenominatorDegree G D P) I)‖ := by
            rw [coeff_clearedRatioPolynomial G τ d0 D hd P hP I hI]; rfl
        _ ≤ _ := le_ciSup (AbsoluteGrothendieck.GaussPointSenTheory.G.bddAbove_range_norm_coeff (clearedRatioPolynomial G τ d0 D P hP)) _
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hI, norm_zero]
      exact Real.iSup_nonneg fun _ => norm_nonneg _

end

end AbsoluteGrothendieck.W71.GaussFieldBase
