import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.CoefficientOperators
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open MvPolynomial

def boundedExponents (R j : ℕ) : Finset (Fin R →₀ ℕ) :=
  Finset.univ.image fun g : Fin R → Fin (j + 2) => Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ)

theorem mem_boundedExponents {R j : ℕ} (s : Fin R →₀ ℕ) (h : ∀ i, s i ≤ j + 1) : s ∈ boundedExponents R j := by
  refine Finset.mem_image.mpr ⟨fun i => ⟨s i, by have := h i; omega⟩, Finset.mem_univ _, ?_⟩
  ext i; simp

theorem bdeg_mem_shf_of_add_single_mem {R : ℕ} (w : Fin R → ℕ) (D : Set (ℕ × ℕ)) (t : Fin R →₀ ℕ) (i : Fin R)
    (h : exponentBidegree w (t + Finsupp.single i 1) ∈ D) : exponentBidegree w t ∈ auxiliaryTransform (w i) D := by
  rw [bdeg_add_single] at h; exact h

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]}
  {w : Fin R → ℕ}

theorem exists_mvPolynomial_eval_eq_difference (hFr : Frame p ρ V H x w) {D : Set (ℕ × ℕ)} (f : F → ℂ_[p]) (hf : f ∈ BidegreeFunctionals p ρ V D) (y : F) :
    ∃ Φ : MvPolynomial (Fin R) ℂ_[p], (∀ t ∈ Φ.support, exponentBidegree w t ∈ D) ∧
      ∀ v : V, dy p V f y v = eval (fun i => x i v) Φ :=
  (hFr.2.2.2.2.2.2 D _).mp (hf.2.2 y)

theorem SS_mono_of_frame (hFr : Frame p ρ V H x w) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') (f : F → ℂ_[p])
    (hf : f ∈ BidegreeFunctionals p ρ V D) : f ∈ BidegreeFunctionals p ρ V D' := by
  refine ⟨hf.1, hf.2.1, fun y => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := exists_mvPolynomial_eval_eq_difference p hFr f hf y
  exact (hFr.2.2.2.2.2.2 _ _).mpr ⟨Φ, fun t ht => h (h1 t ht), h2⟩

theorem supp_S (j : ℕ) (Φ : MvPolynomial (Fin R) ℂ_[p]) (h : ∀ t ∈ Φ.support, exponentBidegree w t ∈ TotalDegreeBelow j) :
    ∀ t ∈ Φ.support, t ∈ boundedExponents R j := by
  intro t ht; apply mem_boundedExponents; intro i
  have h1 := h t ht
  simp only [TotalDegreeBelow, Set.mem_setOf_eq] at h1
  rw [bdeg_fst_add_snd] at h1
  have h2 := Finset.single_le_sum (fun k _ => Nat.zero_le (t k)) (Finset.mem_univ i)
  omega

variable (hFr : Frame p ρ V H x w) (j : ℕ) (c : (Fin R →₀ ℕ) → V →₀ ℂ_[p])
  (hc : ∀ s (Φ : MvPolynomial (Fin R) ℂ_[p]), (∀ t ∈ Φ.support, t ∈ boundedExponents R j) →
    ((c s).sum fun v t => t * eval (fun i => x i v) Φ) = coeff s Φ)
include hFr hc

theorem leibniz_coeff_eq_poly_coeff (f : F → ℂ_[p]) (hf : f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j)) (y : F) (Φ : MvPolynomial (Fin R) ℂ_[p])
    (hΦ : ∀ v : V, dy p V f y v = eval (fun i => x i v) Φ) (s : Fin R →₀ ℕ) :
    translationDifferenceCombination p (c s) f y = coeff s Φ := by
  obtain ⟨Φ', h1, h2⟩ := exists_mvPolynomial_eval_eq_difference p hFr f hf y
  have : Φ' = Φ := mvPolynomial_eq_of_eval_eq p x hFr.2.2.2.2.2.1 Φ' Φ (fun v => (h2 v).symm.trans (hΦ v))
  subst this
  exact translationDifferenceCombination_coeff p x _ s (c s) (hc s) f y Φ' h2 (supp_S p j Φ' h1)

theorem difference_translationCombination_eq_eval_pderiv (f : F → ℂ_[p]) (hf : f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j)) (y : F) (Φ : MvPolynomial (Fin R) ℂ_[p])
    (hΦ : ∀ v : V, dy p V f y v = eval (fun k => x k v) Φ) (i : Fin R) (v : V) :
    dy p V (translationDifferenceCombination p (c (Finsupp.single i 1)) f) y v = eval (fun k => x k v) (pderiv i Φ) := by
  obtain ⟨Φv, -, hΦv⟩ := exists_mvPolynomial_eval_eq_difference p hFr f hf (v : F)
  have hΨ : ∀ u : V, dy p V f ((v : F) * y) u =
      eval (fun k => x k u) (mvPolynomialTranslate (fun k => x k v) Φ + Φv) := by
    intro u
    rw [map_add, eval_mvPolynomialTranslate, ← hΦv u]
    have hh : (fun k => x k u + x k v) = fun k => x k (u * v) :=
      funext fun k => ((hFr.2.2.2.1 k).2.1.2 u v).symm
    rw [hh, ← hΦ (u * v)]
    simp only [dy, Subgroup.coe_mul, mul_assoc]; ring
  show translationDifferenceCombination p _ f (v * y) - translationDifferenceCombination p _ f v = _
  rw [leibniz_coeff_eq_poly_coeff p hFr j c hc f hf _ _ hΨ, leibniz_coeff_eq_poly_coeff p hFr j c hc f hf _ _ hΦv, coeff_add, add_sub_cancel_right,
    coeff_single_mvPolynomialTranslate]

theorem translationDifferenceCombination_mem_SS (D : Set (ℕ × ℕ)) (hD : D ⊆ TotalDegreeBelow j) (f : F → ℂ_[p]) (hf : f ∈ BidegreeFunctionals p ρ V D) (i : Fin R) :
    translationDifferenceCombination p (c (Finsupp.single i 1)) f ∈ BidegreeFunctionals p ρ V (auxiliaryTransform (w i) D) := by
  have hf' : f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j) := SS_mono_of_frame p hFr hD f hf
  refine ⟨translationDifferenceCombination_cont p _ f hf.1, translationDifferenceCombination_one p _ f, fun y => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := exists_mvPolynomial_eval_eq_difference p hFr f hf y
  refine (hFr.2.2.2.2.2.2 _ _).mpr ⟨pderiv i Φ, fun t ht => ?_, difference_translationCombination_eq_eval_pderiv p hFr j c hc f hf' y Φ h2 i⟩
  apply bdeg_mem_shf_of_add_single_mem
  apply h1
  rw [mem_support_iff] at ht ⊢
  rw [coeff_pderiv] at ht
  exact left_ne_zero_of_mul ht

theorem mem_SS_of_translationDifferenceCombination_mem (A : Set ℕ) (D : Set (ℕ × ℕ)) (f : F → ℂ_[p]) (hf : f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j))
    (hL : ∀ i, w i ∈ A → translationDifferenceCombination p (c (Finsupp.single i 1)) f ∈ BidegreeFunctionals p ρ V (auxiliaryTransform (w i) D))
    (hD : ∀ d ∈ TotalDegreeBelow j, (0 ∈ A → d.1 = 0) → (1 ∈ A → d.2 = 0) → d ∈ D) : f ∈ BidegreeFunctionals p ρ V D := by
  refine ⟨hf.1, hf.2.1, fun y => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := exists_mvPolynomial_eval_eq_difference p hFr f hf y
  refine (hFr.2.2.2.2.2.2 _ _).mpr ⟨Φ, fun t ht => ?_, h2⟩
  by_cases hex : ∃ i, t i ≠ 0 ∧ w i ∈ A
  · obtain ⟨i, hti, hwi⟩ := hex
    obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_mvPolynomial_eval_eq_difference p hFr _ (hL i hwi) y
    have hE : Ψ = pderiv i Φ := mvPolynomial_eq_of_eval_eq p x hFr.2.2.2.2.2.1 Ψ _
      fun v => (hΨ2 v).symm.trans (difference_translationCombination_eq_eval_pderiv p hFr j c hc f hf y Φ h2 i v)
    have ht' : t - Finsupp.single i 1 + Finsupp.single i 1 = t := by
      ext k; by_cases hk : k = i
      · subst hk; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hk]
    have hm : t - Finsupp.single i 1 ∈ Ψ.support := by
      rw [hE, mem_support_iff, coeff_pderiv, ht']
      exact mul_ne_zero (mem_support_iff.mp ht) (Nat.cast_add_one_ne_zero _)
    have h3 := hΨ1 _ hm
    have h' : exponentBidegree w (t - Finsupp.single i 1 + Finsupp.single i 1) ∈ D := by rw [bdeg_add_single]; exact h3
    rwa [ht'] at h'
  · push_neg at hex
    apply hD _ (h1 t ht)
    · intro h0; unfold exponentBidegree; simp only
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hw
      · by_contra hne; exact hex i hne (by rw [hw]; exact h0)
      · rfl
    · intro h1A; unfold exponentBidegree; simp only
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hw
      · rfl
      · by_contra hne
        have h4 : w i = 1 := by have := (hFr.2.2.2.1 i).1; omega
        exact hex i hne (by rw [h4]; exact h1A)
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
