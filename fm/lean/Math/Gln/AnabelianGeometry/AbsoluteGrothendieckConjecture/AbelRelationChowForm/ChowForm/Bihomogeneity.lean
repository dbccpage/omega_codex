import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.PointSubstitution
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.LinearForms
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section

def secondVarsWeight (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
def firstVarsWeight (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

variable {R : Type} [CommRing R] {n : ℕ}

theorem rename_inl_hom (g : MvPolynomial (Fin n) R) :
    IsWeightedHomogeneous (secondVarsWeight n) (rename Sum.inl g) 0 := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [rename_C]; exact isWeightedHomogeneous_C _ _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, rename_X]
    have := hp.mul (isWeightedHomogeneous_X (R := R) (secondVarsWeight n) (Sum.inl i))
    simpa [secondVarsWeight] using this

theorem E_symm_C (g : MvPolynomial (Fin n) R) :
    (iteratedPolynomialEquiv (R := R) (n := n)).symm (C g) = rename Sum.inl g := by
  rw [AlgEquiv.symm_apply_eq, E_rename_inl]

theorem E_symm_X (j : Fin n) :
    (iteratedPolynomialEquiv (R := R) (n := n)).symm (X j) = X (Sum.inr j) := by
  rw [AlgEquiv.symm_apply_eq, E_X_inr]

theorem E_symm_hom (Q : MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) (k : ℕ) (hQ : Q.IsHomogeneous k) :
    IsWeightedHomogeneous (secondVarsWeight n) ((iteratedPolynomialEquiv (R := R) (n := n)).symm Q) k := by
  rw [Q.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro μ hμ
  have hk : Finsupp.weight 1 μ = k := hQ (mem_support_iff.mp hμ)
  rw [monomial_eq, map_mul, E_symm_C, Finsupp.prod, map_prod]
  have h2 : IsWeightedHomogeneous (secondVarsWeight n)
      (∏ j ∈ μ.support, (iteratedPolynomialEquiv (R := R) (n := n)).symm (X j ^ μ j)) (∑ j ∈ μ.support, μ j • 1) := by
    apply IsWeightedHomogeneous.prod
    intro j _
    rw [map_pow, E_symm_X]
    exact (isWeightedHomogeneous_X (R := R) (secondVarsWeight n) (Sum.inr j)).pow _
  have h3 := (rename_inl_hom (coeff μ Q)).mul h2
  rw [zero_add] at h3
  convert h3 using 1
  rw [← hk, Finsupp.weight_apply, Finsupp.sum]
  rfl

theorem isHomogeneous_iteratedPolynomialEquiv {Ω : Type} [CommRing Ω] [Algebra R Ω] {θ : Fin n → Ω} (hθ : AlgebraicIndependent R θ)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (δ : ℕ) (h : (substFirstVars Ch θ).IsHomogeneous δ) :
    (iteratedPolynomialEquiv Ch).IsHomogeneous δ := by
  intro μ hμ
  apply h
  (first | (unfold MvPolynomial.coeff at *; (rw [coeff_substFirstVars])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_substFirstVars])) | ((first | rewrite [coeff_substFirstVars] | (unfold MvPolynomial.coeff; rewrite [coeff_substFirstVars]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_substFirstVars]) | (have hh_ := coeff_substFirstVars; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_substFirstVars; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_substFirstVars] | simp only [coeff_substFirstVars] | skip); (try with_reducible rfl)))
  intro h0
  exact hμ (hθ (by rw [h0, map_zero]))

theorem hom_w2 {Ω : Type} [CommRing Ω] [Algebra R Ω] {θ : Fin n → Ω} (hθ : AlgebraicIndependent R θ)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (δ : ℕ) (h : (substFirstVars Ch θ).IsHomogeneous δ) :
    IsWeightedHomogeneous (secondVarsWeight n) Ch δ := by
  have := E_symm_hom _ δ (isHomogeneous_iteratedPolynomialEquiv hθ Ch δ h)
  rwa [AlgEquiv.symm_apply_apply] at this

theorem isHomogeneous_prod_pointLinearForm {Ω : Type} [Field Ω] {δ : ℕ} (c : Ω) (Y : Fin δ → Fin n → Ω) :
    (C c * ∏ i, pointLinearForm (Y i)).IsHomogeneous δ := by
  have h1 : ∀ i, (pointLinearForm (Y i)).IsHomogeneous 1 := fun i => by
    apply IsHomogeneous.sum
    intro j _
    simpa using (isHomogeneous_C (Fin n) (Y i j)).mul (isHomogeneous_X Ω j)
  have := (isHomogeneous_C (Fin n) c).mul (IsHomogeneous.prod Finset.univ _ (fun _ => 1) (fun i _ => h1 i))
  simpa using this

theorem weight_swap (d : Fin n ⊕ Fin n →₀ ℕ) :
    Finsupp.weight (secondVarsWeight n) (Finsupp.mapDomain Sum.swap d) = Finsupp.weight (firstVarsWeight n) d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
  apply Finsupp.sum_congr
  intro i _
  rcases i with j | j <;> rfl

theorem hom_w1 (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (δ : ℕ)
    (h : IsWeightedHomogeneous (secondVarsWeight n) (rename Sum.swap Ch) δ) :
    IsWeightedHomogeneous (firstVarsWeight n) Ch δ := by
  intro d hd
  have := h (d := Finsupp.mapDomain Sum.swap d) (by
    rwa [coeff_rename_mapDomain _ Sum.swap_leftInverse.injective])
  rwa [weight_swap] at this

theorem isWeightedHomogeneous_bidegree (Ch : MvPolynomial (Fin n ⊕ Fin n) R) (δ : ℕ)
    (h1 : IsWeightedHomogeneous (firstVarsWeight n) Ch δ) (h2 : IsWeightedHomogeneous (secondVarsWeight n) Ch δ) :
    IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ) := by
  intro d hd
  rw [show ((δ, δ) : ℕ × ℕ) = (Finsupp.weight (firstVarsWeight n) d, Finsupp.weight (secondVarsWeight n) d) by rw [h1 hd, h2 hd]]
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply]
  simp only [Finsupp.sum]
  ext
  · rw [Prod.fst_sum]; apply Finset.sum_congr rfl; intro i _; rcases i with j | j <;> simp [firstVarsWeight]
  · rw [Prod.snd_sum]; apply Finset.sum_congr rfl; intro i _; rcases i with j | j <;> simp [secondVarsWeight]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
