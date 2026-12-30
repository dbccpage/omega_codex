import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.DividedPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.ClosedForm

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

theorem norm_coeff_le_norm_sum_monomials {R : Type} [NormedField R] [IsUltrametricDist R] [CharZero R] {g : ℕ}
    (δ : Fin g → Derivation ℤ R R) (y : Fin g → R)
    (hy : ∀ j i, δ j (y i) = if i = j then 1 else 0) (hn : ∀ i, ‖y i‖ = 1)
    (hB : ∀ j w, hasDividedPowerBound (δ j) w ‖w‖) (c : (Fin g →₀ ℕ) → R) (hc : ∀ m j, δ j (c m) = 0)
    (J : Finset (Fin g)) : ∀ t : Finset (Fin g →₀ ℕ), (∀ m ∈ t, ∀ m' ∈ t, ∀ i ∉ J, m i = m' i) →
      ∀ m ∈ t, ‖c m‖ ≤ ‖∑ m' ∈ t, c m' * ∏ i, y i ^ m' i‖ := by
  induction J using Finset.induction_on with
  | empty =>
    intro t ht m hm
    rw [Finset.sum_eq_single_of_mem m hm fun m' hm' hne =>
      absurd (Finsupp.ext fun i => ht m' hm' m hm i (by simp)) hne, norm_mul, norm_prod]
    simp [hn]
  | insert j J _ ih =>
    intro t ht m hm
    have hlt : ∀ m' ∈ t, m' j ∈ Finset.range (t.sup (fun m' => m' j) + 1) := fun m' hm' =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun m' => m' j) hm'))
    rw [← Finset.sum_fiberwise_of_maps_to hlt]
    refine le_trans (ih (t.filter fun m' => m' j = m j) ?_ m (by simp [hm])) ?_
    · intro a ha b hb i hi
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      by_cases hij : i = j
      · rw [hij, ha2, hb2]
      · exact ht a ha1 b hb1 i (by simp [hij, hi])
    · refine norm_eigenvector_le_norm_sum (δ j) (y := y j) (by simp [hy]) (hn j) ⊤ (fun w _ => hB j w)
        (fun k => ∑ m' ∈ t.filter (fun m' => m' j = k), c m' * ∏ i, y i ^ m' i)
        (fun k => ⟨trivial, ?_⟩) _ _ (Finset.mem_range.1 (hlt m hm))
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      rw [mono_eig (δ j) y j (hy j) _ (hc m' j), (Finset.mem_filter.1 hm').2]

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem gaussVariable_mem_FF0 (S : gaussFieldSetting p CC) (i : Fin S.g) : S.y i ∈ S.FF0 :=
  gaussRationalFunctionField_subset_FF0 S (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

def gaussPartialDeriv (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (k : Fin S.g) :
    Derivation ℤ S.FF0 S.FF0 :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => ⟨(S.y k)⁻¹ * D k a,
        S.FF0.mul_mem (S.FF0.inv_mem (gaussVariable_mem_FF0 S k)) (norm_logDerivation_le_and_mem_FF0 S hD k a.2).2⟩
      map_zero' := by
        apply Subtype.ext
        show (S.y k)⁻¹ * D k 0 = 0
        rw [isLogDerivations_zero hD k, mul_zero]
      map_add' := fun a b => by
        apply Subtype.ext
        show (S.y k)⁻¹ * D k (a + b) = (S.y k)⁻¹ * D k a + (S.y k)⁻¹ * D k b
        rw [(hD k).2.1 a (coe_FF0_subset_FF S a.2) b (coe_FF0_subset_FF S b.2)]
        ring })
    (fun a b => by
      apply Subtype.ext
      show (S.y k)⁻¹ * D k (a * b) = a * ((S.y k)⁻¹ * D k b) + b * ((S.y k)⁻¹ * D k a)
      rw [isLogDerivations_mul hD k (coe_FF0_subset_FF S a.2) (coe_FF0_subset_FF S b.2)]
      ring)

theorem coe_gaussPartialDeriv_apply (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D)
    (k : Fin S.g) (a : S.FF0) : ((gaussPartialDeriv S hD k a : S.FF0) : CC) = (S.y k)⁻¹ * D k a := rfl

def gaussFieldVariable₂ (S : gaussFieldSetting p CC) (i : Fin S.g) : S.FF0 := ⟨S.y i, gaussVariable_mem_FF0 S i⟩

def constantsInclusionGaussField (S : gaussFieldSetting p CC) : S.C' →+* S.FF0 := Subfield.inclusion (C'_le_FF0 S)

theorem gaussDerivation_variable (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (j i : Fin S.g) :
    gaussPartialDeriv S hD j (gaussFieldVariable₂ S i) = if i = j then 1 else 0 := by
  apply Subtype.ext
  rw [coe_gaussPartialDeriv_apply]
  change (S.y j)⁻¹ * D j (S.y i) = _
  rw [(hD j).2.2.2.2.1 i]
  by_cases h : i = j
  · subst h; simp [gaussField_variable_ne_zero S i]
  · simp [h, Ne.symm h]

theorem gaussDerivation_constant (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (j : Fin S.g)
    (c : S.C') : gaussPartialDeriv S hD j (constantsInclusionGaussField S c) = 0 := by
  apply Subtype.ext
  rw [coe_gaussPartialDeriv_apply]
  change (S.y j)⁻¹ * D j (c : CC) = 0
  rw [(hD j).2.2.2.1 c c.2, mul_zero]

theorem norm_gaussFieldVariable (S : gaussFieldSetting p CC) (i : Fin S.g) : ‖gaussFieldVariable₂ S i‖ = 1 := norm_gaussVariable S i

theorem coe_eval_gaussFieldVariable (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    ((MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) P : S.FF0) : CC) =
      MvPolynomial.eval₂ S.C'.subtype S.y P :=
  MvPolynomial.eval₂_comp_left S.FF0.subtype (constantsInclusionGaussField S) (gaussFieldVariable₂ S) P

theorem norm_eval_gaussFieldVariable (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    ‖MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) P‖ = mvPolynomialGaussNorm P := by
  rw [← S.gauss, ← coe_eval_gaussFieldVariable]; rfl

theorem exists_rational_approx_gaussField (S : gaussFieldSetting p CC) (w : S.FF0) {e : ℝ} (he : 0 < e) :
    ∃ P Q : MvPolynomial (Fin S.g) S.C', ‖w - MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) P /
      MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) Q‖ < e := by
  have hw : (w : CC) ∈ closure (Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) : Set CC) := by
    rw [← S.FF0_eq]; exact w.2
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hw e he
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Subfield.mem_closure_iff.1 ha
  have hle : Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ≤
      (MvPolynomial.eval₂Hom S.C'.subtype S.y).range := by
    rw [Subring.closure_le]
    rintro _ (hk | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨_, hk⟩, by simp⟩
    · exact ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨P, rfl⟩ := hle h1
  obtain ⟨Q, rfl⟩ := hle h2
  refine ⟨P, Q, ?_⟩
  rw [dist_eq_norm] at hd
  have hd' : ‖(w : CC) - MvPolynomial.eval₂ S.C'.subtype S.y P /
      MvPolynomial.eval₂ S.C'.subtype S.y Q‖ < e := hd
  rw [← coe_eval_gaussFieldVariable, ← coe_eval_gaussFieldVariable] at hd'
  exact hd'

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
