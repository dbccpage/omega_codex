import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.Defs

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

noncomputable section

open MvPowerSeries

section Low

variable {σ : Type*} {R : Type*} [CommRing R]

def vanishesBelowDegree (N : ℕ) (F : MvPowerSeries σ R) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < N → coeff e F = 0

theorem vanishesBelowDegree_iff (N : ℕ) (F : MvPowerSeries σ R) : vanishesBelowDegree N F ↔ (N : ℕ∞) ≤ F.order :=
  ⟨fun h => nat_le_order h, fun h e he =>
    coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) h)⟩

theorem vanishesBelowDegree_mul₂ {N : ℕ} {G : MvPowerSeries σ R} (h : vanishesBelowDegree N G)
    (F : MvPowerSeries σ R) : vanishesBelowDegree N (F * G) := by
  rw [vanishesBelowDegree_iff] at h ⊢
  exact h.trans (le_add_self.trans le_order_mul)

theorem vanishesBelowDegree_pderiv {N : ℕ} {G : MvPowerSeries σ R} (h : vanishesBelowDegree (N + 1) G) (i : σ) :
    vanishesBelowDegree N (pderiv (R := R) i G) := by
  classical
  intro e he
  rw [coeff_pderiv, h _ (by simp [map_add, Finsupp.degree_single]; omega), zero_mul]

end Low

section Chain

variable (R : Type*) [CommRing R]

abbrev mulGroupLawSubst : MvPowerSeries (Fin 1) R →ₐ[R] MvPowerSeries (Option (Fin 1)) R :=
  substAlgHom (hasSubst_mulGroupLawSeries R)

theorem mulGroupLawSubst_C (a : R) : mulGroupLawSubst R (C a) = C a := by
  have h1 := (mulGroupLawSubst R).commutes a
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  exact h1

theorem vanishesBelowDegree_T {N : ℕ} {f : MvPowerSeries (Fin 1) R} (h : vanishesBelowDegree N f) :
    vanishesBelowDegree N (mulGroupLawSubst R f) := by
  rw [vanishesBelowDegree_iff] at h ⊢
  have h2 : (⨅ _ : Fin 1, (mulGroupLawSeries R).order) * f.order ≤ (mulGroupLawSubst R f).order := by
    show _ ≤ (substAlgHom (hasSubst_mulGroupLawSeries R) f).order
    rw [coe_substAlgHom]
    exact le_order_subst (hasSubst_mulGroupLawSeries R) f
  refine h.trans (le_trans ?_ h2)
  have h1 : (1 : ℕ∞) ≤ ⨅ _ : Fin 1, (mulGroupLawSeries R).order := by
    refine le_iInf fun _ => ?_
    have h0 : vanishesBelowDegree 1 (mulGroupLawSeries R) := by
      intro d hd
      have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst hd0
      rw [coeff_zero_eq_constantCoeff_apply]
      simp [mulGroupLawSeries]
    exact_mod_cast (vanishesBelowDegree_iff 1 _).1 h0
  exact le_mul_of_one_le_left bot_le h1

theorem one_add_X_mul_pderiv_chain_rule_polynomial (j : Option (Fin 1))
    (hj : (1 + X j) * pderiv (R := R) j (mulGroupLawSeries R) = 1 + mulGroupLawSeries R)
    (p : MvPolynomial (Fin 1) R) :
    (1 + X j) * pderiv (R := R) j (mulGroupLawSubst R (p : MvPowerSeries (Fin 1) R)) =
      mulGroupLawSubst R ((1 + X 0) * pderiv (R := R) 0 (p : MvPowerSeries (Fin 1) R)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, mulGroupLawSubst_C, pderiv_C, pderiv_C, mul_zero, mul_zero, map_zero]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, map_add, mul_add, hp, hq]
  | mul_X p n ih =>
    rw [Subsingleton.elim n 0, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
      Derivation.leibniz, Derivation.leibniz, pderiv_X_self, substAlgHom_X]
    simp only [smul_eq_mul, mul_one, map_mul, map_add, map_one, substAlgHom_X] at ih ⊢
    linear_combination (mulGroupLawSeries R) * ih + (mulGroupLawSubst R p) * hj

theorem one_add_X_mul_pderiv_chain_rule (j : Option (Fin 1))
    (hj : (1 + X j) * pderiv (R := R) j (mulGroupLawSeries R) = 1 + mulGroupLawSeries R)
    (f : MvPowerSeries (Fin 1) R) :
    (1 + X j) * pderiv (R := R) j (mulGroupLawSubst R f) = mulGroupLawSubst R ((1 + X 0) * pderiv (R := R) 0 f) := by
  ext e
  obtain ⟨r, hr, hfr⟩ : ∃ r, vanishesBelowDegree (e.degree + 1 + 1) r ∧
      f = ((truncTotal (e.degree + 1 + 1) f : MvPolynomial (Fin 1) R) :
        MvPowerSeries (Fin 1) R) + r := by
    refine ⟨_, ?_, (add_sub_cancel _ f).symm⟩
    intro d hd
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hd, sub_self]
  rw [hfr]
  simp only [map_add, mul_add]
  rw [one_add_X_mul_pderiv_chain_rule_polynomial R j hj]
  congr 1
  rw [vanishesBelowDegree_mul₂ (vanishesBelowDegree_pderiv (vanishesBelowDegree_T R hr) j) _ e (by omega),
    vanishesBelowDegree_T R (vanishesBelowDegree_mul₂ (vanishesBelowDegree_pderiv hr 0) _) e (by omega)]

theorem mulGroupLawSeries_some :
    (1 + X (some 0)) * pderiv (R := R) (some 0) (mulGroupLawSeries R) = 1 + mulGroupLawSeries R := by
  simp [mulGroupLawSeries, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne]
  ring

theorem mulGroupLawSeries_none :
    (1 + X none) * pderiv (R := R) none (mulGroupLawSeries R) = 1 + mulGroupLawSeries R := by
  simp [mulGroupLawSeries, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne]
  ring

def coeffInSecondVar (n : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) : MvPowerSeries (Fin 1) R :=
  coeff (Finsupp.single 0 n) (renameUnitToFinOne (MvPowerSeries (Fin 1) R) (optionEquivLeft (Fin 1) R F))

theorem coeffInSecondVar_coeff (n k : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeff (Finsupp.single 0 k) (coeffInSecondVar R n F) = coeff ((Finsupp.single 0 k).optionElim n) F := by
  rw [coeffInSecondVar, coeff_renameUnitToFinOne, ← coeff_coeff_optionEquivLeft]
  rfl

theorem coeffInSecondVar_taylor (n : ℕ) (f : MvPowerSeries (Fin 1) R) :
    coeffInSecondVar R n (mulGroupLawSubst R f) = coeff (Finsupp.single 0 n) (mulTaylorMap R f) :=
  rfl

theorem coeffInSecondVar_pderiv (n : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R n (pderiv (R := R) (some 0) F) = pderiv (R := R) 0 (coeffInSecondVar R n F) := by
  ext K
  obtain ⟨k, rfl⟩ : ∃ k, K = Finsupp.single 0 k := ⟨K 0, finOne_eq_single_apply_zero K⟩
  rw [coeffInSecondVar_coeff, coeff_pderiv, coeff_pderiv, ← Finsupp.single_add, coeffInSecondVar_coeff]
  have e : (Finsupp.single (0 : Fin 1) k).optionElim n + Finsupp.single (some 0) 1 =
      (Finsupp.single (0 : Fin 1) (k + 1)).optionElim n := by
    ext i
    rcases i with _ | i
    · simp
    · rw [Subsingleton.elim i 0]
      simp
  rw [e]
  simp

theorem coeffInSecondVar_mul (n : ℕ) (F : MvPowerSeries (Option (Fin 1)) R) :
    coeffInSecondVar R n ((1 + X (some 0)) * F) = (1 + X 0) * coeffInSecondVar R n F := by
  have hc : renameUnitToFinOne (MvPowerSeries (Fin 1) R)
      (optionEquivLeft (Fin 1) R (1 + X (some 0))) = C (1 + X 0) := by
    rw [map_add, map_one, optionEquivLeft_X_some, map_add, map_one, map_add, map_one]
    congr 1
    exact renameUnitToFinOne_C _ _
  rw [coeffInSecondVar, map_mul, map_mul, hc, coeff_C_mul]
  rfl

theorem mulTaylor_comm_invariantDerivation (f : MvPowerSeries (Fin 1) R) (I : Fin 1 →₀ ℕ) :
    coeff I (mulTaylorMap R ((1 + X 0) * pderiv (R := R) 0 f)) =
      (1 + X 0) * pderiv (R := R) 0 (coeff I (mulTaylorMap R f)) := by
  obtain ⟨n, rfl⟩ : ∃ n, I = Finsupp.single 0 n := ⟨I 0, finOne_eq_single_apply_zero I⟩
  rw [← coeffInSecondVar_taylor, ← coeffInSecondVar_taylor, ← one_add_X_mul_pderiv_chain_rule R (some 0) (mulGroupLawSeries_some R) f,
    coeffInSecondVar_mul, coeffInSecondVar_pderiv]

end Chain

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
