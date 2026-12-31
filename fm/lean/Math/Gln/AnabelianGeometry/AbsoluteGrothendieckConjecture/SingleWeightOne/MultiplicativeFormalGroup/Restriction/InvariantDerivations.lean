import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem coeff_X_mul_eq_ite_single_le {g : ℕ} (i : Fin g) (h : MvPowerSeries (Fin g) Cp) (d : Fin g →₀ ℕ) :
    coeff d (X i * h) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) h else 0 := by
  rw [X_def, coeff_monomial_mul, one_mul]

theorem eq_of_constantCoeff_eq_of_invariant_deriv_eq {g : ℕ} {c : Fin g → Cp} {F H : MvPowerSeries (Fin g) Cp}
    (hcc : constantCoeff F = constantCoeff H)
    (hF : ∀ i, (1 + X i) * pderiv (R := Cp) i F = C (c i) * F)
    (hH : ∀ i, (1 + X i) * pderiv (R := Cp) i H = C (c i) * H) : F = H := by
  set D := F - H with hDdef
  have hD : ∀ i, (1 + X i) * pderiv (R := Cp) i D = C (c i) * D := by
    intro i
    rw [hDdef, map_sub, mul_sub, hF, hH, mul_sub]
  have key : ∀ N : ℕ, ∀ e : Fin g →₀ ℕ, e.degree ≤ N → coeff e D = 0 := by
    intro N
    induction N with
    | zero =>
      intro e he
      have : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
      subst this
      rw [coeff_zero_eq_constantCoeff_apply, hDdef, map_sub, hcc, sub_self]
    | succ N ih =>
      intro e he
      by_cases hle : e.degree ≤ N
      · exact ih e hle
      obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
        by_contra hne
        push Not at hne
        have : e = 0 := Finsupp.ext hne
        subst this
        simp at hle
      set d := e - Finsupp.single i 1 with hd
      have hed : e = d + Finsupp.single i 1 := by
        rw [hd]
        ext k
        by_cases hk : k = i
        · subst hk; simp; omega
        · simp [Ne.symm hk]
      have hdeg : d.degree ≤ N := by
        have := congrArg Finsupp.degree hed
        rw [map_add, Finsupp.degree_single] at this
        omega
      have h1 := congrArg (coeff d) (hD i)
      rw [add_mul, one_mul, map_add, coeff_pderiv, ← hed, coeff_X_mul_eq_ite_single_le, coeff_C_mul,
        ih d hdeg, mul_zero] at h1
      have h2 : (if Finsupp.single i 1 ≤ d then
          coeff (d - Finsupp.single i 1) (pderiv (R := Cp) i D) else 0) = 0 := by
        split_ifs with hs
        · rw [coeff_pderiv]
          have : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le hs
          rw [this, ih d hdeg, zero_mul]
        · rfl
      rw [h2, add_zero] at h1
      have hne : ((d i : Cp) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d i)
      exact (mul_eq_zero.mp h1).resolve_right hne
  ext e
  have := key e.degree e le_rfl
  rw [hDdef, map_sub, sub_eq_zero] at this
  exact this

theorem restriction_pderiv_log (i k : Fin S.g) :
    pderiv (R := Cp) i (logOnePlusVar S k) =
      subst (fun _ : Fin 1 => (X k : S.PS)) (pderiv (R := Cp) 0 (mulFormalLog (Cp := Cp))) *
        pderiv (R := Cp) i (X k : S.PS) := by
  rw [logOnePlusVar, restriction_chain (hasSubst_Xi S k) (fun _ => constantCoeff_X k),
    Fin.sum_univ_one]

theorem th_log (i k : Fin S.g) :
    (1 + X i) * pderiv (R := Cp) i (logOnePlusVar S k) = if i = k then 1 else 0 := by
  rw [restriction_pderiv_log]
  split_ifs with hik
  · subst hik
    rw [pderiv_X_self, mul_one]
    have h := mulInvariantDerivation_log (Cp := Cp)
    rw [mulInvariantDerivation_apply] at h
    have h2 := congrArg (subst (fun _ : Fin 1 => (X i : S.PS))) h
    rw [subst_mul (hasSubst_Xi S i), subst_add (hasSubst_Xi S i),
      subst_X (hasSubst_Xi S i)] at h2
    have h1 : subst (fun _ : Fin 1 => (X i : S.PS)) (1 : MvPowerSeries (Fin 1) Cp) = 1 := by
      rw [← coe_substAlgHom (hasSubst_Xi S i), map_one]
    rw [h1] at h2
    exact h2
  · rw [pderiv_X_of_ne (Ne.symm hik), mul_zero, mul_zero]

theorem th_Y (i j : Fin S.g) :
    (1 + X i) * pderiv (R := Cp) i (multLeafLogCoord S hgh j) = C (multLeafLinMatrixInv S hgh j i) := by
  rw [multLeafLogCoord, map_sum, Finset.mul_sum]
  simp_rw [Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [mul_left_comm, th_log, if_pos rfl, mul_one]
  · intro k _ hki
    rw [mul_left_comm, th_log, if_neg (Ne.symm hki), mul_zero]
  · simp

theorem th_expLin (n : ℕ) (lam : Fin S.g → Cp) (i : Fin S.g) :
    (1 + X i) * pderiv (R := Cp) i (subst (scaledLogFamily S hgh n) (S.expLin lam)) =
      C ((p : Cp) ^ n * ∑ j, lam j * multLeafLinMatrixInv S hgh j i) *
        subst (scaledLogFamily S hgh n) (S.expLin lam) := by
  rw [restriction_chain (hasSubst_scaledLogFamily S hgh n) (scaledLogFamily_const S hgh n), Finset.mul_sum]
  simp_rw [AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_pderiv_exp, subst_mul (hasSubst_scaledLogFamily S hgh n), subst_C,
    scaledLogFamily, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
  have : ∀ j, (1 + X i) * (C (lam j) * subst (scaledLogFamily S hgh n) (S.expLin lam) *
      (C ((p : Cp) ^ n) * pderiv (R := Cp) i (multLeafLogCoord S hgh j))) =
      C ((p : Cp) ^ n * (lam j * multLeafLinMatrixInv S hgh j i)) * subst (scaledLogFamily S hgh n) (S.expLin lam) := by
    intro j
    rw [show (1 + X i) * (C (lam j) * subst (scaledLogFamily S hgh n) (S.expLin lam) *
      (C ((p : Cp) ^ n) * pderiv (R := Cp) i (multLeafLogCoord S hgh j))) =
      C (lam j) * C ((p : Cp) ^ n) * ((1 + X i) * pderiv (R := Cp) i (multLeafLogCoord S hgh j)) *
        subst (scaledLogFamily S hgh n) (S.expLin lam) by ring, th_Y, ← map_mul, ← map_mul]
    ring_nf
  simp_rw [this, ← Finset.sum_mul, ← map_sum, Finset.mul_sum]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
