import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Commutation.Anticommutation

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCommutation
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem long_core (hR : Rel R n) (hT : Rot R n d) (i j : Fin n) (hij : i ≠ j) (s : R) (u : SpinorGL R n)
    (hu : u.val = 1 + (s • ga R (i, true)) * ga R (j, true)) (τ : ℤ) (hw : wt τ (i, false) + wt τ (j, false) = 0)
    (b : Option (Fin n × Bool)) (y : R) (hP : IsPositiveRoot d τ (i, false) b) : u * ro (i, false) b y * u⁻¹ ∈ PositiveRootMonoid R n d τ := by
  set p := s • ga R (i, true) with hp
  set r := ga R (j, true) with hr
  set A := y • ga R (i, false) with hA
  set r' := (y * s) • ga R (j, true) with hr'
  have hrr : r * r = 0 := gaa hR _
  have hpr : Anticommute₂ p r := (cliffordGenerator_anticommute hR _ _ (Or.inl hij)).sl s
  have hc : (A * p + p * A) * r = r' := by
    rw [hA, hp, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s y, ← smul_add, cliffordGenerator_anticommutator_eq_one hR i, smul_mul_assoc, one_mul]
  have hrA : Anticommute₂ r A := (cliffordGenerator_anticommute hR _ _ (Or.inl hij.symm)).sr y
  have h0 : r' * (p * r) = -0 := by
    rw [hr', smul_mul_assoc, ← mul_assoc, hpr.symm, neg_mul, mul_assoc, hrr, mul_zero, neg_zero, smul_zero]
  have hmA : u.val * A = (A - r') * u.val := by
    have := move hc hrA h0 (zero_mul _)
    rwa [sub_zero, ← hu] at this
  have hfix : ∀ g : SpinorMatrix R n, Anticommute₂ p g → Anticommute₂ r g → u.val * g = g * u.val := fun g h1 h2 => by
    rw [hu]; exact one_add_mul_comm_of_anticomm h1 h2
  have hwj : wt τ (j, true) = wt τ (i, false) := by rw [wt_t]; linarith
  cases b with
  | none =>
    have hd : d = true := hP.1
    have hpos : 0 < wt τ (i, false) := by simpa [Option.elim] using hP.2
    have P2 : IsPositiveRoot d τ (j, true) none := ⟨hd, by simpa [Option.elim, hwj] using hpos⟩
    have P3 : IsPositiveRoot d τ (i, false) (some (j, true)) := ⟨hij.symm, by simp only [Option.elim, hwj]; linarith⟩
    have hB : u.val * pM R n = pM R n * u.val := hfix _ ((gap hR _).symm.sl s) (gap hR _).symm
    rw [concl u _ (ro (i, false) none y * ro (j, true) none (-(y * s)) * ro (i, false) (some (j, true)) (-(y * (y * s)))) ?_]
    · exact mul_mem (mul_mem (rootElement_mem_positiveRootMonoid hP _) (rootElement_mem_positiveRootMonoid P2 _)) (rootElement_mem_positiveRootMonoid P3 _)
    · rw [Units.val_mul, Units.val_mul, rootElement_val hT hP.1, rootElement_val hT P2.1, rootElement_val hT P3.1]
      have e := mul_one_add_mul_of_intertwines hmA hB
      have hAA : A * A = 0 := by rw [hA, smul_mul_smul_comm, gaa hR, smul_zero]
      have hr2 : r' * r' = 0 := by rw [hr', smul_mul_smul_comm, gaa hR, smul_zero]
      rw [one_add_sub_mul_eq_prod_of_anticomm hAA hr2 hR.pm.1 ((gap hR _).sr _) ((gap hR _).sr _) ((cliffordGenerator_anticommute hR _ _ (Or.inl hij)).sl y |>.sr _)] at e
      have e2 : (-A) * r' = (-(y * (y * s))) • ga R (i, false) * ga R (j, true) := by
        rw [hA, hr', neg_mul, smul_mul_smul_comm, neg_smul, neg_mul, smul_mul_assoc]
      have e3 : -r' = (-(y * s)) • ga R (j, true) := by rw [hr', neg_smul]
      rw [e2, e3] at e
      exact e
  | some c =>
    have hci : c.1 ≠ i := hP.1
    have hpos : 0 < wt τ (i, false) + wt τ c := hP.2
    by_cases hcj : c.1 = j
    · obtain ⟨k, t⟩ := c
      simp only at hcj
      subst hcj
      cases t
      · exfalso; linarith
      · have hB : u.val * r = r * u.val := hfix _ hpr (Anticommute₂.of_zero hrr)
        rw [concl u _ (ro (i, false) (some (k, true)) y) ?_]
        · exact rootElement_mem_positiveRootMonoid hP _
        · rw [rootElement_val hT hP.1]
          have e := mul_one_add_mul_of_intertwines hmA hB
          rw [sub_mul, show r' * r = 0 by rw [hr', smul_mul_assoc, hrr, smul_zero], sub_zero] at e
          exact e
    · have hB : u.val * ga R c = ga R c * u.val :=
        hfix _ ((cliffordGenerator_anticommute hR _ _ (Or.inl hci.symm)).sl s) (cliffordGenerator_anticommute hR _ _ (Or.inl (Ne.symm hcj)))
      have P2 : IsPositiveRoot d τ (j, true) (some c) := ⟨hcj, by simp only [Option.elim, hwj]; exact hpos⟩
      rw [concl u _ (ro (i, false) (some c) y * ro (j, true) (some c) (-(y * s))) ?_]
      · exact mul_mem (rootElement_mem_positiveRootMonoid hP _) (rootElement_mem_positiveRootMonoid P2 _)
      · rw [Units.val_mul, rootElement_val hT hP.1, rootElement_val hT P2.1]
        have e := mul_one_add_mul_of_intertwines hmA hB
        have e3 : -r' = (-(y * s)) • ga R (j, true) := by rw [hr', neg_smul]
        have e4 : 1 + (A - r') * ga R c = (1 + A * ga R c) * (1 + (-r') * ga R c) := by
          rw [sub_eq_add_neg, add_mul]
          exact one_add_add_eq_mul_of_mul_eq_zero (mul_mul_mul_eq_zero_of_right_anticomm (gaa hR c) ((cliffordGenerator_anticommute hR _ _ (Or.inl hcj)).sr _ |>.nr))
        rw [e4, e3] at e
        exact e

end GeneralLinearForms.Proofs₂.SpinorCommutation
