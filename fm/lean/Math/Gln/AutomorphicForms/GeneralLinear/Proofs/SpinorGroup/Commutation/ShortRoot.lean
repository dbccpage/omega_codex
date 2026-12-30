import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Commutation.LongRoot

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCommutation
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem short_e (hR : Rel R n) (hT : Rot R n d) (hd : d = true) (i : Fin n) (s : R) (u : SpinorGL R n)
    (hu : u.val = 1 + (s • ga R (i, true)) * pM R n) (τ : ℤ) (hw : wt τ (i, false) = 0)
    (c : Fin n × Bool) (y : R) (hP : IsPositiveRoot d τ (i, false) (some c)) : u * ro (i, false) (some c) y * u⁻¹ ∈ PositiveRootMonoid R n d τ := by
  set p := s • ga R (i, true) with hp
  set E := pM R n with hE
  set A := y • ga R (i, false) with hA
  set E' := (y * s) • pM R n with hE'
  set q := (y * s * s) • ga R (i, true) with hq
  set C := ga R c with hC
  have hci : c.1 ≠ i := hP.1
  have hpos : 0 < wt τ c := by
    have : 0 < wt τ (i, false) + wt τ c := hP.2
    linarith
  have hEp : Anticommute₂ E p := (gap hR _).sr s
  have hc : (A * p + p * A) * E = E' := by
    rw [hA, hp, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s y, ← smul_add, cliffordGenerator_anticommutator_eq_one hR i, smul_mul_assoc, one_mul]
  have h1 : E' * (p * E) = -q := by
    rw [hE', smul_mul_assoc, ← mul_assoc, hEp, neg_mul, mul_assoc, hR.pm.1, mul_one, smul_neg, hp, smul_smul]
  have h0 : q * (p * E) = 0 := by
    rw [← mul_assoc, hq, hp, smul_mul_smul_comm, gaa hR, smul_zero, zero_mul]
  have hmA : u.val * A = (A - E' - q) * u.val := by
    have := move hc ((gap hR _).sr y) h1 h0
    rwa [← hu] at this
  have hB : u.val * C = C * u.val := by
    rw [hu]; exact one_add_mul_comm_of_anticomm ((cliffordGenerator_anticommute hR _ _ (Or.inl hci.symm)).sl s) (gap hR _)
  have P2 : IsPositiveRoot d τ c none := ⟨hd, by simpa [Option.elim] using hpos⟩
  have P3 : IsPositiveRoot d τ (i, true) (some c) := ⟨hci, by simp only [Option.elim, wt_t, hw]; linarith⟩
  have hCC : C * C = 0 := gaa hR c
  have hCE : Anticommute₂ C E' := (gap hR c).symm.sr _
  have hCq : Anticommute₂ C q := (cliffordGenerator_anticommute hR _ _ (Or.inl hci)).sr _
  rw [concl u _ (ro (i, false) (some c) y * ro c none (y * s) * ro (i, true) (some c) (-(y * s * s))) ?_]
  · exact mul_mem (mul_mem (rootElement_mem_positiveRootMonoid hP _) (rootElement_mem_positiveRootMonoid P2 _)) (rootElement_mem_positiveRootMonoid P3 _)
  · rw [Units.val_mul, Units.val_mul, rootElement_val hT hP.1, rootElement_val hT P2.1, rootElement_val hT P3.1]
    have e := mul_one_add_mul_of_intertwines hmA hB
    have e4 : 1 + (A - E' - q) * C = (1 + A * C) * (1 + (-E') * C) * (1 + (-q) * C) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, add_mul]
      exact one_add_add_add_eq_mul_of_mul_eq_zero (mul_mul_mul_eq_zero_of_right_anticomm hCC hCE.nr) (mul_mul_mul_eq_zero_of_right_anticomm hCC hCq.nr) (mul_mul_mul_eq_zero_of_right_anticomm hCC hCq.nr)
    have e2 : (-E') * C = ((y * s) • C) * E := by
      rw [neg_mul, ← hCE, hE', mul_smul_comm, smul_mul_assoc]
    have e3 : -q = (-(y * s * s)) • ga R (i, true) := by rw [hq, neg_smul]
    rw [e4, e2, e3] at e
    exact e

theorem short_eps (hR : Rel R n) (hT : Rot R n d) (i : Fin n) (s : R) (u : SpinorGL R n)
    (hu : u.val = 1 + (s • ga R (i, true)) * pM R n) (τ : ℤ) (hw : wt τ (i, false) = 0)
    (a : Fin n × Bool) (hai : a.1 ≠ i) (y : R) (hP : IsPositiveRoot d τ a none) : u * ro a none y * u⁻¹ ∈ PositiveRootMonoid R n d τ := by
  set p := s • ga R (i, true) with hp
  set E := pM R n with hE
  set A := y • ga R a with hA
  have hpos : 0 < wt τ a := by simpa [Option.elim] using hP.2
  have hmA : u.val * A = A * u.val := by
    apply smul_comm'
    rw [hu]; exact one_add_mul_comm_of_anticomm ((cliffordGenerator_anticommute hR _ _ (Or.inl hai.symm)).sl s) (gap hR _)
  have hmE : u.val * E = (E + (p + p)) * u.val := by
    rw [hu]
    exact moveEps hR.pm.1 ((gap hR _).sr s) (by rw [hp, smul_mul_smul_comm, gaa hR, smul_zero])
  have P2 : IsPositiveRoot d τ a (some (i, true)) := ⟨hai.symm, by simp only [Option.elim, wt_t, hw]; linarith⟩
  have hAA : A * A = 0 := by rw [hA, smul_mul_smul_comm, gaa hR, smul_zero]
  rw [concl u _ (ro a none y * ro a (some (i, true)) (y * (s + s))) ?_]
  · exact mul_mem (rootElement_mem_positiveRootMonoid hP _) (rootElement_mem_positiveRootMonoid P2 _)
  · rw [Units.val_mul, rootElement_val hT hP.1, rootElement_val hT P2.1]
    have e := mul_one_add_mul_of_intertwines hmA hmE
    have e4 : 1 + A * (E + (p + p)) = (1 + A * E) * (1 + A * (p + p)) := by
      rw [mul_add]
      exact one_add_add_eq_mul_of_mul_eq_zero (mul_mul_mul_eq_zero_of_left_anticomm hAA ((gap hR _).sr y))
    have e2 : A * (p + p) = ((y * (s + s)) • ga R a) * ga R (i, true) := by
      rw [hp, ← add_smul, hA, smul_mul_smul_comm, smul_mul_assoc]
    rw [e4, e2] at e
    exact e

theorem ne_flip {a : Fin n × Bool} {i : Fin n} (h : a ≠ (i, false)) : ((i, true) : Fin n × Bool).1 ≠ a.1 ∨ ((i, true) : Fin n × Bool).2 = a.2 := by
  obtain ⟨k, t⟩ := a
  cases t
  · left
    intro e
    simp only at e
    exact h (by rw [e])
  · right; rfl

end GeneralLinearForms.Proofs₂.SpinorCommutation
