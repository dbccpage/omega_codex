import Init.Omega

/-
Paper 000, Tier 1: filled-triangle replay certificate.

Vertices carry integer potentials f0,f1,f2.  Edges are ordered as
(01,12,02), with the coboundary

  d0 f = (f1 - f0, f2 - f1, f2 - f0)

and the worked defect delta = (1,1,0).  The residual
delta - d0 f has closure charge 2 for every potential f, so its
l1 mass is at least 2 by the integer triangle inequality.
-/

def l000_triangle_d0_01 (f0 f1 : Int) : Int := f1 - f0

def l000_triangle_d0_12 (f1 f2 : Int) : Int := f2 - f1

def l000_triangle_d0_02 (f0 f2 : Int) : Int := f2 - f0

def l000_triangle_residual01 (f0 f1 : Int) : Int := 1 - (f1 - f0)

def l000_triangle_residual12 (f1 f2 : Int) : Int := 1 - (f2 - f1)

def l000_triangle_residual02 (f0 f2 : Int) : Int := 0 - (f2 - f0)

def l000_triangle_l1_residual (f0 f1 f2 : Int) : Nat :=
  (l000_triangle_residual01 f0 f1).natAbs
    + (l000_triangle_residual12 f1 f2).natAbs
    + (l000_triangle_residual02 f0 f2).natAbs

def l000_triangle_closure (x01 x12 x02 : Int) : Int :=
  x01 + x12 - x02

def l000_triangle_phi_dot (x01 x12 x02 : Int) : Int :=
  1 * x01 + 1 * x12 + (-1) * x02

theorem triangle_replay_closure_constant (f0 f1 f2 : Int) :
    l000_triangle_closure
      (l000_triangle_residual01 f0 f1)
      (l000_triangle_residual12 f1 f2)
      (l000_triangle_residual02 f0 f2) = 2 := by
  simp [
    l000_triangle_closure,
    l000_triangle_residual01,
    l000_triangle_residual12,
    l000_triangle_residual02,
  ]
  omega

theorem triangle_d1_d0_eq_zero (f0 f1 f2 : Int) :
    l000_triangle_closure
      (l000_triangle_d0_01 f0 f1)
      (l000_triangle_d0_12 f1 f2)
      (l000_triangle_d0_02 f0 f2) = 0 := by
  simp only [
    l000_triangle_closure,
    l000_triangle_d0_01,
    l000_triangle_d0_12,
    l000_triangle_d0_02,
  ]
  omega

theorem triangle_d1_delta_eq_two :
    l000_triangle_closure 1 1 0 = 2 := by
  rfl

theorem triangle_gamma2_eq_two :
    (l000_triangle_closure 1 1 0).natAbs = 2 := by
  rfl

theorem triangle_l1_dominates_closure (x y z : Int) :
    (x + y - z).natAbs ≤ x.natAbs + y.natAbs + z.natAbs := by
  have htri1 : (x + y - z).natAbs ≤ (x + y).natAbs + z.natAbs := by
    change (x + y + -z).natAbs ≤ (x + y).natAbs + z.natAbs
    simpa [Int.natAbs_neg] using Int.natAbs_add_le (x + y) (-z)
  have htri2 : (x + y).natAbs ≤ x.natAbs + y.natAbs :=
    Int.natAbs_add_le x y
  exact Nat.le_trans htri1 (Nat.add_le_add_right htri2 z.natAbs)

theorem triangle_primal_witness_l1_eq_two :
    l000_triangle_l1_residual 0 1 0 = 2 := by
  rfl

theorem triangle_dual_pairing_eq_two :
    1 * 1 + 1 * 1 + (-1) * 0 = (2 : Int) := by
  rfl

theorem triangle_dual_witness_divergence_free (f0 f1 f2 : Int) :
    l000_triangle_phi_dot
      (l000_triangle_d0_01 f0 f1)
      (l000_triangle_d0_12 f1 f2)
      (l000_triangle_d0_02 f0 f2) = 0 := by
  simp [
    l000_triangle_phi_dot,
    l000_triangle_d0_01,
    l000_triangle_d0_12,
    l000_triangle_d0_02,
  ]
  omega

theorem triangle_dual_witness_linf_le_one :
    (1 : Int).natAbs ≤ 1
      ∧ (1 : Int).natAbs ≤ 1
      ∧ (-1 : Int).natAbs ≤ 1 := by
  exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩

theorem triangle_dual_witness_linf_eq_one :
    (1 : Int).natAbs = 1
      ∧ (1 : Int).natAbs = 1
      ∧ (-1 : Int).natAbs = 1 := by
  exact ⟨rfl, rfl, rfl⟩

theorem triangle_defect_lower_bound (f0 f1 f2 : Int) :
    2 ≤ l000_triangle_l1_residual f0 f1 f2 := by
  let x := l000_triangle_residual01 f0 f1
  let y := l000_triangle_residual12 f1 f2
  let z := l000_triangle_residual02 f0 f2
  have hclosure : x + y - z = 2 := by
    simpa [x, y, z, l000_triangle_closure] using
      triangle_replay_closure_constant f0 f1 f2
  have habs : (x + y - z).natAbs = 2 := by
    rw [hclosure]
    rfl
  have htri : (x + y - z).natAbs ≤ x.natAbs + y.natAbs + z.natAbs :=
    triangle_l1_dominates_closure x y z
  have hmain : 2 ≤ x.natAbs + y.natAbs + z.natAbs := by
    rw [← habs]
    exact htri
  simpa [l000_triangle_l1_residual, x, y, z] using hmain

/-- R_cl = Γ₂/Φ₁ = 1 for the worked triangle, encoded division-free as
    Γ₂ = Φ₁ (both sides the certified value 2). -/
theorem triangle_rcl_eq_one :
    (l000_triangle_closure 1 1 0).natAbs = l000_triangle_l1_residual 0 1 0 := by
  rfl

theorem triangle_replay_certificate :
    l000_triangle_l1_residual 0 1 0 = 2
      ∧ 1 * 1 + 1 * 1 + (-1) * 0 = (2 : Int)
      ∧ (∀ f0 f1 f2 : Int,
        l000_triangle_phi_dot
          (l000_triangle_d0_01 f0 f1)
          (l000_triangle_d0_12 f1 f2)
          (l000_triangle_d0_02 f0 f2) = 0)
      ∧ ((1 : Int).natAbs ≤ 1
        ∧ (1 : Int).natAbs ≤ 1
        ∧ (-1 : Int).natAbs ≤ 1)
      ∧ (∀ f0 f1 f2 : Int, 2 ≤ l000_triangle_l1_residual f0 f1 f2) := by
  exact ⟨triangle_primal_witness_l1_eq_two, triangle_dual_pairing_eq_two,
    triangle_dual_witness_divergence_free, triangle_dual_witness_linf_le_one,
    triangle_defect_lower_bound⟩

#print axioms triangle_replay_closure_constant
#print axioms triangle_d1_d0_eq_zero
#print axioms triangle_d1_delta_eq_two
#print axioms triangle_gamma2_eq_two
#print axioms triangle_dual_witness_linf_eq_one
#print axioms triangle_rcl_eq_one
#print axioms triangle_l1_dominates_closure
#print axioms triangle_dual_witness_divergence_free
#print axioms triangle_dual_witness_linf_le_one
#print axioms triangle_defect_lower_bound
#print axioms triangle_replay_certificate
