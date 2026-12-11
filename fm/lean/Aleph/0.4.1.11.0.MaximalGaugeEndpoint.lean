/-!
# Maximal-symmetry endpoint on a supplied norm

Source: `atlas/papers/003_projection_obstruction/030_m_compatible_gauge_classification`,
Lemma 4.1 and Corollary 2 (`gs001_l002_01`, `gs001_l002_02`, `gs001_l002_04`,
`gs001_l002_06`). The paper states these for a real normed space, with a
norming functional and, in the last file, Hahn–Banach. This module keeps the
finite reading: a natural-number norm, an endomorphism action, and an explicit
norming hypothesis.

`direction_independence` is the two-sided comparison: a contraction sending a
unit to another unit cannot raise the gauge, so the two unit values agree.
`gauge_proportional_of_split` turns that constancy into `j x = j u0 * norm x`
when every vector splits as a scale of a unit, or has norm zero.
`uniform_weight_of_orbit` is the single-orbit weight conclusion: invariance
along a supplied base edge forces one weight.
`second_axis_has_no_unit_split` is the witness that the split hypothesis is
not free. The point `(0, 1)` is not a scale of the only unit of `p.1 + 2 * p.2`.

The real Hahn–Banach discharge stays in
`ProjectionObstruction.GaugeClassificationMathlib`.

AuthorityEffect: None.

Terms: the norm, the gauge, the endomorphism action, the scale, and the orbit
relation are supplied.
-/

namespace Aleph.MaximalGaugeEndpoint

theorem direction_independence
    {V Endo : Type}
    (norm j : V → Nat)
    (apply : Endo → V → V)
    (opNorm : Endo → Nat)
    (h_compat : ∀ (T : Endo) (x : V), j (apply T x) ≤ opNorm T * j x)
    (h_norming : ∀ u v : V, norm u = 1 → norm v = 1 →
      ∃ T : Endo, opNorm T ≤ 1 ∧ apply T u = v) :
    ∀ u v : V, norm u = 1 → norm v = 1 → j u = j v := by
  intro u v hu hv
  have h_le : ∀ u v : V, norm u = 1 → norm v = 1 → j v ≤ j u := by
    intro u v hu hv
    rcases h_norming u v hu hv with ⟨T, hT, hTu⟩
    have hc := h_compat T u
    rw [hTu] at hc
    have hmul : opNorm T * j u ≤ 1 * j u := Nat.mul_le_mul_right (j u) hT
    omega
  exact Nat.le_antisymm (h_le v u hv hu) (h_le u v hu hv)

theorem gauge_proportional_of_split
    {V : Type}
    (norm j : V → Nat)
    (scale : Nat → V → V)
    (u0 : V)
    (_hu0 : norm u0 = 1)
    (hconst : ∀ u, norm u = 1 → j u = j u0)
    (hhom : ∀ a u, j (scale a u) = a * j u)
    (hsplit : ∀ x, ∃ ux, x = scale (norm x) ux ∧ (norm x = 0 ∨ norm ux = 1)) :
    ∀ x, j x = j u0 * norm x := by
  intro x
  rcases hsplit x with ⟨ux, hx, hux⟩
  calc
    j x = j (scale (norm x) ux) := congrArg j hx
    _ = norm x * j ux := hhom (norm x) ux
    _ = j u0 * norm x := by
      cases hux with
      | inl hz =>
        rw [hz, Nat.zero_mul, Nat.mul_zero]
      | inr hu =>
        rw [hconst ux hu, Nat.mul_comm]

theorem uniform_weight_of_orbit
    {Edge : Type}
    (SameOrbit : Edge → Edge → Prop)
    (w : Edge → Nat)
    (e0 : Edge)
    (orbit : ∀ e, SameOrbit e e0)
    (invariance : ∀ e1 e2, SameOrbit e1 e2 → w e1 = w e2) :
    ∀ e, w e = w e0 :=
  fun e => invariance e e0 (orbit e)

def axisNorm (p : Nat × Nat) : Nat := p.1 + 2 * p.2

def axisGauge (p : Nat × Nat) : Nat := p.1 + p.2

def axisScale (k : Nat) (p : Nat × Nat) : Nat × Nat := (k * p.1, k * p.2)

theorem axis_only_unit (p : Nat × Nat) (hp : axisNorm p = 1) : p = (1, 0) := by
  cases p with
  | mk a b =>
    have : a + 2 * b = 1 := hp
    have hb : b = 0 := by omega
    have ha : a = 1 := by omega
    simp [hb, ha]

theorem second_axis_has_no_unit_split :
    axisNorm (1, 0) = 1 ∧
      axisGauge (0, 1) ≠ axisGauge (1, 0) * axisNorm (0, 1) ∧
      ∀ u, axisNorm u = 1 → (0, 1) ≠ axisScale (axisNorm (0, 1)) u := by
  refine ⟨rfl, by decide, ?_⟩
  intro u hu hsplit
  have hu1 : u = (1, 0) := axis_only_unit u hu
  rw [hu1] at hsplit
  have hn : axisNorm (0, 1) = 2 := by decide
  rw [hn, axisScale] at hsplit
  injection hsplit with h0 _h1
  omega

#print axioms direction_independence
#print axioms gauge_proportional_of_split
#print axioms uniform_weight_of_orbit
#print axioms second_axis_has_no_unit_split

end Aleph.MaximalGaugeEndpoint
