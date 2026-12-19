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


/-! ## Wave 2 (papers 030/040): maximal versus greatest, compat closure

AuthorityEffect: None.  Finite/abstract residue only: no Hahn-Banach,
Haar measure, Minkowski correspondence, or continuum `SO(k)` is imported.
"Maximal symmetry" in 030 is the *greatest* monoid `M = End_b(V)`;
order reversal then gives the *least* admissible gauge class.  A maximal
admissible class need not be greatest, and need not be unique. -/

/-- Greatest symmetry monoid gives the least gauge class: any antitone
assignment `GaugeClass` (030 Corollary 1 order reversal, as hypothesis)
sends a monoid containing every other to a class contained in every
other.  This is a statement about the greatest monoid, not about a
maximal gauge. -/
theorem greatest_monoid_least_gauge_class {Monoid Gauge : Type}
    (GaugeClass : Monoid → Gauge → Prop) (Sub : Monoid → Monoid → Prop)
    (antitone : ∀ {M₁ M₂ : Monoid}, Sub M₁ M₂ →
      ∀ j : Gauge, GaugeClass M₂ j → GaugeClass M₁ j)
    (Mtop : Monoid) (greatest : ∀ M : Monoid, Sub M Mtop)
    (M : Monoid) (j : Gauge) (hj : GaugeClass Mtop j) :
    GaugeClass M j :=
  antitone (greatest M) j hj

/-- Maximal admissible families need not be greatest, and there need
not be a greatest admissible family at all.  Admissibility here is
"not both marks"; the two singleton families are each maximal,
incomparable, and no admissible family contains both.  Hence
"maximal" cannot be promoted to "greatest" (030 endpoint language
must keep the two apart). -/
theorem maximal_admissible_not_greatest :
    ∃ (Adm : (Bool → Prop) → Prop) (F G : Bool → Prop),
      Adm F ∧ Adm G ∧
      (∀ H : Bool → Prop, Adm H → (∀ x, F x → H x) → ∀ x, H x → F x) ∧
      (∀ H : Bool → Prop, Adm H → (∀ x, G x → H x) → ∀ x, H x → G x) ∧
      ¬ (∀ x, G x → F x) ∧
      ¬ ∃ H : Bool → Prop, Adm H ∧ (∀ x, F x → H x) ∧ (∀ x, G x → H x) := by
  refine ⟨fun H => ¬ (H true ∧ H false), fun x => x = true,
    fun x => x = false, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact Bool.noConfusion h.2
  · intro h; exact Bool.noConfusion h.1
  · intro H hH hFH x hx
    cases x with
    | true => rfl
    | false => exact absurd ⟨hFH true rfl, hx⟩ hH
  · intro H hH hGH x hx
    cases x with
    | false => rfl
    | true => exact absurd ⟨hx, hGH false rfl⟩ hH
  · intro h; exact Bool.noConfusion (h false rfl)
  · rintro ⟨H, hH, hF, hG⟩
    exact hH ⟨hF true rfl, hG false rfl⟩

/-- M-compatibility (030 condition 4, in the inline form used by
`direction_independence`) is closed under composition when the
outer declared bound is nonnegative.  The composite bound is the
product bound; identifying it with a declared bound for a composite
monoid element additionally needs submultiplicativity of `opNorm`,
which compatibility for generators alone does not give. -/
theorem compat_comp {V Endo : Type} (j : V → Int)
    (apply : Endo → V → V) (opNorm : Endo → Int)
    (hcompat : ∀ (T : Endo) (x : V), j (apply T x) ≤ opNorm T * j x)
    (S T : Endo) (hS : 0 ≤ opNorm S) (x : V) :
    j (apply S (apply T x)) ≤ (opNorm S * opNorm T) * j x := by
  calc j (apply S (apply T x)) ≤ opNorm S * j (apply T x) :=
        hcompat S (apply T x)
    _ ≤ opNorm S * (opNorm T * j x) :=
        Int.mul_le_mul_of_nonneg_left (hcompat T x) hS
    _ = (opNorm S * opNorm T) * j x := (Int.mul_assoc _ _ _).symm

theorem compat_scale {V Endo : Type} (j : V → Int)
    (apply : Endo → V → V) (opNorm : Endo → Int)
    (hcompat : ∀ (T : Endo) (x : V), j (apply T x) ≤ opNorm T * j x)
    {c : Int} (hc : 0 ≤ c) (T : Endo) (x : V) :
    (fun y => c * j y) (apply T x) ≤ opNorm T * (fun y => c * j y) x := by
  show c * j (apply T x) ≤ opNorm T * (c * j x)
  have h := Int.mul_le_mul_of_nonneg_left (hcompat T x) hc
  calc c * j (apply T x) ≤ c * (opNorm T * j x) := h
    _ = opNorm T * (c * j x) := by rw [← Int.mul_assoc, Int.mul_comm c (opNorm T), Int.mul_assoc]

/-- Literal uniqueness fails already for the identity action:
`j` and `2j` are both compatible and distinct. -/
theorem compat_not_literal_unique :
    (∀ x : Int, (fun y : Int => y.natAbs) x ≤ 1 * (fun y : Int => y.natAbs) x) ∧
    (∀ x : Int, (fun y : Int => 2 * y.natAbs) x ≤
      1 * (fun y : Int => 2 * y.natAbs) x) ∧
    (1 : Int).natAbs ≠ 2 * (1 : Int).natAbs := by
  refine ⟨fun x => by simp, fun x => by simp, by decide⟩

#print axioms greatest_monoid_least_gauge_class
#print axioms maximal_admissible_not_greatest
#print axioms compat_comp
#print axioms compat_scale
#print axioms compat_not_literal_unique

#print axioms direction_independence
#print axioms gauge_proportional_of_split
#print axioms uniform_weight_of_orbit
#print axioms second_axis_has_no_unit_split

end Aleph.MaximalGaugeEndpoint
