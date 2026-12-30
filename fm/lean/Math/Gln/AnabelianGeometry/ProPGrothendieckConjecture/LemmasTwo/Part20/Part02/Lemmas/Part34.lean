import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem st_op (m : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ x} := by
  have : {x : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ x} = Metric.closedBall 0 ((p : ℝ) ^ (-(m : ℤ))) := by
    ext x
    simp [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall 0 (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
theorem st_div {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (O₀ O₂ : OpenSubgroup Q) (le : O₂ ≤ O₀) (l₀ : O₀.toSubgroup →* Multiplicative ℤ_[p]) (c : Continuous l₀) (m : ℕ) :
    ∃ (O : OpenSubgroup Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]), O ≤ O₂ ∧ Continuous l ∧ (∀ y (h : y ∈ O₂), y ∈ O ↔ (p : ℤ_[p]) ^ m ∣ (l₀ ⟨y, le h⟩).toAdd) ∧
      ∀ (y : O.toSubgroup) (z : O₀.toSubgroup), z.1 = y.1 → (l₀ z).toAdd = (p : ℤ_[p]) ^ m * (l y).toAdd := by
  let Km : Subgroup O₀.toSubgroup :=
    { carrier := {z | (p : ℤ_[p]) ^ m ∣ (l₀ z).toAdd}
      mul_mem' := fun {a b} ha hb => by
        show _ ∣ (l₀ (a * b)).toAdd
        rw [map_mul, toAdd_mul]; exact dvd_add ha hb
      one_mem' := by
        show _ ∣ (l₀ 1).toAdd
        simp
      inv_mem' := fun {a} ha => by
        show _ ∣ (l₀ a⁻¹).toAdd
        rw [map_inv, toAdd_inv]; exact (dvd_neg).2 ha }
  have oK : IsOpen (Km : Set O₀.toSubgroup) := (st_op m).preimage (continuous_toAdd.comp c)
  let O : OpenSubgroup Q := ⟨Km.map O₀.toSubgroup.subtype ⊓ O₂.toSubgroup, (O₀.isOpen.isOpenMap_subtype_val _ oK).inter O₂.isOpen⟩
  have mem : ∀ y (h : y ∈ O₂), y ∈ O ↔ (p : ℤ_[p]) ^ m ∣ (l₀ ⟨y, le h⟩).toAdd := fun y h =>
    ⟨fun ⟨⟨z, hz, e⟩, _⟩ => by
      obtain rfl : z = ⟨y, le h⟩ := Subtype.ext e
      exact hz, fun d => ⟨⟨⟨y, le h⟩, d, rfl⟩, h⟩⟩
  have dv : ∀ y : O.toSubgroup, (p : ℤ_[p]) ^ m ∣ (l₀ ⟨y.1, le y.2.2⟩).toAdd := fun y => (mem y.1 y.2.2).1 y.2
  choose cc hc using dv
  have p0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let l : O.toSubgroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun y => ofAdd (cc y)) fun a b => by
    refine congrArg ofAdd (mul_left_cancel₀ p0 ?_)
    show (p : ℤ_[p]) ^ m * cc (a * b) = (p : ℤ_[p]) ^ m * (cc a + cc b)
    rw [mul_add, ← hc, ← hc, ← hc, ← toAdd_mul, ← map_mul]; rfl
  refine ⟨O, l, fun y h => h.2, ?_, mem, fun y z e => ?_⟩
  · have emb : IsClosedEmbedding (fun x : ℤ_[p] => (p : ℤ_[p]) ^ m * x) := (continuous_const.mul continuous_id).isClosedEmbedding (mul_right_injective₀ p0)
    refine continuous_ofAdd.comp (emb.isInducing.continuous_iff.2 ?_)
    have : ((fun x : ℤ_[p] => (p : ℤ_[p]) ^ m * x) ∘ cc) = fun y : O.toSubgroup => (l₀ ⟨y.1, le y.2.2⟩).toAdd := funext fun y => (hc y).symm
    rw [this]
    exact continuous_toAdd.comp (c.comp (continuous_subtype_val.subtype_mk _))
  · obtain rfl : z = ⟨y.1, le y.2.2⟩ := Subtype.ext e
    exact hc y
variable {X : ClosedCurveField p} (A : CurveWithCusps X)
theorem st_lvl (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (hy : A.IsHyperbolic₂) {q : ℕ} (hq : q.Prime) : ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ ∃ e ≠ 0, A₁.J.relIndex A.J = q ^ e := by
  obtain ⟨H, oH, -, ⟨e, he⟩, a, ha, b, hb, n⟩ := hy q hq
  obtain ⟨A₁, le, rfl⟩ := (lv p X p2 A).1 H oH
  refine ⟨A₁, le, e, ?_, he⟩
  rintro rfl
  rw [pow_zero, Subgroup.relIndex_eq_one] at he
  exact n (he (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)))
theorem st_r (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (ev : CurvesOverTowers.CuspOrbitProperty) (hy : A.IsHyperbolic₂) {r c : ℕ} (h : A.RankCuspCondition r c) : r ≠ 0 := by
  obtain ⟨r', c', r0, h'⟩ := (ev p X p2 A).1 hy
  have eq : ∀ A₁, A.IsCoveringWithSameCusps A₁ → r * A₁.J.relIndex A.J + c = r' * A₁.J.relIndex A.J + c' := fun A₁ le => by
    have := (h 2 Nat.prime_two 1 A₁ le).symm.trans (h' 2 Nat.prime_two 1 A₁ le)
    simpa using Nat.pow_right_injective le_rfl this
  obtain ⟨A₂, l₂, e₂, n₂, i₂⟩ := st_lvl A p2 lv hy Nat.prime_two
  obtain ⟨A₃, l₃, e₃, n₃, i₃⟩ := st_lvl A p2 lv hy Nat.prime_three
  rintro rfl
  have E₂ := eq A₂ l₂
  have E₃ := eq A₃ l₃
  rw [i₂] at E₂
  rw [i₃] at E₃
  have : r' * 2 ^ e₂ = r' * 3 ^ e₃ := by omega
  have k := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero r0) this
  have d : 2 ∣ 3 ^ e₃ := k ▸ dvd_pow_self 2 n₂
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two d
  omega
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
