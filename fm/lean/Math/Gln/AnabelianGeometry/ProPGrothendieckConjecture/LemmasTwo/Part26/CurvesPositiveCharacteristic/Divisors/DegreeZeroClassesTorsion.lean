import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.TwoPointsTorsion

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
theorem isOfFinAddOrder_divisorClass_of_deg_zero {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hk : ConstantFieldCondition p k) (E : Dv k F) (hE : deg E = 0) : IsOfFinAddOrder (QuotientAddGroup.mk' (principalDivisorSubgroup k F) E) := by
  classical
  obtain ⟨O⟩ := C.exists_place (k := k) (F := F)
  obtain ⟨S, hS⟩ : ∃ S : AddSubgroup (Dv k F), S = (AddCommGroup.torsion _).comap (QuotientAddGroup.mk' (principalDivisorSubgroup k F)) := ⟨_, rfl⟩
  have two : ∀ V : Place k F, single V 1 - single O 1 ∈ S := fun V => by
    by_cases h : O = V
    · rw [h, sub_self]; exact S.zero_mem
    obtain ⟨j, j0, a, a0, e⟩ := exists_divisor_eq_zsmul_sub_points hk h
    rw [hS]
    refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨j, j0, ?_⟩
    rw [← map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨a, a0, e.symm⟩
  have all : ∀ D : Dv k F, D - deg D • single O 1 ∈ S := fun D => by
    induction D using Finsupp.induction_linear with
    | zero => rw [C.deg_zero, zero_smul, sub_zero]; exact S.zero_mem
    | add D D' h h' =>
      have := S.add_mem h h'
      convert this using 1
      rw [C.deg_add, add_smul]
      abel
    | single V n =>
      have := S.zsmul_mem (two V) n
      convert this using 1
      simp only [C.deg_single, smul_sub, smul_single, smul_eq_mul, mul_one]
  have := all E
  rw [hE, zero_smul, sub_zero, hS] at this
  exact this
theorem f8_holds : F8 := by
  intro p _ k _ _ _ Y d x _ hk E hE
  have fo := isOfFinAddOrder_divisorClass_of_deg_zero hk E hE
  obtain ⟨a, N, hN, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (addOrderOf_pos_iff.2 fo).ne' p (Fact.out : p.Prime).ne_one
  have z := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk' (principalDivisorSubgroup k Y.F) E)
  rw [← map_nsmul] at z
  obtain ⟨f, f0, hf⟩ := (QuotientAddGroup.eq_zero_iff _).1 z
  have of : ∀ V, ord V f = N * p ^ a * E V := fun V => by
    have := DFunLike.congr_fun hf V
    rw [C.principalDivisor_apply₂, e, Finsupp.smul_apply, nsmul_eq_mul] at this
    rw [← this]
    push_cast
    ring
  have N0 : N ≠ 0 := fun c => hN (c ▸ dvd_zero p)
  refine ⟨N, a, f, fun c => hN ((CharP.cast_eq_zero_iff k p N).1 c), f0, of, fun m b hb => ?_⟩
  have b0 : b ≠ 0 := fun c => by
    rw [c, zero_pow N0] at hb
    exact f0 (eq_zero_of_pow_eq_zero hb)
  have ob : ((m * p ^ a : ℕ) • E : Dv k Y.F) = C.dv k b := Finsupp.ext fun V => by
    have := congrArg (ord V) hb
    rw [C.ord_pow, C.ord_pow, of] at this
    rw [C.principalDivisor_apply₂, Finsupp.smul_apply, nsmul_eq_mul]
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 N0 : (N : ℤ) ≠ 0) ?_
    rw [← this]
    push_cast
    ring
  have dv := addOrderOf_dvd_of_nsmul_eq_zero (x := QuotientAddGroup.mk' (principalDivisorSubgroup k Y.F) E) (n := m * p ^ a) (by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨b, b0, ob⟩)
  rw [e, mul_comm m] at dv
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos a) dv
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
