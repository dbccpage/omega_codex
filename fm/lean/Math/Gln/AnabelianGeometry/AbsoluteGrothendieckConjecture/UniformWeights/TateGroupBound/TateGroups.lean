import Mathlib

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound

section
variable {R : Type*} [Ring R] (p : ℕ)

def operatorPowSum {X : Type*} [AddCommGroup X] [Module R X] (t : Module.End R X) (v : X) : X :=
  ∑ j ∈ Finset.range p, (t ^ j) v

def tateGroupsVanish {X : Type*} [AddCommGroup X] [Module R X] (t : Module.End R X) : Prop :=
  (∀ v, t v = v → ∃ w, v = operatorPowSum p t w) ∧ (∀ v, operatorPowSum p t v = 0 → ∃ w, v = t w - w)

variable {p}
variable {X : Type*} [AddCommGroup X] [Module R X]

theorem end_apply_pow_comm (t : Module.End R X) (j : ℕ) (v : X) : t ((t ^ j) v) = (t ^ j) (t v) := by
  show (t * t ^ j) v = (t ^ j * t) v
  rw [← pow_succ, ← pow_succ']

theorem normOperator_apply_map (t : Module.End R X) (ht : t ^ p = 1) (v : X) : operatorPowSum p t (t v) = operatorPowSum p t v := by
  unfold operatorPowSum
  have h1 : ∀ j, (t ^ j) (t v) = (t ^ (j + 1)) v := fun j => by
    show (t ^ j * t) v = _; rw [← pow_succ]
  simp_rw [h1]
  cases p with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => (t ^ j) v), ht]
    simp

theorem map_normOperator (t : Module.End R X) (ht : t ^ p = 1) (v : X) : t (operatorPowSum p t v) = operatorPowSum p t v := by
  have : t (operatorPowSum p t v) = operatorPowSum p t (t v) := by
    simp only [operatorPowSum, map_sum]; exact Finset.sum_congr rfl fun j _ => end_apply_pow_comm t j v
  rw [this, normOperator_apply_map t ht]

theorem normOperator_map_sub_eq_zero (t : Module.End R X) (ht : t ^ p = 1) (v : X) : operatorPowSum p t (t v - v) = 0 := by
  have : operatorPowSum p t (t v - v) = operatorPowSum p t (t v) - operatorPowSum p t v := by
    simp only [operatorPowSum, map_sub, Finset.sum_sub_distrib]
  rw [this, normOperator_apply_map t ht, sub_self]

theorem operatorPowSum_add (t : Module.End R X) (v w : X) : operatorPowSum p t (v + w) = operatorPowSum p t v + operatorPowSum p t w := by
  simp only [operatorPowSum, map_add, Finset.sum_add_distrib]

theorem operatorPowSum_smul (t : Module.End R X) (a : R) (v : X) : operatorPowSum p t (a • v) = a • operatorPowSum p t v := by
  simp only [operatorPowSum, map_smul, Finset.smul_sum]

theorem map_operatorPowSum {Y : Type*} [AddCommGroup Y] [Module R Y] (tX : Module.End R X) (tY : Module.End R Y)
    (f : X →ₗ[R] Y) (h : ∀ a, f (tX a) = tY (f a)) (a : X) : f (operatorPowSum p tX a) = operatorPowSum p tY (f a) := by
  have hj : ∀ j : ℕ, f ((tX ^ j) a) = (tY ^ j) (f a) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  simp only [operatorPowSum, map_sum]
  exact Finset.sum_congr rfl fun j _ => hj j

theorem tateGroupsVanish_two_of_three {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (tA : Module.End R A) (tB : Module.End R B) (tC : Module.End R C)
    (hA : tA ^ p = 1) (hB : tB ^ p = 1) (hC : tC ^ p = 1) (i : A →ₗ[R] B) (π : B →ₗ[R] C)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    (hti : ∀ a, i (tA a) = tB (i a)) (htπ : ∀ b, π (tB b) = tC (π b)) :
    (tateGroupsVanish p tA → tateGroupsVanish p tB → tateGroupsVanish p tC) ∧ (tateGroupsVanish p tA → tateGroupsVanish p tC → tateGroupsVanish p tB) ∧
      (tateGroupsVanish p tB → tateGroupsVanish p tC → tateGroupsVanish p tA) := by
  have Ni := map_operatorPowSum (p := p) tA tB i hti
  have Nπ := map_operatorPowSum (p := p) tB tC π htπ
  refine ⟨fun TA TB => ⟨fun c hc => ?_, fun c hc => ?_⟩, fun TA TC => ⟨fun b hb => ?_, fun b hb => ?_⟩,
    fun TB TC => ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := hπ c
    have h0 : π (tB b - b) = 0 := by rw [map_sub, htπ, hc, sub_self]
    obtain ⟨a, ha⟩ := (hex _).1 h0
    have hNa : operatorPowSum p tA a = 0 := hi (by rw [Ni, ha, normOperator_map_sub_eq_zero tB hB, map_zero])
    obtain ⟨a', ha'⟩ := TA.2 a hNa
    have hb' : tB (b - i a') = b - i a' := by
      have : i a = i (tA a') - i a' := by rw [ha', map_sub]
      rw [map_sub, ← hti]; rw [ha] at this; rw [← sub_eq_zero]
      have e : i (tA a') = tB b - b + i a' := by rw [← sub_eq_iff_eq_add]; exact this.symm
      rw [e]; abel
    obtain ⟨b'', hb''⟩ := TB.1 _ hb'
    refine ⟨π b'', ?_⟩
    rw [← Nπ, ← hb'', map_sub]
    have : π (i a') = 0 := (hex _).2 ⟨a', rfl⟩
    rw [this, sub_zero]
  · obtain ⟨b, rfl⟩ := hπ c
    have h0 : π (operatorPowSum p tB b) = 0 := by rw [Nπ, hc]
    obtain ⟨a, ha⟩ := (hex _).1 h0
    have hfix : tA a = a := hi (by rw [hti, ha, map_normOperator tB hB])
    obtain ⟨a', ha'⟩ := TA.1 a hfix
    have h1 : operatorPowSum p tB (b - i a') = 0 := by
      have : operatorPowSum p tB (b - i a') = operatorPowSum p tB b - operatorPowSum p tB (i a') := by
        simp only [operatorPowSum, map_sub, Finset.sum_sub_distrib]
      rw [this, ← Ni, ← ha', ha, sub_self]
    obtain ⟨b'', hb''⟩ := TB.2 _ h1
    refine ⟨π b'', ?_⟩
    have : π (i a') = 0 := (hex _).2 ⟨a', rfl⟩
    have e := congrArg π hb''
    rw [map_sub, this, sub_zero, map_sub, htπ] at e
    exact e
  · have h0 : tC (π b) = π b := by rw [← htπ, hb]
    obtain ⟨c', hc'⟩ := TC.1 _ h0
    obtain ⟨b₁, rfl⟩ := hπ c'
    have h1 : π (b - operatorPowSum p tB b₁) = 0 := by rw [map_sub, Nπ, ← hc', sub_self]
    obtain ⟨a, ha⟩ := (hex _).1 h1
    have hfix : tA a = a := hi (by rw [hti, ha, map_sub, hb, map_normOperator tB hB])
    obtain ⟨a₁, ha₁⟩ := TA.1 a hfix
    refine ⟨b₁ + i a₁, ?_⟩
    rw [operatorPowSum_add, ← Ni, ← ha₁, ha]; abel
  · have h0 : operatorPowSum p tC (π b) = 0 := by rw [← Nπ, hb, map_zero]
    obtain ⟨c', hc'⟩ := TC.2 _ h0
    obtain ⟨b₁, rfl⟩ := hπ c'
    have h1 : π (b - (tB b₁ - b₁)) = 0 := by rw [map_sub, map_sub, htπ, ← hc', sub_self]
    obtain ⟨a, ha⟩ := (hex _).1 h1
    have hNa : operatorPowSum p tA a = 0 := hi (by
      rw [Ni, ha, map_zero]
      have : operatorPowSum p tB (b - (tB b₁ - b₁)) = operatorPowSum p tB b - operatorPowSum p tB (tB b₁ - b₁) := by
        simp only [operatorPowSum, map_sub, Finset.sum_sub_distrib]
      rw [this, hb, normOperator_map_sub_eq_zero tB hB, sub_zero])
    obtain ⟨a₁, ha₁⟩ := TA.2 a hNa
    refine ⟨b₁ + i a₁, ?_⟩
    have e : b = tB b₁ - b₁ + i a := by rw [ha]; abel
    rw [e, ha₁, map_sub, hti, map_add]; abel
  · have h0 : tB (i a) = i a := by rw [← hti, ha]
    obtain ⟨b, hb⟩ := TB.1 _ h0
    have h1 : operatorPowSum p tC (π b) = 0 := by rw [← Nπ, ← hb]; exact (hex _).2 ⟨a, rfl⟩
    obtain ⟨c', hc'⟩ := TC.2 _ h1
    obtain ⟨b₁, rfl⟩ := hπ c'
    have h2 : π (b - (tB b₁ - b₁)) = 0 := by rw [map_sub, map_sub, htπ, ← hc', sub_self]
    obtain ⟨a₁, ha₁⟩ := (hex _).1 h2
    refine ⟨a₁, hi ?_⟩
    rw [Ni, ha₁, hb]
    have : operatorPowSum p tB (b - (tB b₁ - b₁)) = operatorPowSum p tB b - operatorPowSum p tB (tB b₁ - b₁) := by
      simp only [operatorPowSum, map_sub, Finset.sum_sub_distrib]
    rw [this, normOperator_map_sub_eq_zero tB hB, sub_zero]
  · have h0 : operatorPowSum p tB (i a) = 0 := by rw [← Ni, ha, map_zero]
    obtain ⟨b, hb⟩ := TB.2 _ h0
    have h1 : tC (π b) = π b := by
      rw [← htπ, ← sub_eq_zero, ← map_sub, ← hb]; exact (hex _).2 ⟨a, rfl⟩
    obtain ⟨c', hc'⟩ := TC.1 _ h1
    obtain ⟨b₁, rfl⟩ := hπ c'
    have h2 : π (b - operatorPowSum p tB b₁) = 0 := by rw [map_sub, Nπ, ← hc', sub_self]
    obtain ⟨a₁, ha₁⟩ := (hex _).1 h2
    refine ⟨a₁, hi ?_⟩
    rw [hb, map_sub, hti, ha₁, map_sub, map_normOperator tB hB]; abel

end

end AbsoluteGrothendieck.UniformWeights.TateGroupBound
