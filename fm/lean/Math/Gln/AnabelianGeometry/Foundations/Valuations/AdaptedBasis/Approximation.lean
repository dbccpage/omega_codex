import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.SeparatingElement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {L : Type} [Field L]

def isDiscreteWithNonunit (O : ValuationSubring L) (t : L) : Prop :=
  IsDiscreteValuationRing O ∧ O.valuation t < 1

theorem exists_valuation_pow_mul_lt_one {O : ValuationSubring L} [IsDiscreteValuationRing O] {τ : L} (hτ0 : τ ≠ 0)
    (hτ : O.valuation τ < 1) (b : L) : ∃ R : ℕ, O.valuation (τ ^ R * b) < 1 := by
  by_contra hc
  push_neg at hc
  have hb : b ≠ 0 := by
    intro hb; have := hc 0; rw [hb, mul_zero, map_zero] at this; exact absurd this (by simp)
  have hτA : τ ∈ O := O.mem_of_valuation_le_one _ hτ.le
  have hx : b⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by
    rw [Valuation.map_inv]; exact inv_le_one_of_one_le₀ (by simpa using hc 0))
  have hin : (⟨b⁻¹, hx⟩ : O) ∈ ⨅ R : ℕ, (IsLocalRing.maximalIdeal O) ^ R := by
    rw [Submodule.mem_iInf]
    intro R
    have hy : (τ ^ R * b)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by
      rw [Valuation.map_inv]; exact inv_le_one_of_one_le₀ (hc R))
    have heq : (⟨b⁻¹, hx⟩ : O) = (⟨τ, hτA⟩ : O) ^ R * ⟨_, hy⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ0), one_mul]
    rw [heq]
    apply Ideal.mul_mem_right
    apply Ideal.pow_mem_pow
    exact (O.valuation_lt_one_iff _).2 hτ
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top inferInstance)] at hin
  rw [Ideal.mem_bot] at hin
  have := congrArg Subtype.val hin
  simp at this
  exact hb this

theorem eventually_valuation_pow_mul_lt_one {O : ValuationSubring L} [IsDiscreteValuationRing O] (a b : L)
    (ha : O.valuation a < 1) : ∃ R : ℕ, ∀ r ≥ R, O.valuation (a ^ r * b) < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ⟨1, fun r hr => ?_⟩
    rw [zero_pow (by omega), zero_mul, map_zero]; exact zero_lt_one
  obtain ⟨R, hR⟩ := exists_valuation_pow_mul_lt_one ha0 ha b
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show a ^ (R + d) * b = a ^ d * (a ^ R * b) by ring, map_mul, map_pow]
  calc O.valuation a ^ d * O.valuation (a ^ R * b) ≤ 1 * O.valuation (a ^ R * b) :=
        mul_le_mul_left (pow_le_one₀ zero_le ha.le) _
    _ < 1 := by rw [one_mul]; exact hR

theorem dvr_eq_of_le_of_valuation_lt_one {O B : ValuationSubring L} [IsDiscreteValuationRing O] {t : L} (ht0 : t ≠ 0)
    (hB : B.valuation t < 1) (hle : O ≤ B) : O = B := by
  by_contra hne
  have : ¬ B ≤ O := fun h => hne (le_antisymm hle h)
  obtain ⟨x, hxB, hxO⟩ := Set.not_subset.1 this
  have hx0 : x ≠ 0 := by rintro rfl; exact hxO O.zero_mem
  have h1 : 1 < O.valuation x := by
    rw [← not_le, O.valuation_le_one_iff]; exact hxO
  have h2 : O.valuation x⁻¹ < 1 := (Valuation.one_lt_val_iff _ hx0).1 h1
  obtain ⟨R, hR⟩ := exists_valuation_pow_mul_lt_one (inv_ne_zero hx0) h2 t⁻¹
  have hz : x⁻¹ ^ R * t⁻¹ ∈ B := hle (O.mem_of_valuation_le_one _ hR.le)
  have h5 : B.valuation (x⁻¹ ^ R * t⁻¹) ≤ 1 := (B.valuation_le_one_iff _).2 hz
  have h6 : B.valuation (x⁻¹ ^ R) < 1 := by
    have : x⁻¹ ^ R = t * (x⁻¹ ^ R * t⁻¹) := by field_simp
    rw [this, map_mul]
    calc B.valuation t * B.valuation (x⁻¹ ^ R * t⁻¹) ≤ B.valuation t * 1 := mul_le_mul_right h5 _
      _ < 1 := by rw [mul_one]; exact hB
  have h7 : B.valuation (x ^ R) ≤ 1 := (B.valuation_le_one_iff _).2 (B.pow_mem hxB R)
  have : B.valuation (x ^ R * x⁻¹ ^ R) < 1 := by
    rw [map_mul]
    calc B.valuation (x ^ R) * B.valuation (x⁻¹ ^ R) ≤ 1 * B.valuation (x⁻¹ ^ R) :=
          mul_le_mul_left h7 _
      _ < 1 := by rw [one_mul]; exact h6
  rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow, map_one] at this
  exact lt_irrefl _ this

theorem exists_one_lt_valuation_and_valuation_lt_one₂ {O B : ValuationSubring L} {t : L} (ht0 : t ≠ 0) (hO : isDiscreteWithNonunit O t) (hB : isDiscreteWithNonunit B t)
    (hne : O ≠ B) : ∃ y : L, 1 < O.valuation y ∧ B.valuation y < 1 := by
  have h1 : ¬ B ≤ O := fun h => hne (by haveI := hB.1; exact (dvr_eq_of_le_of_valuation_lt_one ht0 hO.2 h).symm)
  have h2 : ¬ O ≤ B := fun h => hne (by haveI := hO.1; exact dvr_eq_of_le_of_valuation_lt_one ht0 hB.2 h)
  obtain ⟨a, haB, haA⟩ := Set.not_subset.1 h1
  obtain ⟨b, hbA, hbB⟩ := Set.not_subset.1 h2
  have hb0 : b ≠ 0 := by rintro rfl; exact hbB B.zero_mem
  refine ⟨a * b⁻¹, ?_, ?_⟩
  · have ha1 : 1 < O.valuation a := by rw [← not_le, O.valuation_le_one_iff]; exact haA
    have hb1 : 1 ≤ O.valuation b⁻¹ := by
      have hb := (O.valuation_le_one_iff b).2 hbA
      calc (1 : O.ValueGroup) = O.valuation (b * b⁻¹) := by rw [mul_inv_cancel₀ hb0, map_one]
        _ = O.valuation b * O.valuation b⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation b⁻¹ := mul_le_mul_left hb _
        _ = O.valuation b⁻¹ := one_mul _
    rw [map_mul]
    calc (1 : O.ValueGroup) < O.valuation a := ha1
      _ = O.valuation a * 1 := (mul_one _).symm
      _ ≤ O.valuation a * O.valuation b⁻¹ := mul_le_mul_right hb1 _
  · have hb1 : 1 < B.valuation b := by rw [← not_le, B.valuation_le_one_iff]; exact hbB
    have hb2 := (Valuation.one_lt_val_iff _ hb0).1 hb1
    have ha := (B.valuation_le_one_iff a).2 haB
    rw [map_mul]
    calc B.valuation a * B.valuation b⁻¹ ≤ 1 * B.valuation b⁻¹ := mul_le_mul_left ha _
      _ < 1 := by rw [one_mul]; exact hb2

theorem tvZ {t : L} (ht0 : t ≠ 0) (S : Finset (ValuationSubring L))
    (hU : ∀ O ∈ S, isDiscreteWithNonunit O t) (O₁ : ValuationSubring L) (h₁ : O₁ ∈ S)
    (T : Finset (ValuationSubring L)) (hT : T ⊆ S) (hT1 : O₁ ∉ T) :
    ∃ z : L, 1 < O₁.valuation z ∧ ∀ B ∈ T, B.valuation z < 1 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨t⁻¹, ?_, by simp⟩
    rw [Valuation.one_lt_val_iff _ (inv_ne_zero ht0), inv_inv]
    exact (hU O₁ h₁).2
  | insert B T hBT ih =>
    have hBS : B ∈ S := hT (Finset.mem_insert_self _ _)
    have hB1 : O₁ ≠ B := fun h => hT1 (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨w, hw1, hwT⟩ := ih (fun C hC => hT (Finset.mem_insert_of_mem hC))
      (fun h => hT1 (Finset.mem_insert_of_mem h))
    obtain ⟨y, hy1, hyB⟩ := exists_one_lt_valuation_and_valuation_lt_one₂ ht0 (hU O₁ h₁) (hU B hBS) hB1
    obtain ⟨R, hR⟩ := exists_uniform_bound_of_finset T
      (fun C r => C.valuation (w ^ r * y) < 1)
      (fun C hC => by
        haveI := (hU C (hT (Finset.mem_insert_of_mem hC))).1
        exact eventually_valuation_pow_mul_lt_one w y (hwT C hC))
    rcases lt_trichotomy (B.valuation w) 1 with hBw | hBw | hBw
    · refine ⟨w, hw1, fun C hC => ?_⟩
      rcases Finset.mem_insert.1 hC with rfl | hC
      · exact hBw
      · exact hwT C hC
    · refine ⟨w ^ R * y, ?_, fun C hC => ?_⟩
      · rw [map_mul, map_pow]
        calc (1 : O₁.ValueGroup) < O₁.valuation y := hy1
          _ = 1 * O₁.valuation y := (one_mul _).symm
          _ ≤ O₁.valuation w ^ R * O₁.valuation y := mul_le_mul_left (one_le_pow₀ hw1.le) _
      · rcases Finset.mem_insert.1 hC with rfl | hC
        · rw [map_mul, map_pow, hBw, one_pow, one_mul]; exact hyB
        · exact hR C hC R le_rfl
    · set r := max R 1 with hr
      have hr1 : 1 ≤ r := le_max_right _ _
      have hrR : R ≤ r := le_max_left _ _
      refine ⟨w ^ r * y * (1 + w ^ r)⁻¹, ?_, fun C hC => ?_⟩
      · have hp : 1 < O₁.valuation (w ^ r) := by
          rw [map_pow]; exact one_lt_pow₀ hw1 (by omega)
        have hq : O₁.valuation (1 + w ^ r) = O₁.valuation (w ^ r) :=
          Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hp)
        have h0 : O₁.valuation (w ^ r) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
        rw [map_mul, map_mul, Valuation.map_inv, hq, mul_comm (O₁.valuation (w ^ r)), mul_assoc,
          mul_inv_cancel₀ h0, mul_one]
        exact hy1
      · rcases Finset.mem_insert.1 hC with rfl | hC
        · have hp : 1 < C.valuation (w ^ r) := by
            rw [map_pow]; exact one_lt_pow₀ hBw (by omega)
          have hq : C.valuation (1 + w ^ r) = C.valuation (w ^ r) :=
            Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hp)
          have h0 : C.valuation (w ^ r) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
          rw [map_mul, map_mul, Valuation.map_inv, hq, mul_comm (C.valuation (w ^ r)), mul_assoc,
            mul_inv_cancel₀ h0, mul_one]
          exact hyB
        · have hp : C.valuation (w ^ r) < 1 := by
            rw [map_pow]; exact pow_lt_one₀ zero_le (hwT C hC) (by omega)
          have hq : C.valuation (1 + w ^ r) = 1 := Valuation.map_one_add_of_lt _ hp
          rw [map_mul, Valuation.map_inv, hq, inv_one, mul_one]
          exact hR C hC r hrR

theorem tvE {t : L} (ht0 : t ≠ 0) (S : Finset (ValuationSubring L))
    (hU : ∀ O ∈ S, isDiscreteWithNonunit O t) (O₁ : ValuationSubring L) (h₁ : O₁ ∈ S) :
    ∃ e : L, O₁.valuation (e - 1) < 1 ∧ ∀ B ∈ S, B ≠ O₁ → B.valuation e < 1 := by
  obtain ⟨z, hz1, hzT⟩ := tvZ ht0 S hU O₁ h₁ (S.erase O₁) (Finset.erase_subset _ _)
    (Finset.notMem_erase _ _)
  have hq : O₁.valuation (1 + z) = O₁.valuation z :=
    Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hz1)
  have hz0 : 1 + z ≠ 0 := by
    intro h; rw [h, map_zero] at hq; rw [← hq] at hz1; exact absurd hz1 (by simp)
  refine ⟨z * (1 + z)⁻¹, ?_, fun B hB hB1 => ?_⟩
  · have : z * (1 + z)⁻¹ - 1 = -(1 + z)⁻¹ := by field_simp; ring
    rw [this, Valuation.map_neg, Valuation.map_inv, hq]
    have h0 : z ≠ 0 := by rintro rfl; simp at hz1
    exact ((Valuation.one_lt_val_iff _ h0).1 hz1).trans_eq' (Valuation.map_inv _ _)
  · have hzB := hzT B (Finset.mem_erase.2 ⟨hB1, hB⟩)
    rw [map_mul, Valuation.map_inv, Valuation.map_one_add_of_lt _ hzB, inv_one, mul_one]
    exact hzB

theorem valuation_le_pow_of_mul_inv_lt_one {O : ValuationSubring L} {t x : L} (ht0 : t ≠ 0) (N : ℕ)
    (h : O.valuation (x * (t ^ N)⁻¹) < 1) : O.valuation x ≤ O.valuation t ^ N := by
  have hv : O.valuation (t ^ N) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]; exact pow_ne_zero _ ht0
  have : x = x * (t ^ N)⁻¹ * t ^ N := by field_simp
  rw [this, map_mul, ← map_pow]
  calc O.valuation (x * (t ^ N)⁻¹) * O.valuation (t ^ N) ≤ 1 * O.valuation (t ^ N) :=
        mul_le_mul_left h.le _
    _ = O.valuation (t ^ N) := one_mul _

theorem exists_simultaneous_approximation_dvr {t : L} (ht0 : t ≠ 0) (S : Finset (ValuationSubring L))
    (hU : ∀ O ∈ S, isDiscreteWithNonunit O t) (O₁ : ValuationSubring L) (h₁ : O₁ ∈ S) (y : L) (hy : y ∈ O₁)
    (N : ℕ) : ∃ z : L, (∀ B ∈ S, z ∈ B) ∧ O₁.valuation (z - y) ≤ O₁.valuation t ^ N ∧
      ∀ B ∈ S, B ≠ O₁ → B.valuation z ≤ B.valuation t ^ N := by
  obtain ⟨e, he1, heB⟩ := tvE ht0 S hU O₁ h₁
  have heO : e ∈ O₁ := by
    have hd : e - 1 ∈ O₁ := O₁.mem_of_valuation_le_one _ he1.le
    simpa using O₁.add_mem _ _ hd O₁.one_mem
  obtain ⟨M0, hM0⟩ := exists_uniform_bound_of_finset (S.erase O₁)
    (fun C r => C.valuation (e ^ r * (y * (t ^ N)⁻¹)) < 1)
    (fun C hC => by
      haveI := (hU C (Finset.mem_of_mem_erase hC)).1
      exact eventually_valuation_pow_mul_lt_one e _ (heB C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC)))
  set M := max M0 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  set w := 1 - e ^ M with hw
  have hwO : O₁.valuation w < 1 := by
    have h1 : w = (1 - e) * ∑ i ∈ Finset.range M, e ^ i := by
      rw [hw, ← neg_sub (e ^ M) 1, ← geom_sum_mul]; ring
    have h2 : ∑ i ∈ Finset.range M, e ^ i ∈ O₁ :=
      O₁.sum_mem (fun i _ => O₁.pow_mem heO i)
    rw [h1, map_mul]
    have h3 : O₁.valuation (1 - e) < 1 := by rw [← neg_sub, Valuation.map_neg]; exact he1
    calc O₁.valuation (1 - e) * O₁.valuation (∑ i ∈ Finset.range M, e ^ i)
        ≤ O₁.valuation (1 - e) * 1 := mul_le_mul_right ((O₁.valuation_le_one_iff _).2 h2) _
      _ < 1 := by rw [mul_one]; exact h3
  haveI := (hU O₁ h₁).1
  obtain ⟨K, hK⟩ := eventually_valuation_pow_mul_lt_one w (y * (t ^ N)⁻¹) hwO
  set u := 1 - w ^ K with hu
  have huQ : u = e ^ M * ∑ i ∈ Finset.range K, w ^ i := by
    rw [hu, ← neg_sub (w ^ K) 1, ← geom_sum_mul, hw]; ring
  refine ⟨u * y, fun B hB => ?_, ?_, fun B hB hB1 => ?_⟩
  · by_cases hB1 : B = O₁
    · subst hB1
      have hwB : w ∈ B := by rw [hw]; exact sub_mem B.one_mem (B.pow_mem heO M)
      exact B.mul_mem _ _ (by rw [hu]; exact sub_mem B.one_mem (B.pow_mem hwB K)) hy
    · have hbd := hM0 B (Finset.mem_erase.2 ⟨hB1, hB⟩) M (le_max_left _ _)
      have heB' : e ∈ B := B.mem_of_valuation_le_one _ (heB B hB hB1).le
      have hwB : w ∈ B := by rw [hw]; exact sub_mem B.one_mem (B.pow_mem heB' M)
      have hQ : ∑ i ∈ Finset.range K, w ^ i ∈ B := B.sum_mem (fun i _ => B.pow_mem hwB i)
      apply B.mem_of_valuation_le_one
      rw [huQ, mul_comm (e ^ M), mul_assoc, map_mul]
      have h1 : B.valuation (e ^ M * y) ≤ 1 := by
        have := valuation_le_pow_of_mul_inv_lt_one ht0 N (by rw [mul_assoc]; exact hbd)
        exact this.trans (pow_le_one₀ zero_le (hU B hB).2.le)
      calc B.valuation (∑ i ∈ Finset.range K, w ^ i) * B.valuation (e ^ M * y) ≤ 1 * 1 :=
            mul_le_mul' ((B.valuation_le_one_iff _).2 hQ) h1
        _ = 1 := one_mul 1
  · have : u * y - y = -(w ^ K * y) := by rw [hu]; ring
    rw [this, Valuation.map_neg]
    exact valuation_le_pow_of_mul_inv_lt_one ht0 N (by rw [mul_assoc]; exact hK K le_rfl)
  · have hbd := hM0 B (Finset.mem_erase.2 ⟨hB1, hB⟩) M (le_max_left _ _)
    have heB' : e ∈ B := B.mem_of_valuation_le_one _ (heB B hB hB1).le
    have hwB : w ∈ B := by rw [hw]; exact sub_mem B.one_mem (B.pow_mem heB' M)
    have hQ : ∑ i ∈ Finset.range K, w ^ i ∈ B := B.sum_mem (fun i _ => B.pow_mem hwB i)
    rw [huQ, mul_comm (e ^ M), mul_assoc, map_mul]
    have h1 : B.valuation (e ^ M * y) ≤ B.valuation t ^ N :=
      valuation_le_pow_of_mul_inv_lt_one ht0 N (by rw [mul_assoc]; exact hbd)
    calc B.valuation (∑ i ∈ Finset.range K, w ^ i) * B.valuation (e ^ M * y)
        ≤ 1 * B.valuation t ^ N := mul_le_mul' ((B.valuation_le_one_iff _).2 hQ) h1
      _ = B.valuation t ^ N := one_mul _
