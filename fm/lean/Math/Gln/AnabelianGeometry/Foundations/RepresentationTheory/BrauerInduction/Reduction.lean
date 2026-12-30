import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace BrauerInductionSpan

private theorem glue_intInt (z : ℤ) : IsIntegral ℤ (z : ℂ) := by
  have := (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := z)); simpa using this

private theorem glue_intpow (z : ℤ) (q a : ℕ) (hq : q.Prime) (hz : ¬ (q : ℤ) ∣ z) :
    ((q : ℤ) ^ a) ∣ 1 - z ^ (2 * Nat.totient (q ^ a)) := by
  have hc : Nat.Coprime z.natAbs (q ^ a) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro h; apply hz; exact Int.ofNat_dvd_left.mpr h
  have h1 := Nat.ModEq.pow_totient hc
  have h2 : (z.natAbs ^ Nat.totient (q ^ a)) ^ 2 ≡ 1 ^ 2 [MOD q ^ a] := Nat.ModEq.pow 2 h1
  have h3 := (Nat.modEq_iff_dvd.mp h2)
  have hsq : z ^ 2 = (z.natAbs : ℤ) ^ 2 := (Int.natAbs_sq z).symm
  have : z ^ (2 * Nat.totient (q ^ a)) = ((z.natAbs : ℤ) ^ Nat.totient (q ^ a)) ^ 2 := by
    calc z ^ (2 * Nat.totient (q ^ a)) = (z ^ 2) ^ Nat.totient (q ^ a) := pow_mul _ _ _
      _ = ((z.natAbs : ℤ) ^ 2) ^ Nat.totient (q ^ a) := by rw [hsq]
      _ = ((z.natAbs : ℤ) ^ Nat.totient (q ^ a)) ^ 2 := by ring
  rw [this]; push_cast at h3; simpa using h3

private theorem inIntegralNilpotentInducedSpan_pow_succ (hM : InducedSpanMulClosed) {G : Type} [Group G] [Finite G] (ψ : G → ℂ)
    (h : InIntegralNilpotentInducedSpan G ψ) : ∀ k : ℕ, InIntegralNilpotentInducedSpan G (fun y => ψ y ^ (k + 1)) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := hM G _ _ h ih
    convert this using 1
    funext y; simp only [Pi.mul_apply]; ring

private theorem glue_const (hA : InducedSpanAddClosed) (hS : InducedSpanIntegralSmulClosed) (hM : InducedSpanMulClosed) (hC : PClass) (hL : InducedSpanContainsCardMultiples)
    (hP : InducedSpanHasCoprimeValuedMember) (G : Type) [Group G] [Finite G] (q : ℕ) (hq : q.Prime) :
    ∃ m : ℤ, ¬ (q : ℤ) ∣ m ∧ InIntegralNilpotentInducedSpan G (fun _ => (m : ℂ)) := by
  obtain ⟨ψ, hψ, hv⟩ := hP G q hq
  have hN : Nat.card G ≠ 0 := Nat.card_pos.ne'
  obtain ⟨a, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN q hq.one_lt.ne'
  have he1 : 1 ≤ 2 * Nat.totient (q ^ a) := by
    have := Nat.totient_pos.mpr (pow_pos hq.pos a); omega
  obtain ⟨k, hk⟩ : ∃ k, 2 * Nat.totient (q ^ a) = k + 1 := ⟨2 * Nat.totient (q ^ a) - 1, by omega⟩
  have hmi : IsIntegral ℤ (m : ℂ) := by simpa using glue_intInt (m : ℤ)
  have h1 : InIntegralNilpotentInducedSpan G (fun y => (m : ℂ) * ψ y ^ (2 * Nat.totient (q ^ a))) := by
    rw [hk]; exact hS G (m : ℂ) _ hmi (inIntegralNilpotentInducedSpan_pow_succ hM ψ hψ k)
  have h2 : InIntegralNilpotentInducedSpan G (fun y => (m : ℂ) * (1 - ψ y ^ (2 * Nat.totient (q ^ a)))) := by
    apply hL
    · intro x g; simp only [hC G ψ hψ x g]
    · intro g
      obtain ⟨z, hz, hzq⟩ := hv g
      obtain ⟨w, hw⟩ := glue_intpow z q a hq hzq
      refine ⟨w, ?_⟩
      have hw' : (1 : ℂ) - (z : ℂ) ^ (2 * Nat.totient (q ^ a)) = (q : ℂ) ^ a * (w : ℂ) := by
        exact_mod_cast hw
      rw [hz, hw', hNm]; push_cast; ring
  refine ⟨(m : ℤ), fun h => hm (Int.natCast_dvd_natCast.mp h), ?_⟩
  have := hA G _ _ h1 h2
  convert this using 1
  funext y; simp only [Pi.add_apply]; push_cast; ring

theorem glue (hA : InducedSpanAddClosed) (hZ : InducedSpanContainsZero) (hS : InducedSpanIntegralSmulClosed) (hM : InducedSpanMulClosed) (hC : PClass) (hL : InducedSpanContainsCardMultiples)
    (hP : InducedSpanHasCoprimeValuedMember) (hD : InducedSpanIntegerDescent) : BrauerInductionNilpotent := by
  intro G _ _
  let I : Ideal ℤ :=
    { carrier := {n | InIntegralNilpotentInducedSpan G (fun _ => (n : ℂ))}
      add_mem' := by
        intro a b ha hb
        have := hA G _ _ ha hb
        simp only [Set.mem_setOf_eq]
        convert this using 1
        funext y; simp
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        convert hZ G using 1
        funext y; simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_setOf_eq, smul_eq_mul]
        have := hS G (c : ℂ) _ (glue_intInt c) hx
        convert this using 1
        funext y; simp }
  have h1 : (1 : ℤ) ∈ I := by
    obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal I
    by_cases h : d.natAbs = 1
    · have : I = ⊤ := by
        rw [hd]; exact Ideal.span_singleton_eq_top.mpr (Int.isUnit_iff_natAbs_eq.mpr h)
      rw [this]; trivial
    · exfalso
      have hq := Nat.minFac_prime h
      obtain ⟨m, hmq, hmI⟩ := glue_const hA hS hM hC hL hP G _ hq
      have hmem : m ∈ I := hmI
      rw [hd] at hmem
      have hdm : d ∣ m := Ideal.mem_span_singleton.mp hmem
      apply hmq
      exact dvd_trans (Int.ofNat_dvd_left.mpr (Nat.minFac_dvd _)) hdm
  have h1' : InIntegralNilpotentInducedSpan G (fun _ => (1 : ℂ)) := by
    have : InIntegralNilpotentInducedSpan G (fun _ => (((1 : ℤ) : ℂ))) := h1
    simpa using this
  obtain ⟨n, E, φ, hE, hφ, hs⟩ := hD G h1'
  exact ⟨n, E, φ, hE, hφ, fun g => (hs g).symm⟩

end BrauerInductionSpan
end GreenBrauerCharacters
end G
end PadicSections
