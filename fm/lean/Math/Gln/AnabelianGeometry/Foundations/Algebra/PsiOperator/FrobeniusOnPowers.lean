import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.PrimePowerCongruence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PAdicIdealPowers

open FrobeniusLevelData

variable {X : FrobeniusLevelData}

theorem pk_pow_kappa_eq_zero (hX : X.IsFrobeniusLevelData) : X.pk ^ X.κ = 0 := by
  obtain ⟨-, -, h, -⟩ := hX; exact h

theorem one_le (hX : X.IsFrobeniusLevelData) : 1 ≤ X.κ := hX.1

theorem maxI (hX : X.IsFrobeniusLevelData) : IsLocalRing.maximalIdeal X.Wk = Ideal.span {X.pk} := hX.2.1

theorem finite_residue_field (hX : X.IsFrobeniusLevelData) : Finite X.k := hX.2.2.2.1

theorem charP_residue_field (hX : X.IsFrobeniusLevelData) : CharP X.k X.p := hX.2.2.2.2.1

theorem prime (hX : X.IsFrobeniusLevelData) : X.p.Prime := hX.2.2.2.2.2.1

theorem si_algebraMap_Wk (hX : X.IsFrobeniusLevelData) (c : X.Wk) : X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hX; exact h c

theorem si_y_eq_y_pow_q (hX : X.IsFrobeniusLevelData) : X.Dt.si X.Dt.y = X.Dt.y ^ X.q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h

theorem si_sub_pow_q_mem_pA (hX : X.IsFrobeniusLevelData) (a : X.A) : X.Dt.si a - a ^ X.q ∈ X.pA := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h a

theorem pA_pow_kappa_eq_bot (hX : X.IsFrobeniusLevelData) : X.pA ^ X.κ = ⊥ := by
  unfold FrobeniusLevelData.pA
  rw [Ideal.span_singleton_pow, ← map_pow, pk_pow_kappa_eq_zero hX, map_zero, Ideal.span_singleton_eq_bot]

theorem natCast_prime_mem_ideal (hX : X.IsFrobeniusLevelData) : ((X.p : ℕ) : X.A) ∈ X.pA := by
  have := charP_residue_field hX
  have h0 : IsLocalRing.residue X.Wk (X.p : X.Wk) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero X.k X.p
  have hm : (X.p : X.Wk) ∈ IsLocalRing.maximalIdeal X.Wk :=
    (IsLocalRing.residue_eq_zero_iff _).1 h0
  rw [maxI hX, Ideal.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  unfold FrobeniusLevelData.pA
  rw [Ideal.mem_span_singleton]
  refine ⟨algebraMap X.Wk X.A c, ?_⟩
  rw [← map_mul, ← hc, map_natCast]

theorem q_eq (hX : X.IsFrobeniusLevelData) : ∃ f : ℕ, 1 ≤ f ∧ X.q = X.p ^ f := by
  have := finite_residue_field hX
  have := charP_residue_field hX
  let _ : Fintype X.k := Fintype.ofFinite X.k
  obtain ⟨n, -, hn⟩ := FiniteField.card X.k X.p
  refine ⟨n, n.pos, ?_⟩
  show Nat.card X.k = _
  rw [Nat.card_eq_fintype_card, hn]

theorem sharp (hX : X.IsFrobeniusLevelData) {a a' : X.A} (h : a - a' ∈ X.pA) :
    a ^ (X.q ^ (X.κ - 1)) = a' ^ (X.q ^ (X.κ - 1)) := by
  obtain ⟨f, hf, hq⟩ := q_eq hX
  have h1 := SubPowIdealMem.sub_pow_mem X.pA (natCast_prime_mem_ideal hX) h (X.κ - 1)
  rw [Nat.sub_add_cancel (one_le hX), pA_pow_kappa_eq_bot hX, Ideal.mem_bot, sub_eq_zero] at h1
  have e : X.q ^ (X.κ - 1) = X.p ^ (X.κ - 1) * X.p ^ ((f - 1) * (X.κ - 1)) := by
    rw [hq, ← pow_mul, ← pow_add]
    congr 1
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [e, pow_mul a, h1, ← pow_mul]

theorem si_pow_q_pow_pred_eq_pow_q (hX : X.IsFrobeniusLevelData) (a : X.A) :
    X.Dt.si (a ^ (X.q ^ (X.κ - 1))) = (a ^ (X.q ^ (X.κ - 1))) ^ X.q := by
  rw [map_pow, sharp hX (si_sub_pow_q_mem_pA hX a), ← pow_mul, ← pow_mul, mul_comm]

end PAdicIdealPowers
end Hzk
end G
end PadicSections
