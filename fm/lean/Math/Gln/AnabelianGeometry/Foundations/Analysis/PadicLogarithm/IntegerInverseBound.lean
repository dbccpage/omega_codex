import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section IntMulNormBound
variable {K : Type} [NormedCommRing K] [IsUltrametricDist K]

theorem norm_intCast_mul_le (t : ℤ) (x : K) : ‖(t : K) * x‖ ≤ ‖x‖ := by
  rw [← zsmul_eq_mul]; exact IsUltrametricDist.norm_zsmul_le x t

theorem norm_natCast_mul_le (t : ℕ) (x : K) : ‖(t : K) * x‖ ≤ ‖x‖ := by
  rw [← nsmul_eq_mul]; exact IsUltrametricDist.norm_nsmul_le x t

variable {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l)
include hp hl

theorem LtL_N3_U_key (t : ℤ) (v : K) : ‖v‖ ≤ ‖(1 + (l : K) * t) * v‖ := by
  have hl0 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have e : v = (1 + (l : K) * t) * v + -((l : K) * ((t : K) * v)) := by ring
  have h1 : ‖-((l : K) * ((t : K) * v))‖ ≤ ‖v‖ / l := by
    rw [norm_neg, hl]; gcongr; exact norm_intCast_mul_le t v
  have h2 := IsUltrametricDist.norm_add_le_max ((1 + (l : K) * t) * v) (-((l : K) * ((t : K) * v)))
  rw [← e] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · have h3 : ‖v‖ ≤ ‖v‖ / l := h.trans h1
    have hv : ‖v‖ ≤ 0 := by
      by_contra hc; push Not at hc
      have := div_lt_self hc hl0; linarith
    exact hv.trans (norm_nonneg _)

theorem isUnit_and_norm_inverse_le_of_coprime [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (m : ℕ) (hm : Nat.Coprime m l) :
    IsUnit (m : K) ∧ ∀ x : K, ‖Ring.inverse (m : K) * x‖ ≤ ‖x‖ := by
  have hl0 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hmod : m ^ Nat.totient l ≡ 1 [MOD l] := Nat.ModEq.pow_totient hm
  have hd := (Nat.modEq_iff_dvd.1 hmod)
  obtain ⟨s, hs⟩ := hd
  have hφ : 0 < Nat.totient l := Nat.totient_pos.2 hp.pos
  have ecast : ((m : K)) ^ Nat.totient l = 1 + (l : K) * ((-s : ℤ) : K) := by
    have : ((m ^ Nat.totient l : ℕ) : ℤ) = 1 + (l : ℤ) * (-s) := by push_cast at hs ⊢; linarith
    have := congrArg (fun z : ℤ => (z : K)) this
    push_cast at this ⊢; exact this
  have hsm : ‖-((l : K) * ((-s : ℤ) : K))‖ < 1 := by
    rw [norm_neg, hl]
    have : ‖(((-s : ℤ)) : K)‖ ≤ 1 := by
      have := norm_intCast_mul_le (-s) (1 : K); rw [mul_one] at this; exact this.trans h1
    calc ‖(((-s : ℤ)) : K)‖ / l ≤ 1 / l := by gcongr
      _ < 1 := by rw [div_lt_one (by linarith)]; exact hl0
  have hu1 : IsUnit (1 + (l : K) * ((-s : ℤ) : K)) := by
    have e : (1 : K) + (l : K) * ((-s : ℤ) : K) = ((Units.oneSub _ hsm : Kˣ) : K) := by
      rw [Units.val_oneSub]; ring
    rw [e]; exact Units.isUnit _
  have hU : IsUnit (m : K) := by
    rw [← ecast] at hu1; exact (isUnit_pow_iff hφ.ne').1 hu1
  refine ⟨hU, fun x => ?_⟩
  have k := LtL_N3_U_key hp hl (-s) (Ring.inverse (m : K) * x)
  rw [← ecast] at k
  have e2 : (m : K) ^ Nat.totient l * (Ring.inverse (m : K) * x) = (m : K) ^ (Nat.totient l - 1) * x := by
    obtain ⟨k0, hk0⟩ : ∃ k0, Nat.totient l = k0 + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hφ).symm⟩
    rw [hk0, Nat.add_sub_cancel, pow_succ]
    have : (m : K) * Ring.inverse (m : K) = 1 := Ring.mul_inverse_cancel _ hU
    calc (m : K) ^ k0 * (m : K) * (Ring.inverse (m : K) * x) = (m : K) ^ k0 * ((m : K) * Ring.inverse (m : K)) * x := by ring
      _ = _ := by rw [this, mul_one]
  rw [e2] at k
  refine k.trans ?_
  have := norm_natCast_mul_le (m ^ (Nat.totient l - 1)) x
  push_cast at this; exact this
omit [IsUltrametricDist K] in
theorem norm_inverse_prime_pow_mul (hI : IsUnit (l : K)) (a : ℕ) (w : K) :
    ‖Ring.inverse (l : K) ^ a * w‖ = (l : ℝ) ^ a * ‖w‖ := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hp.pos
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    have e1 : Ring.inverse (l : K) ^ (a + 1) * w = Ring.inverse (l : K) * (Ring.inverse (l : K) ^ a * w) := by ring
    have e2 : ∀ y : K, ‖Ring.inverse (l : K) * y‖ = l * ‖y‖ := by
      intro y
      have := hl (Ring.inverse (l : K) * y)
      rw [← mul_assoc, Ring.mul_inverse_cancel _ hI, one_mul] at this
      field_simp at this ⊢; linarith
    rw [e1, e2, ih, pow_succ]; ring

theorem isUnit_natCast_and_norm_inverse_mul_le [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : K) ∧ ∀ x : K, ‖Ring.inverse (n : K) * x‖ ≤ n * ‖x‖ := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hp.ne_one
  have hc : Nat.Coprime m l := ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
  obtain ⟨hU, hb⟩ := isUnit_and_norm_inverse_le_of_coprime hp hl h1 m hc
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero l)
  have hprod : ((l ^ a * m : ℕ) : K) * (Ring.inverse (l : K) ^ a * Ring.inverse (m : K)) = 1 := by
    push_cast
    calc (l : K) ^ a * (m : K) * (Ring.inverse (l : K) ^ a * Ring.inverse (m : K))
        = ((l : K) * Ring.inverse (l : K)) ^ a * ((m : K) * Ring.inverse (m : K)) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ hI, Ring.mul_inverse_cancel _ hU]; simp
  have hUn : IsUnit ((l ^ a * m : ℕ) : K) := IsUnit.of_mul_eq_one _ hprod
  have hinv : Ring.inverse ((l ^ a * m : ℕ) : K) = Ring.inverse (l : K) ^ a * Ring.inverse (m : K) := by
    calc Ring.inverse ((l ^ a * m : ℕ) : K)
        = Ring.inverse ((l ^ a * m : ℕ) : K) * (((l ^ a * m : ℕ) : K) * (Ring.inverse (l : K) ^ a * Ring.inverse (m : K))) := by rw [hprod, mul_one]
      _ = (Ring.inverse ((l ^ a * m : ℕ) : K) * ((l ^ a * m : ℕ) : K)) * (Ring.inverse (l : K) ^ a * Ring.inverse (m : K)) := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ hUn, one_mul]
  refine ⟨hUn, fun x => ?_⟩
  rw [hinv, mul_assoc, norm_inverse_prime_pow_mul hp hl hI]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have hx := hb x
  push_cast
  have hla : (0:ℝ) ≤ (l:ℝ) ^ a := by positivity
  calc (l:ℝ) ^ a * ‖Ring.inverse (m : K) * x‖ ≤ (l:ℝ) ^ a * ‖x‖ := by gcongr
    _ ≤ (l:ℝ) ^ a * m * ‖x‖ := by
      have := norm_nonneg x
      nlinarith [mul_nonneg hla this]
end IntMulNormBound
end PadicSections.G.LocalCurveModels
