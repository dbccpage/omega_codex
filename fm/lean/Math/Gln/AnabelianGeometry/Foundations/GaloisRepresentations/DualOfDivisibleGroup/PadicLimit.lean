import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Defs

noncomputable section

namespace PadicSections
namespace G

theorem padicQuotientInt_mk_eq_zero_iff_exists (l : ℕ) [Fact l.Prime] (y : ℚ_[l]) :
    (Submodule.Quotient.mk y : PadicQuotientInt l) = 0 ↔ ∃ b : ℤ_[l], (b : ℚ_[l]) = y := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  rfl

theorem padicQuotientInt_mk_eq_mk_iff (l : ℕ) [Fact l.Prime] (y z : ℚ_[l]) :
    (Submodule.Quotient.mk y : PadicQuotientInt l) = Submodule.Quotient.mk z ↔
      ∃ b : ℤ_[l], (b : ℚ_[l]) = y - z := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, padicQuotientInt_mk_eq_zero_iff_exists]

def pruferInvPow (l : ℕ) [Fact l.Prime] (c : ℕ) : PadicQuotientInt l :=
  Submodule.Quotient.mk (((l : ℚ_[l]) ^ c)⁻¹)

theorem padicQuotientInt_nsmul_mk (l : ℕ) [Fact l.Prime] (n : ℕ) (y : ℚ_[l]) :
    n • (Submodule.Quotient.mk y : PadicQuotientInt l) = Submodule.Quotient.mk ((n : ℚ_[l]) * y) := by
  rw [← Submodule.Quotient.mk_smul, nsmul_eq_mul]

theorem exists_eq_nsmul_pruferInvPow (l : ℕ) [Fact l.Prime] (x : PadicQuotientInt l) :
    ∃ c n : ℕ, x = n • pruferInvPow l c := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ‖z‖ hl1
  have hk : ‖(l : ℚ_[l]) ^ c * z‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have hpos : (0 : ℝ) < (l : ℝ) ^ c := by positivity
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact le_of_lt hc
  let k : ℤ_[l] := ⟨(l : ℚ_[l]) ^ c * z, hk⟩
  refine ⟨c, (PadicInt.toZModPow c k).val, ?_⟩
  have hker : k - ((PadicInt.toZModPow c k).val : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ c} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      sub_self]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hker
  rw [pruferInvPow, padicQuotientInt_nsmul_mk, padicQuotientInt_mk_eq_mk_iff]
  refine ⟨e, ?_⟩
  have he' : (e : ℚ_[l]) * (l : ℚ_[l]) ^ c = (l : ℚ_[l]) ^ c * z -
      ((PadicInt.toZModPow c k).val : ℚ_[l]) := by
    have := congrArg (fun t : ℤ_[l] => (t : ℚ_[l])) he
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast] at this
    exact this
  have hlc : (l : ℚ_[l]) ^ c ≠ 0 := pow_ne_zero _ hl0
  field_simp
  linear_combination he'

theorem padicInt_exists_limit_sub_mem_span_pow (l : ℕ) [Fact l.Prime] (a : ℕ → ℤ_[l])
    (ha : ∀ c, a (c + 1) - a c ∈ Ideal.span {(l : ℤ_[l]) ^ c}) :
    ∃ A : ℤ_[l], ∀ c, A - a c ∈ Ideal.span {(l : ℤ_[l]) ^ c} := by
  let b : ℕ → ℤ := fun c => ((a c).appr c : ℤ)
  have hspan : ∀ {i j : ℕ}, i ≤ j → Ideal.span {(l : ℤ_[l]) ^ j} ≤ Ideal.span {(l : ℤ_[l]) ^ i} := by
    intro i j hij
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow _ hij
  have hb : ∀ i, (l : ℤ) ^ i ∣ b (i + 1) - b i := by
    intro i
    have hm : ((b (i + 1) - b i : ℤ) : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ i} := by
      have e : ((b (i + 1) - b i : ℤ) : ℤ_[l]) =
          -(a (i + 1) - ((a (i + 1)).appr (i + 1) : ℤ_[l])) + (a (i + 1) - a i) +
            (a i - ((a i).appr i : ℤ_[l])) := by
        simp only [b, Int.cast_sub, Int.cast_natCast]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.add_mem _ (neg_mem (hspan (Nat.le_succ i) (PadicInt.appr_spec (i + 1) _))) (ha i)) (PadicInt.appr_spec i _)
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_intCast] at hm
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (l ^ i)).mp hm
    simpa using this
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub b l hb), ?_⟩
  intro c
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub b l hb c, sub_eq_zero]
  have h2 := PadicInt.appr_spec c (a c)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at h2
  rw [h2]
  simp [b]

end G
end PadicSections
