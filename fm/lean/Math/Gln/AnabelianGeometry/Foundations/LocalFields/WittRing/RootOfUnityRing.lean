import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.ClosedSubringInverse
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.ClosedSubring
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

abbrev PadicIntAdjoin (ζ : PadicAlgCl p) : Subring (PadicAlgCl p) :=
  Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {ζ})

theorem norm_prime_padicAlgCl_lt_one₃ : ‖(p : PadicAlgCl p)‖ < 1 := by
  have : ((p : ℚ_[p]) : PadicAlgCl p) = (p : PadicAlgCl p) := map_natCast _ _
  rw [← this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem norm_le_one_of_mem_padicIntAdjoin (ζ : PadicAlgCl p) (N : ℕ) (hN : 0 < N) (hζ : ζ ^ N = 1)
    (x : PadicAlgCl p) (hx : x ∈ PadicIntAdjoin ζ) : ‖x‖ ≤ 1 := by
  have hle : PadicIntAdjoin ζ ≤ (OmExR.OO p).toSubring := by
    rw [Subring.closure_le]
    rintro y (⟨a, -, rfl⟩ | hy)
    · show _ ∈ OmExR.OO p
      rw [OmExR.mem_padicIntegers_iff_norm_le_one₇, PadicAlgCl.norm_extends]
      exact PadicInt.norm_le_one a
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      show _ ∈ OmExR.OO p
      rw [OmExR.mem_padicIntegers_iff_norm_le_one₇]
      have h1 : ‖y‖ ^ N = 1 := by rw [← norm_pow, hζ, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h1).le
  have := hle hx
  exact (OmExR.mem_padicIntegers_iff_norm_le_one₇ p x).mp this

theorem not_isUnit_prime_padicIntAdjoin (ζ : PadicAlgCl p) (N : ℕ) (hN : 0 < N) (hζ : ζ ^ N = 1) :
    ¬ IsUnit (p : PadicIntAdjoin ζ) := by
  rintro ⟨u, hu⟩
  have h1 : (p : PadicIntAdjoin ζ) * ((u⁻¹ : (PadicIntAdjoin ζ)ˣ) : PadicIntAdjoin ζ) = 1 := by
    rw [← hu]; exact u.mul_inv
  have h2 := congrArg (fun y : PadicIntAdjoin ζ => (y : PadicAlgCl p)) h1
  simp only [Subring.coe_mul, Subring.coe_one, Subring.coe_natCast] at h2
  have h3 := norm_le_one_of_mem_padicIntAdjoin ζ N hN hζ _ ((u⁻¹ : (PadicIntAdjoin ζ)ˣ) : PadicIntAdjoin ζ).2
  have h4 := norm_prime_padicAlgCl_lt_one₃ (p := p)
  have h5 := congrArg norm h2
  rw [norm_mul, norm_one] at h5
  nlinarith [norm_nonneg (p : PadicAlgCl p),
    norm_nonneg ((((u⁻¹ : (PadicIntAdjoin ζ)ˣ) : PadicIntAdjoin ζ)) : PadicAlgCl p)]

theorem inv_mem_padicIntAdjoin_of_norm_one_sub_lt (ζ : PadicAlgCl p) (N : ℕ) (hN : 0 < N) (hζ : ζ ^ N = 1)
    (y : PadicAlgCl p) (hy : y ∈ PadicIntAdjoin ζ) (h : ‖1 - y‖ < 1) : y⁻¹ ∈ PadicIntAdjoin ζ :=
  inv_mem_of_isClosed_of_norm_one_sub_lt_one _ (isClosed_closure_padicInt_union_rootOfUnity ζ N hN hζ) y hy h

theorem padicIntAdjoin_isUnit_or_prime_dvd (ζ : PadicAlgCl p) (n : ℕ) (hn : 1 ≤ n) (hζ : ζ ^ (p ^ n - 1) = 1)
    (x : PadicIntAdjoin ζ) : IsUnit x ∨ (p : PadicIntAdjoin ζ) ∣ x := by
  have hq : 2 ≤ p ^ n := by
    have := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    have := (Fact.out : p.Prime).two_le
    simp at *; omega
  have hN : 0 < p ^ n - 1 := by omega
  have hζq : ζ ^ (p ^ n) = ζ := by
    rw [show p ^ n = p ^ n - 1 + 1 by omega, pow_succ, hζ, one_mul]
  have hnp := not_isUnit_prime_padicIntAdjoin ζ _ hN hζ
  obtain ⟨z, hz⟩ := frobenius_exists_pow_prime_pow_sub_eq_prime_mul ζ n hζq (PadicIntAdjoin ζ) rfl hnp x
  have hz' : (x : PadicAlgCl p) ^ (p ^ n) - x = p * z := by
    have := congrArg (fun y : PadicIntAdjoin ζ => (y : PadicAlgCl p)) hz
    simpa using this
  have hxle := norm_le_one_of_mem_padicIntAdjoin ζ _ hN hζ x x.2
  have hzle := norm_le_one_of_mem_padicIntAdjoin ζ _ hN hζ z z.2
  have hpl := norm_prime_padicAlgCl_lt_one₃ (p := p)
  have hmem : ∀ m : ℕ, (x : PadicAlgCl p) ^ m ∈ PadicIntAdjoin ζ := fun m => Subring.pow_mem _ x.2 m
  by_cases hx : ‖(x : PadicAlgCl p)‖ < 1
  · right
    set y : PadicAlgCl p := 1 - (x : PadicAlgCl p) ^ (p ^ n - 1) with hy
    have hyR : y ∈ PadicIntAdjoin ζ := Subring.sub_mem _ (Subring.one_mem _) (hmem _)
    have h1 : ‖1 - y‖ < 1 := by
      rw [hy, sub_sub_cancel, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx (by omega)
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, sub_zero, norm_one] at h1; exact lt_irrefl _ h1
    have hinv := inv_mem_padicIntAdjoin_of_norm_one_sub_lt ζ _ hN hζ y hyR h1
    refine ⟨-(z * ⟨y⁻¹, hinv⟩), Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_neg, Subring.coe_natCast]
    have hxy : (x : PadicAlgCl p) * y = -((p : PadicAlgCl p) * z) := by
      rw [← hz', hy, mul_sub, mul_one, ← pow_succ', show p ^ n - 1 + 1 = p ^ n by omega]
      ring
    field_simp
    linear_combination hxy
  · left
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 := le_antisymm hxle (not_lt.mp hx)
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx1; exact zero_ne_one hx1
    set y : PadicAlgCl p := (x : PadicAlgCl p) ^ (p ^ n - 1) with hy
    have hyR : y ∈ PadicIntAdjoin ζ := hmem _
    have hxy : (x : PadicAlgCl p) * (y - 1) = p * z := by
      rw [← hz', hy, mul_sub, mul_one, ← pow_succ', show p ^ n - 1 + 1 = p ^ n by omega]
    have h1 : ‖1 - y‖ < 1 := by
      rw [norm_sub_rev]
      have := congrArg norm hxy
      rw [norm_mul, norm_mul, hx1, one_mul] at this
      rw [this]
      calc ‖(p : PadicAlgCl p)‖ * ‖(z : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hzle (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hpl
    have hinv := inv_mem_padicIntAdjoin_of_norm_one_sub_lt ζ _ hN hζ y hyR h1
    have hy0 : y ≠ 0 := pow_ne_zero _ hx0
    refine IsUnit.of_mul_eq_one (a := x) ⟨(x : PadicAlgCl p) ^ (p ^ n - 2) * y⁻¹,
      Subring.mul_mem _ (hmem _) hinv⟩ (Subtype.ext ?_)
    simp only [Subring.coe_mul, Subring.coe_one]
    rw [← mul_assoc, ← pow_succ', show p ^ n - 2 + 1 = p ^ n - 1 by omega, ← hy,
      mul_inv_cancel₀ hy0]

end Hzk
end G
end PadicSections
