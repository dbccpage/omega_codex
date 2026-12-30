import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.PrimeNotUnit
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.ClosedSubringInverse
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.ClosedSubring
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

theorem TgtW_holds : BaseWittRingLocal := by
  intro p _ K _ X hX om _
  set ζ := om.om (algebraMap X.k (AlgebraicClosure X.k) X.c) with hζdef
  have hc0 : algebraMap X.k (AlgebraicClosure X.k) X.c ≠ 0 :=
    (map_ne_zero _).mpr hX.2.2.2.1
  obtain ⟨n, hn1, hζn⟩ := om.root _ hc0
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpn : 2 ≤ p ^ n := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hN : 0 < p ^ n - 1 := by omega
  have hζQ : ζ ^ (p ^ n) = ζ := by
    have : p ^ n = (p ^ n - 1) + 1 := by omega
    rw [this, pow_succ, hζn, one_mul]
  refine ⟨wittSubring_le₂ X hX om, coe_padicInt_mem_wittRing X om, not_isUnit_natCast_p_witt X hX om, ?_⟩
  intro x
  have hcl : IsClosed ((W0 X om : Subring (PadicAlgCl p)) : Set (PadicAlgCl p)) :=
    isClosed_closure_padicInt_union_rootOfUnity ζ (p ^ n - 1) hN hζn
  obtain ⟨z, hz⟩ := frobenius_exists_pow_prime_pow_sub_eq_prime_mul ζ n hζQ (W0 X om) rfl (not_isUnit_natCast_p_witt X hX om) x
  have hz' : (x : PadicAlgCl p) ^ (p ^ n) - x = (p : PadicAlgCl p) * z := by
    have := congrArg (fun w : W0 X om => (w : PadicAlgCl p)) hz
    simpa using this
  have hxn := norm_le_one_of_mem_wittRing X hX om _ x.2
  have hzn := norm_le_one_of_mem_wittRing X hX om _ z.2
  have hpl := norm_prime_padicAlgCl_lt_one₄ (p := p)
  have hsplit : (x : PadicAlgCl p) ^ (p ^ n) = x * x ^ (p ^ n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hyW : (x : PadicAlgCl p) ^ (p ^ n - 1) ∈ W0 X om := Subring.pow_mem _ x.2 _
  by_cases h : ‖(x : PadicAlgCl p)‖ < 1
  · right
    set u := 1 - (x : PadicAlgCl p) ^ (p ^ n - 1) with hu
    have huW : u ∈ W0 X om := Subring.sub_mem _ (Subring.one_mem _) hyW
    have h1u : ‖1 - u‖ < 1 := by
      rw [hu, sub_sub_cancel, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) h (by omega)
    have hu0 : u ≠ 0 := by
      rintro h0; rw [h0, sub_zero, norm_one] at h1u; exact lt_irrefl _ h1u
    have hinv := inv_mem_of_isClosed_of_norm_one_sub_lt_one _ hcl u huW h1u
    refine ⟨-(z * ⟨u⁻¹, hinv⟩), Subtype.ext ?_⟩
    have hxu : (x : PadicAlgCl p) * u = -((p : PadicAlgCl p) * z) := by
      rw [← hz', hsplit, hu]; ring
    simp only [Subring.coe_mul, Subring.coe_neg, Subring.coe_natCast]
    have : (x : PadicAlgCl p) = x * u * u⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    rw [this, hxu]; ring
  · left
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 := le_antisymm hxn (not_lt.mp h)
    set y := (x : PadicAlgCl p) ^ (p ^ n - 1) with hy
    have hxy : (x : PadicAlgCl p) * (y - 1) = (p : PadicAlgCl p) * z := by
      rw [← hz', hsplit, hy]; ring
    have h1y : ‖1 - y‖ < 1 := by
      have := congrArg norm hxy
      rw [norm_mul, norm_mul, hx1, one_mul, ← norm_neg, neg_sub] at this
      rw [this]
      calc ‖(p : PadicAlgCl p)‖ * ‖(z : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hzn (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hpl
    have hy0 : y ≠ 0 := by
      rintro h0; rw [h0, sub_zero, norm_one] at h1y; exact lt_irrefl _ h1y
    have hinv := inv_mem_of_isClosed_of_norm_one_sub_lt_one _ hcl y hyW h1y
    have hmem : (x : PadicAlgCl p) ^ (p ^ n - 2) * y⁻¹ ∈ W0 X om :=
      Subring.mul_mem _ (Subring.pow_mem _ x.2 _) hinv
    have h1 : x * (⟨_, hmem⟩ : W0 X om) = 1 := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_one]
      rw [← mul_assoc, ← pow_succ', show p ^ n - 2 + 1 = p ^ n - 1 by omega, ← hy,
        mul_inv_cancel₀ hy0]
    exact ⟨⟨x, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

end Hzk
end G
end PadicSections
