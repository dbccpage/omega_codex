import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.ZeroDifferential
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Main

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L : Type} [Field k] [Field L] [Algebra k L]

noncomputable def DivisorAbsSum (E : HDiv k L) : ℕ := ∑ V ∈ E.support, (E V).natAbs

theorem divisorAbsSum_nsmul (n : ℕ) (E : HDiv k L) : DivisorAbsSum (n • E) = n * DivisorAbsSum E := by
  unfold DivisorAbsSum
  rw [Finset.sum_subset Finsupp.support_smul (fun V _ hV => by
    rw [Finsupp.notMem_support_iff.1 hV]; rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [Finsupp.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]

theorem divisorAbsSum_pos {E : HDiv k L} (hE : E ≠ 0) : 1 ≤ DivisorAbsSum E := by
  obtain ⟨V, hV⟩ := Finsupp.support_nonempty_iff.2 hE
  have h1 : 1 ≤ (E V).natAbs := Int.natAbs_pos.2 (Finsupp.mem_support_iff.1 hV)
  exact h1.trans (Finset.single_le_sum (f := fun V => (E V).natAbs) (fun _ _ => Nat.zero_le _) hV)

theorem nonconstIsPowOfReducedFibres_of_isFunField (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hF : PadicSections.B.IsFunField k L) : NonconstIsPowOfReducedFibres k L := by
  have hB := functionFieldDivisorFacts_of hF
  suffices H : ∀ N : ℕ, ∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h → IsDivOf k L h E →
      DivisorAbsSum E = N →
      ∃ (n : ℕ) (g : L), IsNonconstantFunction k g ∧ h = g ^ (ringChar k ^ n) ∧ HasManyReducedFibres k g by
    intro h hh
    have h0 : h ≠ 0 := fun e => hh ⟨0, by rw [e, map_zero]⟩
    obtain ⟨E, hE⟩ := hB.ex h h0
    exact H _ h E hh hE rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro h E hh hE hN
  by_cases hd : O.dd (k := k) h = 0
  · by_cases hq0 : ringChar k = 0
    · exfalso
      have : CharP k 0 := ringChar.of_eq hq0
      have : CharZero k := CharP.charP_to_charZero k
      exact differential_ne_zero_of_nonconstant_charZero hF hh hd
    · obtain ⟨u, rfl⟩ := exists_pow_ringChar_of_differential_eq_zero hF hq0 hd
      have hu : IsNonconstantFunction k u := fun ⟨c, hc⟩ => hh ⟨c ^ ringChar k, by rw [map_pow, hc]⟩
      have hu0 : u ≠ 0 := fun e => hu ⟨0, by rw [e, map_zero]⟩
      obtain ⟨Eu, hEu⟩ := hB.ex u hu0
      have hEq : E = ringChar k • Eu := eq_of_isDivOf_of_isDivOf hB.unif hE (isDivOf_pow_nsmul₅ hEu _)
      have hEu0 : Eu ≠ 0 := by
        rintro rfl
        obtain ⟨c, hc⟩ := hB.cst u hEu
        exact hu ⟨c, hc.symm⟩
      have hq : (ringChar k).Prime :=
        (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hq0
      have hlt : DivisorAbsSum Eu < N := by
        rw [← hN, hEq, divisorAbsSum_nsmul]
        have h1 := divisorAbsSum_pos hEu0
        have h2 := hq.two_le
        nlinarith
      obtain ⟨n, g, hg, rfl, hgood⟩ := ih _ hlt u Eu hu hEu rfl
      exact ⟨n + 1, g, hg, by rw [← pow_mul, pow_succ], hgood⟩
  · exact ⟨0, h, hh, by rw [pow_zero, pow_one], manyReducedFibres_of_differential_ne_zero hF hh hd⟩

end G
end PadicSections
