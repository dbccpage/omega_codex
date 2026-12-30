import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.FrobeniusPowers

namespace PadicSections
namespace G

open PadicSections.B

def NonconstIsPowOfReducedFibres (k L : Type) [Field k] [Field L] [Algebra k L] : Prop :=
  ∀ h : L, IsNonconstantFunction k h →
    ∃ (n : ℕ) (g : L), IsNonconstantFunction k g ∧ h = g ^ (ringChar k ^ n) ∧ HasManyReducedFibres k g

theorem fibAll_of (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k']
    [Field L'] [Algebra k' L'] (hG : NonconstIsPowOfReducedFibres k L) :
    ∀ be : HPlace k L ≃ HPlace k' L', FieldMapData l be →
    (∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h → IsDivOf k L h E → IsReducedDivisor E → E ≠ 0 →
      ∀ h' : L', IsDivOf k' L' h' (DivisorPushforward be E) → FibrePropertyOf be h h') → FibrePropertyAll be := by
  intro be I hR h E hh hE h' hh' c
  have := I.closed
  have := I.closed'
  have hB : FunctionFieldDivisorFacts k L := functionFieldDivisorFacts_of I.fun_field
  have hB' : FunctionFieldDivisorFacts k' L' := functionFieldDivisorFacts_of I.fun_field'
  obtain ⟨n, g, hg, rfl, hgood⟩ := hG h hh
  have hq0 : ringChar k ^ n ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hh
    exact hh ⟨1, map_one _⟩
  have hg0 : g ≠ 0 := fun h0 => hg ⟨0, by rw [h0, map_zero]⟩
  obtain ⟨Eg, hEg⟩ := hB.ex g hg0
  have hEq : E = (ringChar k ^ n) • Eg := eq_of_isDivOf_of_isDivOf hB.unif hE (isDivOf_pow_nsmul₅ hEg _)
  obtain ⟨g0, -, hg0'⟩ := (I.memPrincipalIff Eg).1 ⟨g, hg0, hEg⟩
  have hp1 : IsDivOf k' L' (g0 ^ (ringChar k ^ n)) (DivisorPushforward be E) := by
    rw [hEq, map_nsmul]; exact isDivOf_pow_nsmul₅ hg0' _
  have hh'0 := ne_zero_of_isDivOf_of_nonempty hB'.ne hB'.unif hh'
  have hp10 := ne_zero_of_isDivOf_of_nonempty hB'.ne hB'.unif hp1
  obtain ⟨mu, hmu⟩ := hB'.cst (h' * (g0 ^ (ringChar k ^ n))⁻¹)
    (by simpa using isDivOf_mul_add₇ hh' (isDivOf_inv₄ hp1))
  obtain ⟨nu, hnu⟩ := IsAlgClosed.exists_pow_nat_eq mu (Nat.pos_of_ne_zero hq0)
  have hmu0 : mu ≠ 0 := by
    rintro rfl
    rw [map_zero] at hmu
    exact (mul_ne_zero hh'0 (inv_ne_zero hp10)) hmu
  have hnu0 : nu ≠ 0 := by
    rintro rfl
    rw [zero_pow hq0] at hnu
    exact hmu0 hnu.symm
  have hg' : IsDivOf k' L' (algebraMap k' L' nu * g0) (DivisorPushforward be Eg) := isDivOf_const_mul hnu0 hg0'
  have hh'eq : h' = (algebraMap k' L' nu * g0) ^ (ringChar k ^ n) := by
    rw [mul_pow, ← map_pow, hnu, ← hmu, inv_mul_cancel_right₀ hp10]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hq0)
  obtain ⟨d', hd'⟩ := exists_isDivOf_sub_const_pushforward_of_reducedFibres hB hB' be I.memPrincipalIff hR hg hgood hEg hg' d
  refine ⟨d' ^ (ringChar k ^ n), fun F hF => ?_⟩
  obtain ⟨Fg, hFg⟩ := hB.ex _ (sub_algebraMap_ne_zero_of_nonconstant hg d)
  have e1 : g ^ (ringChar k ^ n) - algebraMap k L c = (g - algebraMap k L d) ^ (ringChar k ^ n) := by
    rw [sub_algebraMap_pow_ringChar_pow_for_frobenius _ n rfl hq0, hd]
  have hFq : F = (ringChar k ^ n) • Fg := by
    rw [e1] at hF
    exact eq_of_isDivOf_of_isDivOf hB.unif hF (isDivOf_pow_nsmul₅ hFg _)
  have e2 : h' - algebraMap k' L' (d' ^ (ringChar k ^ n)) =
      (algebraMap k' L' nu * g0 - algebraMap k' L' d') ^ (ringChar k ^ n) := by
    rw [sub_algebraMap_pow_ringChar_pow_for_frobenius _ n I.char_eq hq0, hh'eq]
  rw [e2, hFq, map_nsmul]
  exact isDivOf_pow_nsmul₅ (hd' Fg hFg) _

end G
end PadicSections
