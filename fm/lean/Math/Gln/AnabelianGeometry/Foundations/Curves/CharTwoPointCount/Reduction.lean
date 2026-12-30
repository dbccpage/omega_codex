import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.Sums
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Recurrence
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonIdentity
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.EulerProduct

noncomputable section

open Polynomial

namespace PadicSections
namespace G

open Classical in
def KloostermanFixedPointFormula : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar 2 ψ → IsOrderTwentyOneChar χ → ∀ a₀ : F, a₀ ≠ 0 → ∀ m : ℕ, 1 ≤ m →
    ∑ h : ShiftScaleGroup 2 F, KloostermanWeight χ h *
        (((Fintype.card F ^ m : ℕ) : AlgebraicClosure ℚ) - 1 - (KloostermanFixedPointCount a₀ m h : AlgebraicClosure ℚ)) =
      -(((2 * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ)) * KloostermanSumExtension ψ χ (a₀ ^ 21) m

theorem kloostermanCount_of_fixedPoint_of_primeSum (hFix : KloostermanFixedPointFormula) (hPow : KloostermanPrimeSumFormula) : KloostermanCount := by
  intro F _ _ _ hcard ψ χ hψ hχ a₀ ha₀
  obtain ⟨h0, hadd, hne, -⟩ := id hψ
  obtain ⟨c0, c1, cmul, -⟩ := id hχ
  have ht : a₀ ^ 21 ≠ 0 := pow_ne_zero _ ha₀
  let d : MonicIrreduciblePoly F → ℕ := fun P => P.1.natDegree
  let c : MonicIrreduciblePoly F → AlgebraicClosure ℚ := fun P => KloostermanPolyCharacter ψ χ (a₀ ^ 21) P.1
  have hd : ∀ P, 1 ≤ d P := fun P => by
    have := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible P.2.2)
    exact this
  have hfin : ∀ n : ℕ, {P : MonicIrreduciblePoly F | d P = n}.Finite := by
    intro n
    have hr : (Set.range (QuadraticPolyCharacterCoeff.phi (F := F) n)).Finite := Set.finite_range _
    refine (hr.preimage (Subtype.val_injective.injOn)).subset ?_
    intro P hP
    simp only [Set.mem_preimage]
    rw [← QuadraticPolyCharacterCoeff.phi_range]
    exact ⟨P.2.1, hP⟩
  obtain ⟨-, hrec⟩ := EffectiveDivisorNewtonIdentity.newton_holds (AlgebraicClosure ℚ) (MonicIrreduciblePoly F) d c hd hfin
  have hA : ∀ n, EffectiveDivisorNewtonIdentity.effSum d c n = MonicPolynomialCharacterSums.A ψ χ (a₀ ^ 21) n := fun n =>
    monicPolyEulerProduct_holds F (AlgebraicClosure ℚ) (KloostermanPolyCharacter ψ χ (a₀ ^ 21)) (kloostermanPolyCharacter_one _ h0 c1)
      (fun f g hf hg => kloostermanPolyCharacter_mul _ hadd c0 cmul f g hf hg) n
  have hneg : -(a₀ ^ 21) = a₀ ^ 21 := by
    have : (2 : F) = 0 := CharTwo.two_eq_zero
    linear_combination (-(a₀ ^ 21)) * this
  obtain ⟨α, β, hab, hab2, hpow⟩ := PowerSumRecurrence₂.roots (TwistedKloostermanSum ψ χ (a₀ ^ 21)) (64 * χ (a₀ ^ 21))
    (EffectiveDivisorNewtonIdentity.powSum d c) (MonicPolynomialCharacterSums.A ψ χ (a₀ ^ 21)) (MonicPolynomialCharacterSums.A0 _ h0 c1) (MonicPolynomialCharacterSums.A1 _)
    (by rw [MonicPolynomialCharacterSums.A2 _ h0 hadd hne c0 ht, hcard, hneg]; norm_num)
    (fun k hk => MonicPolynomialCharacterSums.A3 _ hadd hne k hk)
    (fun n hn => by rw [← hA n]; simp_rw [← hA]; exact hrec n hn)
  refine ⟨α, β, hab, hab2, fun m hm => ?_⟩
  have hpN : ((2 * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero, hcard]; norm_num
  rw [hFix F hcard ψ χ hψ hχ a₀ ha₀ m hm]
  rw [← hpow m hm, hPow F hcard ψ χ hψ hχ _ ht m hm]
  field_simp

end G
end PadicSections
