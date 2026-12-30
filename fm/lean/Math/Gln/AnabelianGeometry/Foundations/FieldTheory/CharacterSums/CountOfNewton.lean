import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.MonicSums
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Recurrence

noncomputable section

open Polynomial

namespace PadicSections
namespace G

theorem quadraticFamilyCount_of_parts (hFix : QuadraticFixedPointFormula) (hPow : QuadraticPrimeSumFormula) (hEul : MonicPolyEulerProduct)
    (hNew : EffectiveDivisorNewtonIdentity.EulerProductNewtonIdentity) : QuadraticFamilyCount := by
  intro p _ hp hp2 F _ _ _ hcard ψ χ hψ hχ t₀
  refine ⟨quadraticGaussSumProduct_ne_zero hp hp2 hcard hψ hχ t₀, ?_⟩
  obtain ⟨h0, hadd, hne, -⟩ := id hψ
  obtain ⟨c0, c1, cmul, -⟩ := id hχ
  have h2 := GaussSumProductNonzero.two_ne (F := F) hp hp2
  let d : MonicIrreduciblePoly F → ℕ := fun P => P.1.natDegree
  let c : MonicIrreduciblePoly F → AlgebraicClosure ℚ := fun P => QuadraticPolyCharacter ψ χ t₀ P.1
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
  obtain ⟨-, hrec⟩ := hNew (AlgebraicClosure ℚ) (MonicIrreduciblePoly F) d c hd hfin
  have hA : ∀ n, EffectiveDivisorNewtonIdentity.effSum d c n = QuadraticPolyCharacterSums.A ψ χ t₀ n := fun n =>
    hEul F (AlgebraicClosure ℚ) (QuadraticPolyCharacter ψ χ t₀) (quadraticPolyCharacter_one t₀ h0 c1)
      (fun f g hf hg => quadraticPolyCharacter_mul t₀ hadd cmul f g hf hg) n
  obtain ⟨α, β, hab, hab2, hpow⟩ := PowerSumRecurrence₂.roots (TwistedQuadraticSum ψ χ t₀) (QuadraticGaussSumProduct ψ χ t₀)
    (EffectiveDivisorNewtonIdentity.powSum d c) (QuadraticPolyCharacterSums.A ψ χ t₀) (QuadraticPolyCharacterSums.A0 t₀ h0 c1) (QuadraticPolyCharacterSums.A1 t₀)
    (QuadraticPolyCharacterSums.A2 t₀ hadd) (fun k hk => QuadraticPolyCharacterSums.A3 t₀ hadd hne h2 k hk)
    (fun n hn => by rw [← hA n]; simp_rw [← hA]; exact hrec n hn)
  refine ⟨α, β, hab, hab2, fun m hm => ?_⟩
  have hpN : ((p * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    refine mul_ne_zero hp.ne_zero ?_
    rw [hcard]
    have := hp.two_le
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  rw [hFix p hp hp2 F hcard ψ χ hψ hχ t₀ m hm]
  rw [← hpow m hm, ← hPow p hp hp2 F hcard ψ χ hψ hχ t₀ m hm]
  field_simp
  all_goals rfl

end G
end PadicSections
