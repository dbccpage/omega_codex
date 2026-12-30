import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField

noncomputable section

namespace PadicSections
namespace G
namespace GeometricTowerConstants

open B

private theorem powIter {M : Type} [Monoid M] (x : M) (p n : ℕ) (h : x ^ (p ^ n) = x) :
    ∀ m : ℕ, x ^ (p ^ (n * m)) = x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem setEq (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    (hp : p.Prime) :
    HE.kSet (K := K) p = constSet ka (AlgebraicClosure K) := by
  haveI := Fact.mk hp
  letI := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card, hf]
  have hf1 : 1 ≤ (f : ℕ) := f.2
  ext x
  constructor
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [hq, ← pow_mul, mul_comm]
    exact powIter x p n hx f
  · rintro ⟨n, hn, hx⟩
    refine ⟨(f : ℕ) * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [pow_mul]
    rw [hq] at hx
    exact hx

theorem constantsClosure_eq (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    (hp : p.Prime) : GeometricTowerFields.kk p K = closureConstantSubfield ka K := by
  show Subfield.closure _ = Subfield.closure _
  rw [setEq p ka K hp]

theorem adjClosure (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (s : Set Ω) :
    IntermediateField.adjoin K ((Subfield.closure s : Subfield Ω) : Set Ω) =
      IntermediateField.adjoin K s := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    exact Subfield.closure_le.2 (IntermediateField.subset_adjoin K s)
  · exact IntermediateField.adjoin.mono K _ _ Subfield.subset_closure

theorem constantExtension_eq (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    (hp : p.Prime) : GeometricTowerFields.LL p K = ConstantFieldCompositum₃ ka K := by
  show IntermediateField.adjoin K _ = IntermediateField.adjoin K _
  rw [constantsClosure_eq p ka K hp]
  exact adjClosure K _ _

end GeometricTowerConstants
end G
end PadicSections

namespace PadicSections
namespace G
namespace GeometricTowerConstants

open B

theorem funTr {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (k₁ k₂ : Subfield Ω)
    (L₁ L₂ : IntermediateField K Ω) (hk : k₁ = k₂) (hL : L₁ = L₂)
    (i₁ : Algebra k₁ L₁) (i₂ : Algebra k₂ L₂)
    (h₁ : ∀ x : k₁, ((@algebraMap k₁ L₁ _ _ i₁ x : L₁) : Ω) = x)
    (h₂ : ∀ x : k₂, ((@algebraMap k₂ L₂ _ _ i₂ x : L₂) : Ω) = x) :
    @IsFunField k₂ L₂ _ _ i₂ → @IsFunField k₁ L₁ _ _ i₁ := by
  subst hk hL
  have : i₁ = i₂ := Algebra.algebra_ext _ _ (fun x => Subtype.ext ((h₁ x).trans (h₂ x).symm))
  subst this
  exact id

theorem geometricTower_constants_holds : GeometricTowerFields.ConstP := by
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hK n R _ _ _ S _ _ _ _
  have hk := constantsClosure_eq p ka K hp
  have hL := constantExtension_eq p ka K hp
  have hcA : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap ka (AlgebraicClosure K)).injective p
  have hl : l.Prime := Fact.out
  refine ⟨?_, ?_, ?_, inferInstance, Algebra.IsAlgebraic.tower_top (K := K) (GeometricTowerFields.LL p K), ?_⟩
  · rw [hk]; exact isAlgClosed_closureConstantSubfield ka K
  · rw [hk]; exact closureConstantSubfield_isAlgebraicOverFiniteField ka K
  · letI := constantExtensionAlgebra ka K
    exact funTr _ _ _ _ hk hL _ (constantExtensionAlgebra ka K) (fun _ => rfl) (fun _ => rfl) (constantExtension_isFunField ka K hK)
  · intro h
    have h1 : (l : AlgebraicClosure K) = 0 := by
      rw [← map_natCast (GeometricTowerFields.kk p K).subtype l, h, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (AlgebraicClosure K) p l).1 h1
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h2).symm

end GeometricTowerConstants
end G
end PadicSections

end
