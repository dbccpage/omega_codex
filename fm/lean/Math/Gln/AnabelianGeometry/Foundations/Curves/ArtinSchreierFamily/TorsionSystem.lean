import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem

noncomputable section

namespace PadicSections
namespace G

def NsmulTorsion (J : Type) [AddCommGroup J] (n : ℕ) : AddSubgroup J where
  carrier := {x | n • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha, neg_zero]

def HasJacobianTorsionActions (l p : ℕ) [Fact l.Prime] (F : Type) [Field F] [Fintype F] : Prop :=
  ∃ (J : Type) (_ : AddCommGroup J) (ρ : HE.GK (RatFunc F) →* (AddMonoid.End J)ˣ)
    (τ : ShiftScaleGroup p F →* (AddMonoid.End J)ˣ),
    (∀ x : J, ∃ c : ℕ, (l ^ c) • x = 0) ∧ (∀ x : J, ∃ y : J, l • y = x) ∧
    {x : J | l • x = 0}.Finite ∧
    (∀ g h, ρ g * τ h = τ h * ρ g) ∧
    (∀ x : J, IsOpen {g : HE.GK (RatFunc F) | ((ρ g : AddMonoid.End J) x) = x}) ∧
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
      ∀ g, HE.InertAt g w → ρ g = 1) ∧
    ∀ t₀ : F, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup p F, ∀ c : ℕ, 1 ≤ c →
      ∀ (Mc : Type) [AddCommGroup Mc] [Module (ZMod (l ^ c)) Mc] (e : Mc ≃+ NsmulTorsion J (l ^ c))
        (T : Mc →ₗ[ZMod (l ^ c)] Mc),
        (∀ x y : Mc, ((e y : NsmulTorsion J (l ^ c)) : J) = ((ρ g ^ m * τ h : (AddMonoid.End J)ˣ) : AddMonoid.End J) (e x : J) →
          T y = (Fintype.card F ^ m) • x) →
        ((QuadraticFixedPointCount p t₀ m h + 1 : ℕ) : ZMod (l ^ c)) =
          1 + ((Fintype.card F ^ m : ℕ) : ZMod (l ^ c)) - LinearMap.trace (ZMod (l ^ c)) Mc T

def JacobianTorsionActionsExist : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 → HasJacobianTorsionActions l p F

def DualTateModuleExists : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
    HasJacobianTorsionActions l p F → HasQuadraticFamilyTateModule l p F

theorem quadraticFamilyTateModuleExists_of_torsionActions (hG : JacobianTorsionActionsExist) (hL : DualTateModuleExists) : QuadraticFamilyTateModuleExists := by
  intro l p _ hp hp2 hlp F _ _ _ hF
  exact hL l p hp hp2 hlp F hF (hG l p hp hp2 hlp F hF)

end G
end PadicSections
