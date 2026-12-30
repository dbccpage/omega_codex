import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

def RestrictionIsGaussPoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (q : F' →ₐ[Ω] F) i,
  ∃ u, LiesOverGaussPoint₂ b u ((M.V i).comap q.toRingHom)

def RestrictionResidueMap : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (q : F' →ₐ[Ω] F) i i',
  (M.V i).comap q.toRingHom = M'.V i' → ∃ q' : M'.Fb i' →ₐ[κ] M.Fb i, ∀ a, M.red i (q a) = q' (M'.red i' a)

def RestrictionAlmostAllDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (q : F' →ₐ[Ω] F) i i',
  (M.V i).comap q.toRingHom = M'.V i' → ∀ q' : M'.Fb i' →ₐ[κ] M.Fb i, (∀ a, M.red i (q a) = q' (M'.red i' a)) →
    ∀ᶠ W in cofinite, ∃ W', W.1.comap q'.toRingHom = W'.1 ∧ M.Gd ⟨i, W⟩ ∧ M'.Gd ⟨i', W'⟩ ∧
      ∀ Q Q', M.PlaceReducesTo₂ Q ⟨i, W⟩ → Q.1.comap q.toRingHom = Q'.1 → M'.PlaceReducesTo₂ Q' ⟨i', W'⟩

theorem gaussPointRestriction_of_clauses (hA : RestrictionIsGaussPoint) (hB : RestrictionResidueMap) (hC : RestrictionAlmostAllDiscs) : M7 := by
  intro l _ Ω κ F _ _ _ _ b M F' _ _ M' q i
  refine ⟨hA l Ω κ F b M F' M' q i, fun i' h => ?_⟩
  obtain ⟨q', hq'⟩ := hB l Ω κ F b M F' M' q i i' h
  exact ⟨q', hq', hC l Ω κ F b M F' M' q i i' h q' hq'⟩

end PadicSections.G.LocalCurveModels
