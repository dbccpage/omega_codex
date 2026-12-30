import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def TC0 : Prop := ∀ (Ω F F' : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] (q : F →ₐ[Ω] F'),
  IsFunField Ω F → IsFunField Ω F' → ∃ (F'' : Type) (_ : Field F'') (_ : Algebra Ω F'') (q₀ : F →ₐ[Ω] F'') (d : ℕ) (e : Fin d → (F' →ₐ[Ω] F'')),
    0 < d ∧ IsFunField Ω F'' ∧ (∀ k, (e k).comp q = q₀) ∧ Function.Injective e ∧ (∀ φ : F' →ₐ[Ω] F'', φ.comp q = q₀ → ∃ k, e k = φ) ∧
    ∀ a : F'', (∀ g : F'' ≃ₐ[Ω] F'', (g : F'' →ₐ[Ω] F'').comp q₀ = q₀ → g a = a) → a ∈ Set.range q₀
def TCg : Prop := ∀ (Ω F F' F'' : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field F] [Field F'] [Field F''] [Algebra Ω F] [Algebra Ω F'] [Algebra Ω F'']
  (q : F →ₐ[Ω] F') (q₀ : F →ₐ[Ω] F'') (d : ℕ) (e : Fin d → (F' →ₐ[Ω] F'')), 0 < d → IsFunField Ω F → IsFunField Ω F' → IsFunField Ω F'' →
  (∀ k, (e k).comp q = q₀) → Function.Injective e → (∀ φ : F' →ₐ[Ω] F'', φ.comp q = q₀ → ∃ k, e k = φ) →
  (∀ a : F'', (∀ g : F'' ≃ₐ[Ω] F'', (g : F'' →ₐ[Ω] F'').comp q₀ = q₀ → g a = a) → a ∈ Set.range q₀) →
  ∀ᶠ Q : HPlace Ω F in cofinite, ∃ R : HPlace Ω F'', R.1.comap q₀.toRingHom = Q.1 ∧
    Function.Injective (fun k => R.1.comap (e k).toRingHom) ∧ ∀ E, ZarhinThetaJacobians.IsDivisorPullback₂ q (Finsupp.single Q 1) E →
      ∀ Q' : HPlace Ω F', E Q' = ((Finset.univ.filter fun k => R.1.comap (e k).toRingHom = Q'.1).card : ℤ)
def TCr : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (q : F →ₐ[Ω] F') (F'' : Type) [Field F''] [Algebra Ω F''] (M'' : GaussModel b F'')
  (q₀ : F →ₐ[Ω] F'') (d : ℕ) (e : Fin d → (F' →ₐ[Ω] F'')) (c : b.O) (ε : ℤˣ) (i : Fin M.n) (u' : ∀ i', PtL (b.r c) (M'.Fb i'))
  (x' y' : Fin M'.n → F'), IsSupersingularParameter l ε (b.r c) → M'.t = q M.t → M''.t = q₀ M.t → (∀ k, (e k).comp q = q₀) → Function.Injective e →
  (∀ φ : F' →ₐ[Ω] F'', φ.comp q = q₀ → ∃ k, e k = φ) →
  (∀ a : F'', (∀ g : F'' ≃ₐ[Ω] F'', (g : F'' →ₐ[Ω] F'').comp q₀ = q₀ → g a = a) → a ∈ Set.range q₀) →
  (∀ i', M'.LiftsAffineCoordinates (b.r c) i' (u' i') (x' i') (y' i')) →
  ∃ (x₁ y₁ : F') (x y : F) (m : ℕ) (u : PtL (b.r c) (M.Fb i)) (cx cy : b.O), M.LiftsAffineCoordinates (b.r c) i u x y ∧
    (∀ i', M'.LiftsAffineCoordinates (b.r c) i' (u' i') x₁ y₁) ∧
    ∀ j : Fin M''.n, ∃ (v : Fin d → PtL (b.r c) (M''.Fb j)) (C : PtL (b.r c) (M''.Fb j)),
      (∀ k, M''.LiftsAffineCoordinates (b.r c) j (v k) (e k x₁) (e k y₁)) ∧ M''.LiftsAffineCoordinates (b.r c) j C (algebraMap Ω F'' cx) (algebraMap Ω F'' cy) ∧
      M''.LiftsAffineCoordinates (b.r c) j (l ^ m • (∑ k, v k) + C) (q₀ x) (q₀ y)
def TraceAlongCoverReduction : Prop := TC0 → TCg → TCr → SumsOfMapsOnDiscsStatement → M0 → M1 → M2 → M3 → M7 → G0 → L0 → L2 → G1 → TraceAlongCurveMapStatement
end PadicSections.G.LocalCurveModels
