import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ShapeStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.FrobeniusPowerValuation
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape ArtinGalois.Fam.BlockValuations
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

abbrev CompositumField₂ {B : Base} {D : Datum B} (A : F0 D) : Type := ↥(D.kF ⊔ A.M)

def FrobPow : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D),
  ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ∀ P f, Lies P w → IsFrob D.K P f → A.ω f = -1 → ∀ bl : ArtinGalois.Fam.InertHeckePolyShape.Blk A f⁻¹,
    ∃ d : ℕ, Odd d ∧ ∀ k, ∃ φ, IsFrob (D.kF ⊔ A.M) ((A.t (bl.x k))⁻¹ • P) φ ∧
      A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k)) = A.xi φ ^ (-(d : ℤ))

def HeckeFrob : Prop := ∀ [CanP], AutomorphicInputs → ArtinGalois.Fam.DescentsExistUnique.WtPsi → ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B),
  InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → A.ValIn c →
  ∀ (η : A.Wax →* (Ql B.p)ˣ) (τ0 : D.F →+* Ql B.p), A.Ari η → Shape A η τ0 →
  ∃ σ : Qb →+* Ql B.p, ∀ Q : Ideal Zb, Q.IsMaximal → (B.p : Zb) ∉ Q → ∀ φ, IsFrob (D.kF ⊔ A.M) Q φ →
    ∃ (h : ℕ) (α : 𝓞 (CompositumField₂ A)) (ζ : Ql B.p) (e : ℤ), 0 < h ∧ α ≠ 0 ∧ Ideal.span {α} = Q.under (𝓞 (CompositumField₂ A)) ^ h ∧
      IsOfFinOrder ζ ∧ (e = 1 ∨ e = -1) ∧
      (η (A.xi φ) : Ql B.p) ^ h = ζ * σ ((α : CompositumField₂ A) : Qb) ^ e * σ (A.c0 ((α : CompositumField₂ A) : Qb)) ^ (-e)

def PrimesApart : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D),
  ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ∀ P f, Lies P w → IsFrob D.K P f → A.ω f = -1 → ∀ bl : ArtinGalois.Fam.InertHeckePolyShape.Blk A f⁻¹,
    (Function.Injective bl.x ∧ Function.Injective bl.y ∧ ∀ k k', bl.x k ≠ bl.y k' ∧ bl.x k ≠ bl.z ∧ bl.y k ≠ bl.z) →
    (∀ k k', k ≠ k' →
      ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) ≠ ((A.t (bl.x k'))⁻¹ • P).under (𝓞 (CompositumField₂ A))) ∧
    ∀ k k', (A.c0⁻¹ • (A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) ≠ ((A.t (bl.x k'))⁻¹ • P).under (𝓞 (CompositumField₂ A))

def OrdAt2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ : Qb →+* Ql p) (E : Subfield (Ql p)), FiniteDimensional ℚ E →
  ∀ k : Fld, FiniteDimensional ℚ k → ∀ c : AbsGaloisRat,
  ∃ S : Finset ℕ, 0 ∉ S ∧ ∀ Q : Ideal Zb, Q.IsMaximal → (∀ l ∈ S, (l : Zb) ∉ Q) →
  ∃ (L : Subfield (Ql p)) (v : Ql p → ℤ), E ≤ L ∧ (∀ x : k, σ x ∈ L ∧ σ (c x) ∈ L) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) ∧
    ∀ (α : 𝓞 k) (h : ℕ) (Q' : Ideal Zb), Q'.IsMaximal → Ideal.span {α} = Q'.under (𝓞 k) ^ h →
      v (σ ((α : k) : Qb)) = (if Q'.under (𝓞 k) = Q.under (𝓞 k) then (h : ℤ) else 0) ∧
      v (σ (c ((α : k) : Qb))) = (if Q'.under (𝓞 k) = (c⁻¹ • Q).under (𝓞 k) then (h : ℤ) else 0)

def ValuationOfFrobeniusPower : Prop := FrobPow → HeckeFrob → PrimesApart → OrdAt2 → ArtinGalois.Fam.BlockValuations.CharacterValuationAtAlmostAllPlaces
end ArtinGalois.Fam.FrobeniusPowerValuation
