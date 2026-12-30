import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
def ExactMonodromy : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)), C < l → 1 < n → Fd K → n * n < (Gal (cyc l)).relIndex (Gal K) →
  IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → Big K (red r) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → HasIwahoriFixedVector π P → ∀ (s : ℕ) (b : Fin s → ℕ), (∀ j, 0 < b j) → ∑ j, b j = n →
    (HasParahoricFixedVector π P b ↔ ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen r g).val)
def IharaSystemAnyWeightWithLevel : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι wt
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a) (T : Finset (Ideal Zb)) (lo hi : ℤ), C < l → IsParahoricFormOfWeight K ι wt π' R' Y → Y.T ⊆ T →
  Cov l K T (Y.U K) → CongruentFormsCrystallineInBox K ι wt (red R') T lo hi →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → Res (kp K) K T E (red R') →
    ∃ (d : ℕ) (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), Sys (kp K) K T (red R') (LocalConditionPoints K ι wt Y lo hi) M₀ ∧
      (∃ x, AutomorphyLiftingStatement.Iso (Gal K) (gen R') (gen ((M₀ true).r x))) ∧
      ∀ x, ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) ((M₀ true).r x) ∧
        ∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P)
def FirstLiftingUnipotentWithLevel : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι wt
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a) (T₁ : Finset (Ideal Zb)) (lo hi : ℤ), C < l → IsParahoricFormOfWeight K ι wt π' R' Y → ExY Y R' →
  IsRepresentativesOverEll l K T₁ → CongruentFormsCrystallineInBox K ι wt (red R') T₁ lo hi → ∀ R, Tgt K R R' (Y.U K) → ExY Y R →
  (∀ P ∈ T₁, simB PadicHodge.D a l K P R R') → ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) R ∧
    ∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P)
def ParDom : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (P : Ideal Zb) (s s' : ℕ)
  (b : Fin s → ℕ) (b' : Fin s' → ℕ), 0 < n → π.Unitary → HasParahoricFixedVector π P b → (∀ j, 0 < b' j) → ∑ j, b' j = n →
  (∀ I : Finset (Fin s'), ∃ J : Finset (Fin s), J.card ≤ I.card ∧ ∑ j ∈ I, b' j ≤ ∑ j ∈ J, b j) → HasParahoricFixedVector π P b'
def UnP : Prop := ∀ (l n c e' : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι w θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (Ψ : Cusp M (Fin n)) (ρ : Rep n (Ol l)), HarrisFieldsEveryRank c L M M L σ →
  AuxiliaryInducedCharacterData L M M L σ ι e' w ∅ θ W χ → 0 < n → n + 2 * e' = n * c → B.Unitary → Ψ.Unitary →
  IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) → IsAttachedHalfExponent Ψ ι (hf n) ρ → IsRep (Gal L) ρ → ∀ P : Ideal Zb, P.IsMaximal →
  loc L P ≤ Gal M → ∀ (s : ℕ) (β : Fin s → ℕ), (∀ j, 0 < β j) → ∑ j, β j = n → HasParahoricFixedVector B P (fun j => c * β j) →
    HasParahoricFixedVector Ψ P β
def HarrisStepWithLevel : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l s : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι h (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)) (Y : TameTypeData l n), C < l → n * n < (Gal (cyc l)).relIndex (Gal K) → Sw K ι s h π r R (Y.U K) →
  Y.Ok K ∅ (red r) → (∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P)) → ExY Y r → ExY Y R → ∀ P₀ ∈ Y.T,
  ∃ (M : Fld) (_ : NumberField M) (A : Cusp M (Fin n)), FieldTower₃ K M ∧ IsUnitaryConjSelfDual A ∧ IsAttachedHalfExponent A ι (hf n) R ∧
    ∃ g ∈ Gal K, HasParahoricFixedVector A (g • P₀) (Y.n P₀)
end AutomorphyLifting.Y
