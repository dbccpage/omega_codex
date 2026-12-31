import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs

set_option autoImplicit false

open scoped NumberField Polynomial Matrix
open NumberField IsDedekindDomain DworkFamily.St Matrix
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top

def GalExt (K K' : Fld) : Prop :=
  K ≤ K' ∧ FiniteDimensional ℚ K' ∧ ((Gal K').subgroupOf (Gal K)).Normal

def SolExt (K K' : Fld) : Prop :=
  ∃ h : ((Gal K').subgroupOf (Gal K)).Normal,
    @Group.IsSolvable (↥(Gal K) ⧸ (Gal K').subgroupOf (Gal K)) (@QuotientGroup.Quotient.group _ _ _ h)

def IsPrimePowerDegreeExtension (p : ℕ) (K K' : Fld) : Prop := ∃ m : ℕ, ((Gal K').subgroupOf (Gal K)).index = p ^ m

variable {p : ℕ} [Fact p.Prime]

def HasProPImage (K : Fld) {N : ℕ} (r : Rep p N) : Prop :=
  ∃ X : GL (Fin N) (Ql p), ∀ g ∈ Gal K, ∀ a b : Fin N,
    ‖(X * r g * X⁻¹).val a b - (1 : Matrix (Fin N) (Fin N) (Ql p)) a b‖ < 1

def SolRed (K : Fld) {N : ℕ} (r : Rep p N) : Prop :=
  ∃ K₁ : Fld, GalExt K K₁ ∧ SolExt K K₁ ∧ HasProPImage K₁ r

def FinInertia (K : Fld) {N : ℕ} (r : Rep p N) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ((fun g => r g) '' ((Ine P ⊓ Gal K : Subgroup AbsGaloisRat) : Set AbsGaloisRat)).Finite

def Induces {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb) (P : Ideal Zb) : Prop :=
  ∀ z : Zb, z ∈ P ↔ spectralNorm (lf v).K (lf v).Kb (i z) < 1

def wtChar {K : Fld} [NumberField K] (v : RamanujanSelberg.Pl K) (k : (K →+* Ql p) → ℤ) (u : ((lf v).K)ˣ) : Ql p :=
  ∏ᶠ τ : {τ : (lf v).K →+* Ql p // Continuous τ},
    ((Units.map τ.1.toMonoidHom u ^ k (τ.1.comp (algebraMap K (lf v).K)) : (Ql p)ˣ) : Ql p)

def IsOrdinaryRegularWeight (K : Fld) [NumberField K] {N : ℕ} (r : Rep p N) (k : (K →+* Ql p) → Fin N → ℤ) : Prop :=
  (∀ τ, StrictAnti (k τ)) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    ∃ (K₁ : Fld) (X : GL (Fin N) (Ql p)) (χ : Fin N → AbsGaloisRat → Ql p), K ≤ K₁ ∧ FiniteDimensional ℚ K₁ ∧
      (∀ g ∈ DecompositionGroupAt P ⊓ Gal K₁, ∀ a b : Fin N,
        (b < a → (X * r g * X⁻¹).val a b = 0) ∧ (X * r g * X⁻¹).val a a = χ a g) ∧
      ∀ art : LocalCorrespondence.ArtinMapFamily, LocalCorrespondence.IsArt art → ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i → Induces i P →
        ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → g ∈ Gal K₁ → RegularReciprocity.St.IsWeilGroupImage i w g →
          ∀ j : Fin N, χ j g = wtChar v (fun τ => k τ j) (art (lf v) w)

def Constituent (K' : Fld) {N n : ℕ} (r : Rep p N) (ρ : Rep p n) : Prop :=
  0 < n ∧ IsRep K' ρ ∧ RegularReciprocity.St.Irr K' ρ ∧
  ∃ (V V' : Submodule (Ql p) (Fin N → Ql p)) (f : (Fin N → Ql p) →ₗ[Ql p] (Fin n → Ql p)),
    RegularReciprocity.St.Stab K' r V ∧ RegularReciprocity.St.Stab K' r V' ∧ V' ≤ V ∧ V.map f = ⊤ ∧ V ⊓ LinearMap.ker f = V' ∧
    ∀ g ∈ Gal K', ∀ x ∈ V, f ((r g).val *ᵥ x) = (ρ g).val *ᵥ f x

def IrrOpen (K' : Fld) {n : ℕ} (ρ : Rep p n) : Prop :=
  ∀ K'' : Fld, K' ≤ K'' → FiniteDimensional ℚ K'' → RegularReciprocity.St.Irr K'' ρ

def twist {F : Type} [Field F] [NumberField F] {n : ℕ} (s : ℂ) (φ : RamanujanSelberg.G F n → ℂ) : RamanujanSelberg.G F n → ℂ :=
  fun g => ((AutomorphicRepresentation.adelicAbs (GeneralLinearGroup.det g).val : ℝ) : ℂ) ^ s * φ g

def HasWt {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (k : (F →+* ℂ) → Fin n → ℤ) : Prop :=
  ∀ τ : F →+* ℂ, ∃ φ ∈ π.V, φ ∉ π.W ∧
    RamanujanSelberg.HasInfinitesimalCharacter τ (twist ((1 - (n : ℂ)) / 2) φ) (Finset.univ.val.map fun i => ((k τ i : ℤ) : ℂ))

def HasWtι (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {n : ℕ} (π : AutomorphicRepresentation.Rep K n) (k : (K →+* Ql p) → Fin n → ℤ) : Prop :=
  HasWt π fun τ => k (ι.symm.toRingHom.comp τ)

def WeilDeligneCompatible (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] {n : ℕ} (ρ : Rep p n) (π : AutomorphicRepresentation.Rep K n) : Prop :=
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rc : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rc →
    ∀ v : RamanujanSelberg.Pl K, (p : 𝓞 K) ∉ v.asIdeal → (∃ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π) ∧
      ∀ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π →
        ∀ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) ((1 - (n : ℂ)) / 2)

def MatchUnr (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] {n : ℕ} (ρ : Rep p n) (π : AutomorphicRepresentation.Rep K n) : Prop :=
  ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl K), P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 K) →
    ∃ a : Multiset ℂ, π.HasSatakeParameters v a ∧ RegularReciprocity.St.MatchAt ι 0 ρ P v a

def Belongs (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] {n : ℕ} (ρ : Rep p n) : Prop :=
  ∃ k : (K →+* Ql p) → Fin n → ℤ, IsOrdinaryRegularWeight K ρ k ∧
    ∃ π : AutomorphicRepresentation.Rep K n, π.Cuspidal ∧ HasWtι ι π k ∧ WeilDeligneCompatible ι K ρ π

def Splits (p : ℕ) (E : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → DecompositionGroupAt P ≤ Gal E

def ImQuad (E : Fld) : Prop :=
  ∃ (x : Qb) (d : ℕ), 0 < d ∧ x ^ 2 = -(d : Qb) ∧ E = IntermediateField.adjoin ℚ {x} ∧ Module.finrank ℚ E = 2

def IsRealBiquadratic (B : Fld) : Prop :=
  ∃ (x y : Qb) (d₁ d₂ : ℕ), x ^ 2 = (d₁ : Qb) ∧ y ^ 2 = (d₂ : Qb) ∧ B = IntermediateField.adjoin ℚ {x, y} ∧
    Module.finrank ℚ B = 4

def ProPImageFieldHypothesis (K : Fld) {N : ℕ} (r : Rep p N) : Prop :=
  HasProPImage K r ∧ (∃ E : Fld, ImQuad E ∧ Splits p E ∧ E ≤ K) ∧ cyc p ≤ K ∧ ∃ B : Fld, IsRealBiquadratic B ∧ Splits p B ∧ B ≤ K

def resWt {K K' : Fld} (h : K ≤ K') {N : ℕ} (k : (K →+* Ql p) → Fin N → ℤ) : (K' →+* Ql p) → Fin N → ℤ :=
  fun τ => k (τ.comp (IntermediateField.inclusion h).toRingHom)

end ArtinAllFieldsProofs.Top

namespace ArtinAllFieldsProofs.Top

def OddPrimeGaloisRepTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N)
    (k : (K →+* Ql p) → Fin N → ℤ), IsRep K r → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r → IsOrdinaryRegularWeight K r k →
    ∃ (K' : Fld) (_ : NumberField K'), GalExt K K' ∧ (SolRed K r → SolExt K K') ∧
      ∀ (n : ℕ) (ρ : Rep p n), Constituent K' r ρ → Belongs ι K' ρ

def OrdinaryPotentialAutomorphy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N)
    (k : (K →+* Ql p) → Fin N → ℤ), 2 ≤ N → IsRep K r → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r → IsOrdinaryRegularWeight K r k → IrrOpen K r →
    ∃ (K' : Fld) (_ : NumberField K') (h : K ≤ K'), GalExt K K' ∧ (ProPImageFieldHypothesis K r → IsPrimePowerDegreeExtension p K K') ∧
      ∃ π : AutomorphicRepresentation.Rep K' N, π.Cuspidal ∧ HasWtι ι π (resWt h k) ∧ WeilDeligneCompatible ι K' r π

def FiniteInertiaTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N)
    (k : (K →+* Ql p) → Fin N → ℤ), IsRep K r → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r → FinInertia K r → IsOrdinaryRegularWeight K r k →
    ∃ (K' : Fld) (_ : NumberField K'), GalExt K K' ∧ (SolRed K r → SolExt K K') ∧
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K' P r) ∧
      ∀ (n : ℕ) (ρ : Rep p n), Constituent K' r ρ → IrrOpen K' ρ ∧
        ∃ k' : (K' →+* Ql p) → Fin n → ℤ, IsOrdinaryRegularWeight K' ρ k' ∧
          ∃ π : AutomorphicRepresentation.Rep K' n, π.Cuspidal ∧ HasWtι ι π k' ∧ MatchUnr ι K' ρ π

end ArtinAllFieldsProofs.Top
