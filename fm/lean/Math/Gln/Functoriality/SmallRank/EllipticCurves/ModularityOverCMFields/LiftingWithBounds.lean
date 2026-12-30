import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageStatements
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.BigImage
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields
def SatisfiesRamanujanBound {F : Fld} [NumberField F] (π : Cusp F (Fin 2)) : Prop := ∀ P hP, Sph π P →
  ∃ t : ℝ, (hp2 π P hP).coeff 1 = -(t : ℂ) ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq F P : ℝ)
def Has {l : ℕ} [Fact l.Prime] (F : Fld) (R : Rep 2 (Ol l)) : Prop := ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal →
  Off B P → ∀ φ, IsFrob F P φ → ∃ a : ℤ, (gen R φ⁻¹).val.trace = (a : Ql l) ∧ a ^ 2 ≤ 4 * (GaloisComparison.qq F P : ℤ)
def Lift' : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π' : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → IsLiftingTarget F U R → Lev U π' →
  HeckeCongruentResidual ι B U π' (red R) → SatisfiesRamanujanBound π' → Has F R →
  ∃ π : Cusp F (Fin 2), Lev U π ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def WeightZeroTempered : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (π : Cusp F (Fin 2)), W0 π → SatisfiesRamanujanBound π
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields
def HasseBoundAtOnePlace {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) (B : Finset ℕ) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) : Prop :=
  ∃ P : Ideal Zb, P.IsMaximal ∧ Cmp l F B U P ∧ ∀ φ, IsFrob F P φ →
    ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq F P : ℝ)
def ModularityLiftingOnePlaceBound : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π' : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → IsLiftingTarget F U R → Lev U π' →
  HeckeCongruentResidual ι B U π' (red R) → SatisfiesRamanujanBound π' → HasseBoundAtOnePlace ι F B U R →
  ∃ π : Cusp F (Fin 2), Lev U π ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def Lift1Of : Prop := ModularityLiftingOnePlaceBound → Lift'
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial EllipticTateModule
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open TotallyRealModularity (hp2 pl IsEllipticCurveGaloisRep)
noncomputable section
namespace ModularityOverCMFields
def IsCMNumberField₃ (K : Fld) : Prop := ∃ _ : NumberField K, IsCMField K
section
variable {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime]
structure IsDihedralCMDatum (F M : Fld) (θ : G → (Ol l)ˣ) (σ : Fin 2 → G) (T : Rep 2 (Ol l)) : Prop where
  qd : IsQuadraticExtensionFld F M
  cm : IsCMNumberField₃ F ∧ IsCMNumberField₃ M
  ur : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal M
  rep : IsRep (Gal M) (c1 θ)
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1
  ht : ∃ w : (Qb →+* Ql l) → ℤ, (∀ j, w j = 0 ∨ w j = 1) ∧ (∀ j c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w j + w (j.comp (c : Qb →+* Qb)) = 1) ∧
    (∀ j, ∀ s ∈ Gal F, s ∉ Gal M → w j + w (j.comp (s : Qb →+* Qb)) = 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l M P (c1 θ) ∧ PadicHodge.D.dR 1 l M P (c1 θ) fun j => {w j}
  cos : (∀ j, σ j ∈ Gal F) ∧ ∀ g ∈ Gal F, ∃! j, (σ j)⁻¹ * g ∈ Gal M
  ind : TensorProductLifting.IsInd F M σ θ T
  det : ∀ g ∈ Gal F, eps l g * (gen T g).val.det = 1
structure LiftingChainData (C : ℕ) (F : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')) : Prop where
  bs : IsAdmissibleCMField F
  lrg : Lrg C l F ∧ Lrg C l' F
  lv : IsAuxiliaryLevelPlaceSet l F U ∧ IsAuxiliaryLevelPlaceSet l' F U
  tg : IsLiftingTarget F U R ∧ IsLiftingTarget F U S
  cmp : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → (l' : Zb) ∉ P → ∀ φ, IsFrob F P φ → ∃ H : ℤ[X],
    (S φ⁻¹).val.charpoly = H.map (Int.castRingHom _) ∧ (red R φ⁻¹).val.charpoly = H.map (Int.castRingHom _)
  dih : ∃ M θ σ T, IsDihedralCMDatum F M θ σ T ∧ ∀ g ∈ Gal F, (AutomorphyLiftingStatement.red T g).val.charpoly = (AutomorphyLiftingStatement.red S g).val.charpoly
  has : Has F R ∧ Has F S
end
def HasUniformlyBigImage (k : Fld) (W : WeierstrassCurve Qb) : Prop := ∃ B : Finset ℕ, ∀ c : ℕ,
  ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → SplC l (tf k W 5) → (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a) ∧
    ∀ e (ρ : Rep 2 ℤ_[l]), Tate k W e ρ → Full k ρ
def IsGoodAtConjugatePlaces {K : Fld} [NumberField K] (W : WeierstrassCurve K) (P : Ideal Zb) : Prop :=
  ∀ g ∈ Gal (kp K), ∃ hP, TotallyRealModularity.Good W (pl K (g • P) hP)
def Setup : Prop := ∀ (C : ℕ) (K : Fld) [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic]
  (Z : Finset (Ideal Zb)), HasUniformlyBigImage K (W.map (algebraMap K Qb)) → (∀ P ∈ Z, IsGoodAtConjugatePlaces W P) →
  ∃ (l l' : ℕ) (_ : Fact l.Prime) (_ : Fact l'.Prime) (F : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l))
    (S : Rep 2 (Ol l')), K ≤ F ∧ IsEllipticCurveGaloisRep W R ∧ LiftingChainData C F U R S ∧ ∀ P ∈ Z, (l : Zb) ∉ P ∧ (l' : Zb) ∉ P ∧
      ∀ g ∈ Gal (kp K), loc K (g • P) ≤ Gal F ∧ Spl F (g • P) ∧ g • P ∉ U
def TwistedModularCurvePointCM : Prop := ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l]) e'
  (ρ' : Rep 2 ℤ_[l']) (r : Rep 2 (ZMod l')) (S : Finset (Ideal Zb)) (A : Ideal Zb → WeierstrassCurve Qb), IsCMNumberField₃ F → IsEllipticCurveOver F W →
  5 < l → 5 < l' → l ≠ l' → Tate F W e ρ → Full F ρ → Tate F W e' ρ' → Full F ρ' → IsOpenKernelHom (Gal F) r →
  (∀ g ∈ Gal F, (r g).val.det = um l' (ez l' g)) →
  (∀ P ∈ S, P.IsMaximal ∧ Spl F P ∧ (∀ s ∈ Gal (kp F), ∃ P' ∈ S, Same F P' (s • P)) ∧ (A P = W ∨ A P = E₁) ∧
    (∃ a, GoodAt F (A P) P a) ∧ (A P = W ∨ loc F P ≤ Gal (tf F W l) ⊓ Gal (tf F (A P) l)) ∧
    TorIso F (loc F P) (A P) r ∧ Cen (loc F P) r) →
  ∃ (F₁ : Fld) (A' : WeierstrassCurve Qb), kp F ≤ F₁ ∧ TR F₁ ∧ IsEllipticCurveOver (F ⊔ F₁) A' ∧
    (∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F₁ ∧ ∃ a, GoodAt (F ⊔ F₁) A' (g • P) a) ∧
    TorIso (F ⊔ F₁) (Gal (F ⊔ F₁)) A' (md ρ) ∧ TorIso (F ⊔ F₁) (Gal (F ⊔ F₁)) A' r
def GenericTorsionForLargePrimes : Prop := ∀ p₀ : ℕ, p₀.Prime → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (A : WeierstrassCurve Qb) e
  (ρ : Rep 2 ℤ_[l]), C < l → IsEllipticCurveOver F A → Tate F A e ρ → SplC p₀ F →
  (∀ P : Ideal Zb, P.IsMaximal → (p₀ : Zb) ∈ P → ∃ a, GoodAt F A P a) → Gen F (AutomorphyLiftingStatement.red (du ρ))
def ImOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (ρ : Rep 2 ℤ_[l]), IsHom (Gal F) ρ →
  (Full F ρ → ImA F (AutomorphyLiftingStatement.red (du ρ))) ∧ ∀ (M : Fld) (θ : G → ℤ_[l]ˣ), l ≠ 2 → IsQuadraticExtensionFld F M →
    (∀ s ∈ Gal (kp F), ∀ g ∈ Gal M, s * g * s⁻¹ ∈ Gal M) → SplC l M → IsCMTypeCharacter F M θ →
    Mon F M (fun g => um l (θ g)) (md ρ) → ImB F (AutomorphyLiftingStatement.red (du ρ))
def ImIrr : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (ρb : Rep 2 (kl l)), 5 < l → IsHom (Gal F) ρb →
  (∀ g ∈ Gal F ⊓ Gal (cyc l), (ρb g).val.det = 1) → ImA F ρb ∨ ImB F ρb → Irr (Gal F ⊓ Gal (cyc l)) ρb
def IsModularByHeckeCharacters (k : Fld) [NumberField k] (W : WeierstrassCurve Qb) : Prop := ∃ A : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit A ∧ (∀ c ∈ A, c.rk = 1) ∧
  AutomorphicTensorProduct.rank A = 2 ∧ (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧ ∀ P hP a, GoodAt k W P a → AutomorphicTensorProduct.SphI A (pt k P hP).v ∧
    ∃ α β : ℂ, AutomorphicTensorProduct.satI A (pt k P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder k P) : ℝ) * (α + β) = a
def BigImageTrichotomyCM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve Qb), IsEllipticCurveOver k W → ¬ EllipticTateModule.IsDihedralCurve k W →
  ¬ IsModularByHeckeCharacters k W → HasUniformlyBigImage k W
end ModularityOverCMFields
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.M
def CMTypeCharacterPowerValues : Prop := ∀ (r w : ℕ) (δ : Qb) (B : Finset ℕ), r.Prime → 3 < r → r % 4 = 3 → w ≠ 0 → δ ^ 2 = -(r : Qb) →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N → l ≠ r → l ≠ 2 → l ∉ B →
    ∃ ψ : G → ℤ_[l]ˣ, IsCMTypeCharacter ⊥ (IntermediateField.adjoin ℚ {δ}) ψ ∧
      (∀ s, s ∉ Gal (IntermediateField.adjoin ℚ {δ}) → ψ (s * s) = -ez l s) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P →
        (∀ g ∈ Ine P ⊓ Gal (IntermediateField.adjoin ℚ {δ}), ψ g = 1) ∧
        (¬ Off B P → ∀ g ∈ loc (IntermediateField.adjoin ℚ {δ}) P, ∃ y, um l (ψ g) = y ^ w)
def GWw : Prop := ∀ (k : Fld) (A : Type) [CommGroup A] [Finite A] [IsCyclic A] (S : Finset (Ideal Zb))
  (c : Ideal Zb → A) (B : Finset ℕ) (w : ℕ), FiniteDimensional ℚ k → (∀ c, IsComplexConjugation₄ c → c ∉ Gal k) →
  (∀ z ∈ k, z ^ Nat.card A = 1 → z ^ w = 1) → (∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P ∧
    ((∃ y, c P = y ^ w) ∨ (Nat.card A : Zb) ∉ P) ∧ ∀ P' ∈ S, Same k P P' → P = P') →
  ∃ χ : G → A, IsOpenKernelHom (Gal k) χ ∧ (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1) ∧
    ∀ P ∈ S, ∀ φ, IsFrob k P φ → χ φ = c P
def TwistToPrescribedSplitValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Fld) (ψ : G → ℤ_[l]ˣ) (S : Finset (Ideal Zb)) (φ : Ideal Zb → G)
  (α : Ideal Zb → (ZMod l)ˣ) (B : Finset ℕ) (w : ℕ), IsQuadraticExtensionFld F M → (∀ c, IsComplexConjugation₄ c → c ∉ Gal M) →
  (∀ z ∈ M, z ^ (l - 1) = 1 → z ^ w = 1) → SplC l M → l ∈ B → IsCMTypeCharacter F M ψ →
  (∀ s ∈ Gal F, s ∉ Gal M → ψ (s * s) = -ez l s) →
  (∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P ∧ loc F P ≤ Gal M ∧ IsFrob F P (φ P) ∧
    ((∃ y, α P / um l (ψ (φ P)) = y ^ w) ∨ (l : Zb) ∈ P) ∧ ∀ P' ∈ S, Same F P P' → P = P') →
  ∃ (θ : G → ℤ_[l]ˣ) (r : Rep 2 (ZMod l)), IsCMTypeCharacter F M θ ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = ψ g) ∧ (∀ P ∈ S, um l (θ (φ P)) = α P) ∧
    IsOpenKernelHom (Gal F) r ∧ (∀ g ∈ Gal F, (r g).val.det = um l (ez l g)) ∧ Mon F M (fun g => um l (θ g)) r
def ConjugationSwapsPlaces {l : ℕ} [Fact l.Prime] (θ : G → ℤ_[l]ˣ) : Prop := ∀ (P : Ideal Zb) (c : G), P.IsMaximal → (l : Zb) ∈ P → IsComplexConjugation₄ c →
  ((∀ g ∈ Ine P, θ g = ez l g) ↔ ∀ g ∈ Ine (c • P), θ g = 1)
def DihedralInducedLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (K M : Fld) (ρ : Rep 2 ℤ_[l]) (θ : G → ℤ_[l]ˣ), l ≠ 2 → IsCMNumberField₃ K → IsCMNumberField₃ M →
  IsQuadraticExtensionFld K M → SplC l M → IsCMTypeCharacter K M θ → ConjugationSwapsPlaces θ → IsHom (Gal K) ρ → (∀ g ∈ Gal K, (ρ g).val.det = ez l g) →
  Mon K M (fun g => um l (θ g)) (md ρ) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P (md ρ)) →
  ∃ θ' σ T, IsDihedralCMDatum K M θ' σ T ∧ ∀ g ∈ Gal K, (AutomorphyLiftingStatement.red T g).val.charpoly = (AutomorphyLiftingStatement.red (du ρ) g).val.charpoly
def FrobeniusRootsAndCMFields : Prop := (∀ (a q : ℤ) (w : ℕ), w ≠ 0 → ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N →
    ∃ x : ZMod l, (x ^ w) ^ 2 - a * x ^ w + q = 0) ∧
  (∀ M : Fld, FiniteDimensional ℚ M → ∃ w : ℕ, w ≠ 0 ∧ ∀ z ∈ M, ∀ n : ℕ, n ≠ 0 → z ^ n = 1 → z ^ w = 1) ∧
  (∀ F : Fld, IsCMNumberField₃ F → TR (kp F) ∧ IsQuadraticExtensionFld (kp F) F ∧ (∀ c, IsComplexConjugation₄ c → c ∈ Gal (kp F) ∧ c ∉ Gal F) ∧
    (∀ s ∈ Gal (kp F), ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F) ∧ (∀ E, ImaginaryQuadratic E → IsCMNumberField₃ (F ⊔ E) ∧ (E ≤ F → kp F ⊔ E = F)) ∧
    (∀ F', F ≤ F' → kp F ≤ kp F') ∧ ∀ F₁, TR F₁ → kp F ≤ F₁ → IsCMNumberField₃ (F ⊔ F₁) ∧ kp (F ⊔ F₁) = F₁) ∧
  (∀ F₁ E : Fld, TR F₁ → ImaginaryQuadratic E → IsCMNumberField₃ (F₁ ⊔ E) ∧ kp (F₁ ⊔ E) = F₁) ∧
  ∀ (k X : Fld), FiniteDimensional ℚ X → k ≤ X → ∃ X', X ≤ X' ∧ FiniteDimensional ℚ X' ∧ GalOver k X'
def V2c : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l])
  (B : Finset ℕ), C < l → IsCMNumberField₃ F → IsEllipticCurveOver F W → Tate F W e ρ → Full F ρ → IsQuadraticExtensionFld F M →
  (∀ s ∈ Gal (kp F), ∀ g ∈ Gal M, s * g * s⁻¹ ∈ Gal M) →
  ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off B P ∧ Dec P ≤ Gal F ∧ IsFrob F P φ ∧
    ∀ s ∈ Gal (kp F), s * φ * s⁻¹ ∉ Gal M ∧ (md ρ (s * φ * s⁻¹)).val.trace = 0
variable {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime]
structure Prec (F₁ E₀ M : Fld) (W A : WeierstrassCurve Qb) (ρ : Rep 2 ℤ_[l]) (ρ' : Rep 2 ℤ_[l']) (θ : G → ℤ_[l']ˣ)
    (S : Set (Ideal Zb)) (p₀ : ℕ) : Prop where
  tr : TR F₁
  real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F₁ ⊔ E₀ ∧ x ^ 2 = m
  deg : 4 ≤ Module.finrank ℚ F₁
  im : ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧ E₀ = IntermediateField.adjoin ℚ {δ}
  six : SplC 2 E₀ ∧ SplC 3 E₀
  ne : l ≠ l'
  ovr : IsEllipticCurveOver (F₁ ⊔ E₀) W ∧ IsEllipticCurveOver (F₁ ⊔ E₀) A
  tate : (∃ e, Tate (F₁ ⊔ E₀) W e ρ) ∧ ∃ e, Tate (F₁ ⊔ E₀) A e ρ'
  iso : TorIso (F₁ ⊔ E₀) (Gal (F₁ ⊔ E₀)) A (md ρ)
  qd : IsQuadraticExtensionFld (F₁ ⊔ E₀) M
  gal : ∃ M₀, ImaginaryQuadratic M₀ ∧ M = F₁ ⊔ E₀ ⊔ M₀
  cm : IsCMTypeCharacter (F₁ ⊔ E₀) M θ
  conjugationSwapsPlaces₂ : ConjugationSwapsPlaces θ
  mon : Mon (F₁ ⊔ E₀) M (fun g => um l' (θ g)) (md ρ')
  spl : SplC l (F₁ ⊔ E₀) ∧ SplC l' M
  good : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ S ∨ (l : Zb) ∈ P ∨ (l' : Zb) ∈ P) →
    (∃ a, GoodAt (F₁ ⊔ E₀) W P a) ∧ ∃ a, GoodAt (F₁ ⊔ E₀) A P a
  max : ∀ P ∈ S, P.IsMaximal ∧ loc F₁ P ≤ Gal E₀
  fin : ∃ B : Finset ℕ, ∀ P ∈ S, ¬ Off B P
  inv : ∀ P ∈ S, ∀ g ∈ Gal F₁, g • P ∈ S
  out : ∃ P ∈ S, ∃ s ∈ loc (F₁ ⊔ E₀) P, s ∉ Gal M
  full : Full (F₁ ⊔ E₀) ρ
  gen : SplC p₀ (F₁ ⊔ E₀) ∧ ∀ P : Ideal Zb, P.IsMaximal → (p₀ : Zb) ∈ P → P ∈ S
def FinalFieldExtension : Prop := ∀ p₀ : ℕ, p₀.Prime → ∃ C₀ : ℕ, ∀ (C l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F₁ E₀ M : Fld) W A
  (ρ : Rep 2 ℤ_[l]) (ρ' : Rep 2 ℤ_[l']) θ S, C₀ < l → C₀ < l' → C < l → C < l' → Prec F₁ E₀ M W A ρ ρ' θ S p₀ →
  ∃ F U, F₁ ⊔ E₀ ≤ F ∧ LiftingChainData C F U (du ρ) (du ρ') ∧ ∀ P ∈ S, loc F₁ P ≤ Gal F ∧ Spl F P ∧ P ∉ U
def FinalFieldExtensionImplication : Prop := GenericTorsionForLargePrimes → ImOf → ImIrr → DihedralInducedLift → FrobeniusRootsAndCMFields → FinalFieldExtension
def AuxiliaryChoicesCM : Prop := ∀ (C : ℕ → ℕ) (K : Fld) (W : WeierstrassCurve Qb) (Z : Finset (Ideal Zb)), IsCMNumberField₃ K → IsEllipticCurveOver K W → HasUniformlyBigImage K W →
  (∀ P ∈ Z, P.IsMaximal ∧ ∀ g ∈ Gal (kp K), ∃ a, GoodAt K W (g • P) a) →
  ∃ (p₀ l l' : ℕ) (_ : Fact l.Prime) (_ : Fact l'.Prime) (F₁ E₀ M : Fld) (A : WeierstrassCurve Qb) (e : ℕ → Fin 2 → Pt W)
    (ρ : Rep 2 ℤ_[l]) (ρ' : Rep 2 ℤ_[l']) (θ : G → ℤ_[l']ˣ) (S : Set (Ideal Zb)), p₀.Prime ∧ C p₀ < l ∧ C p₀ < l' ∧
    K ≤ F₁ ⊔ E₀ ∧ Tate K W e ρ ∧ Prec F₁ E₀ M W A ρ ρ' θ S p₀ ∧
    ∀ P ∈ Z, (l : Zb) ∉ P ∧ (l' : Zb) ∉ P ∧ ∀ g ∈ Gal (kp K), loc K (g • P) ≤ Gal F₁ ∧ g • P ∈ S
def AuxiliaryChoicesImplication : Prop := TwistedModularCurvePointCM → CMTypeCharacterPowerValues → TwistToPrescribedSplitValues → FrobeniusRootsAndCMFields → V2c → AuxiliaryChoicesCM
def SetupOf : Prop := AuxiliaryChoicesCM → FinalFieldExtension → Setup
def HasBorelStableTorsionLine (k : Fld) (W : WeierstrassCurve Qb) (l : ℕ) [Fact l.Prime] : Prop := ∃ e, ∃ (ρ : Rep 2 ℤ_[l]), Tate k W e ρ ∧
  ∃ X : GL (Fin 2) (ZMod l), ∀ g ∈ Gal k, (X * md ρ g * X⁻¹).val 1 0 = 0
structure IsAlgebraicIdeleCharacter (k : Fld) [NumberField k] (W : WeierstrassCurve Qb) (Φ : Finset (k →+* Qb)) (μ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) : Prop where
  opn : ∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1
  valueOnPrincipal : ∀ x : kˣ, (μ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹
  good : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (a : ℤ), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → GoodAt k W P a →
    ∀ b : (v.adicCompletion k)ˣ, (Valued.v (b : v.adicCompletion k) = 1 → μ (WeilDeligneTheory.R.atF v b) = 1) ∧
      (Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ) →
        (μ (WeilDeligneTheory.R.atF v b) : Qb)⁻¹ ^ 2 - a * (μ (WeilDeligneTheory.R.atF v b) : Qb)⁻¹ + normOfPlaceUnder k P = 0)
def MuEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve Qb) (B : Finset ℕ) (c : ℕ), IsEllipticCurveOver k W →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a) →
  (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime), b < l ∧ SplC l (tf k W 5) ∧ (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧ HasBorelStableTorsionLine k W l) →
  ∃ Φ μ, IsAlgebraicIdeleCharacter k W Φ μ
def MuAb : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve Qb) Φ μ, IsEllipticCurveOver k W → IsAlgebraicIdeleCharacter k W Φ μ → IsModularByHeckeCharacters k W
def BigCOf : Prop := MuEx → MuAb → BigImageTrichotomyCM
end ModularityOverCMFields.M
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.M
structure HasModLCharacterType (k : Fld) (W : WeierstrassCurve Qb) (Φ : Finset (k →+* Qb)) (N₀ : ℕ) (l : ℕ) [Fact l.Prime]
    (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ) : Prop where
  hom : IsHom (Gal k) χ
  fz : IsOpenKernelHom (Gal k) χ
  unr : ∀ (P : Ideal Zb) (a : ℤ), P.IsMaximal → GoodAt k W P a → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  frob : ∀ (P : Ideal Zb) (a : ℤ) (φ : G), P.IsMaximal → GoodAt k W P a → (l : Zb) ∉ P → IsFrob k P φ →
    (χ φ : ZMod l) ^ 2 - a * (χ φ : ZMod l) + normOfPlaceUnder k P = 0
  bad : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ N₀ = 1
  typ : ∀ (τ : k →+* Qb) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1) → ∀ g ∈ Ine P ⊓ Gal k, χ g = if τ ∈ Φ then um l (ez l g) else 1
def CommonTypeInfinitelyManyPrimes : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve Qb) (B : Finset ℕ) (c : ℕ), IsEllipticCurveOver k W →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a) →
  (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime), b < l ∧ SplC l (tf k W 5) ∧ (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧ HasBorelStableTorsionLine k W l) →
  ∃ (Φ : Finset (k →+* Qb)) (N₀ : ℕ), 0 < N₀ ∧ ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ),
    b < l ∧ SplC l k ∧ HasModLCharacterType k W Φ N₀ l j χ
def MuUnit : Prop := ∀ (k : Fld) [NumberField k] (W : WeierstrassCurve Qb) (Φ : Finset (k →+* Qb)) (N₀ : ℕ), IsEllipticCurveOver k W →
  0 < N₀ → (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ), b < l ∧ SplC l k ∧
    HasModLCharacterType k W Φ N₀ l j χ) → ∃ M : ℕ, 0 < M ∧ ∀ u : (𝓞 k)ˣ, (∏ τ ∈ Φ, τ (u : k)) ^ M = 1
def MuChar : Prop := ∀ (k : Fld) [NumberField k] (Φ : Finset (k →+* Qb)) (M : ℕ) (B₀ : Finset ℕ), 0 < M →
  (∀ u : (𝓞 k)ˣ, (∏ τ ∈ Φ, τ (u : k)) ^ M = 1) → ∃ μ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ,
    (∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) ∧
    (∀ x : kˣ, (μ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) ∧
    ∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₀, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ (WeilDeligneTheory.R.atF v b) = 1
def MuTw : Prop := ∀ (k : Fld) [NumberField k] (W : WeierstrassCurve Qb) (Φ : Finset (k →+* Qb)) (N₀ : ℕ) (B₀ : Finset ℕ)
  (μ₀ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ), IsEllipticCurveOver k W → 0 < N₀ →
  (∀ P : Ideal Zb, P.IsMaximal → Off B₀ P → ∃ a, GoodAt k W P a) →
  (∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ₀ u = 1) →
  (∀ x : kˣ, (μ₀ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) →
  (∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₀, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ₀ (WeilDeligneTheory.R.atF v b) = 1) →
  (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ), b < l ∧ SplC l k ∧
    HasModLCharacterType k W Φ N₀ l j χ) → ∃ μ, IsAlgebraicIdeleCharacter k W Φ μ
def MuExOf : Prop := CommonTypeInfinitelyManyPrimes → MuUnit → MuChar → MuTw → MuEx
def MuChar' : Prop := ∀ (k : Fld) [NumberField k] (Φ : Finset (k →+* Qb)) (M : ℕ) (B₀ : Finset ℕ), 0 < M →
  (∀ u : (𝓞 k)ˣ, (∏ τ ∈ Φ, τ (u : k)) ^ M = 1) → ∃ B₁ : Finset ℕ, B₀ ⊆ B₁ ∧ ∃ μ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ,
    (∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) ∧
    (∀ x : kˣ, (μ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) ∧
    ∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ (WeilDeligneTheory.R.atF v b) = 1
def MuExOf' : Prop := CommonTypeInfinitelyManyPrimes → MuUnit → MuChar' → MuTw → MuEx
def OmegaL : Prop := ∀ (k : Fld) [NumberField k] (W : WeierstrassCurve Qb) (Φ : Finset (k →+* Qb)) (N₀ : ℕ) (B₁ : Finset ℕ)
  (μ₀ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ), IsEllipticCurveOver k W → 0 < N₀ →
  (∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → ∃ a, GoodAt k W P a) →
  (∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ₀ u = 1) →
  (∀ x : kˣ, (μ₀ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) →
  (∀ v : HeightOneSpectrum (𝓞 k), (∀ p ∈ B₁, p.Prime → (p : 𝓞 k) ∉ v.asIdeal) →
      ∀ b : (v.adicCompletion k)ˣ, Valued.v (b : v.adicCompletion k) = 1 → μ₀ (WeilDeligneTheory.R.atF v b) = 1) →
  ∃ (U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k)) (b₀ : ℕ), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ (∀ u ∈ U, μ₀ u = 1) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ), b₀ < l → SplC l k → HasModLCharacterType k W Φ N₀ l j χ →
      ∃ ω : WeilDeligneTheory.IdeleGroup₄ k →* (kl l)ˣ, (∀ u ∈ U, ω u = 1) ∧ (∀ x : kˣ, ω (WeilDeligneTheory.principalIdele₄ k x) = 1) ∧
        (∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (a : ℤ) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
          P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → GoodAt k W P a → Valued.v (b : v.adicCompletion k) = 1 →
          ∃ o : Ol l, (o : Ql l) = j (μ₀ (WeilDeligneTheory.R.atF v b)) ∧ (ω (WeilDeligneTheory.R.atF v b) : kl l) * IsLocalRing.residue (Ol l) o = 1) ∧
        ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)) (φ : G) (b : (v.adicCompletion k)ˣ), P.IsMaximal →
          P.under (𝓞 k) = v.asIdeal → (l : Zb) ∉ P → (∃ a, GoodAt k W P a) → IsFrob k P φ →
          Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ) →
          ∃ o : Ol l, (o : Ql l) = j (μ₀ (WeilDeligneTheory.R.atF v b)) ∧
            (zk l (χ φ : ZMod l)) * ((ω (WeilDeligneTheory.R.atF v b) : kl l) * IsLocalRing.residue (Ol l) o) = 1
def ClFin : Prop := ∀ (k : Fld) [NumberField k] (U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k)), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) →
  Finite (WeilDeligneTheory.IdeleGroup₄ k ⧸ (U ⊔ (WeilDeligneTheory.principalIdele₄ k).range))
def EqZeroOfSmallAtInfinitelyManyPrimes : Prop := ∀ (z : Qb), (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l), b < l ∧ ‖j z‖ < 1) → z = 0
def MuTwOf : Prop := OmegaL → ClFin → EqZeroOfSmallAtInfinitelyManyPrimes → MuTw
end ModularityOverCMFields.M
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
noncomputable section
namespace ModularityOverCMFields.M
theorem muExOf' : MuExOf' := by
  intro hT hU hC hW k _ _ W B c hO hG hL
  obtain ⟨Φ, N₀, hN, hF⟩ := hT k W B c hO hG hL
  obtain ⟨M, hM, hu⟩ := hU k W Φ N₀ hO hN hF
  obtain ⟨B₁, hB, μ₀, h₁, h₂, h₃⟩ := hC k Φ M B hM hu
  obtain ⟨μ, hμ⟩ := hW k W Φ N₀ B₁ μ₀ hO hN
    (fun P hP hOff => hG P hP (fun p hp => hOff p (hB hp))) h₁ h₂ h₃ hF
  exact ⟨Φ, μ, hμ⟩
end ModularityOverCMFields.M
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
noncomputable section
namespace ModularityOverCMFields.FiniteOrderCorrection
variable {l : ℕ} [Fact l.Prime]

theorem root_mem {h : ℕ} (h0 : h ≠ 0) {x : Ql l} (hx : x ^ h = 1) : x ∈ Ol l :=
  AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg x) h0).1 (by rw [← norm_pow, hx, norm_one])).le

theorem root_one {h : ℕ} (h0 : h ≠ 0) (hl : h < l) {y : Ol l} (hy : y ^ h = 1) (hr : residue (Ol l) y = 1) : y = 1 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have e := geom_sum_mul y h
  rw [hy, sub_self] at e
  rcases mul_eq_zero.1 e with e | e
  · exfalso
    have e2 := congrArg (residue (Ol l)) e
    simp only [map_sum, map_pow, hr, one_pow, map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at e2
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hl ((CharP.cast_eq_zero_iff (kl l) l h).1 e2)
  · exact sub_eq_zero.1 e

def rootsOfUnityReduction₂ (h : ℕ) (h0 : h ≠ 0) (j : Qb →+* Ql l) : rootsOfUnity h Qb →* kl l where
  toFun ζ := residue (Ol l) ⟨j ((ζ : Qbˣ) : Qb), root_mem h0 (by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ζ.2]; simp)⟩
  map_one' := by
    have : (⟨j (((1 : rootsOfUnity h Qb) : Qbˣ) : Qb), root_mem h0 (by simp)⟩ : Ol l) = 1 := Subtype.ext (by simp)
    rw [this, map_one]
  map_mul' a b := by
    rw [← map_mul]; congr 1; apply Subtype.ext; simp

theorem rootsOfUnityReduction_injective (h : ℕ) (h0 : h ≠ 0) (hl : h < l) (j : Qb →+* Ql l) :
    Function.Injective (rootsOfUnityReduction₂ h h0 j).toHomUnits := by
  refine (injective_iff_map_eq_one _).2 fun ζ e => ?_
  have e1 : rootsOfUnityReduction₂ h h0 j ζ = 1 := by simpa using congrArg Units.val e
  have hζ : ((ζ : Qbˣ) : Qb) ^ h = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ζ.2]; simp
  have := root_one h0 hl (y := ⟨j ((ζ : Qbˣ) : Qb), root_mem h0 (by rw [← map_pow, hζ, map_one])⟩)
    (Subtype.ext (by simp [hζ, ← map_pow])) e1
  have e2 : j ((ζ : Qbˣ) : Qb) = 1 := congrArg Subtype.val this
  have e3 : ((ζ : Qbˣ) : Qb) = 1 := j.injective (by rw [e2, map_one])
  exact Subtype.ext (Units.ext e3)

theorem lift_root {C : Type*} [CommGroup C] [Finite C] (j : Qb →+* Ql l) (ψ : C →* (kl l)ˣ) (hl : Nat.card C < l) :
    ∃ η : C →* rootsOfUnity (Nat.card C) Qb, ∀ c, ∃ o : Ol l, (o : Ql l) = j ((η c : Qbˣ) : Qb) ∧
      residue (Ol l) o = (ψ c : kl l) := by
  set h := Nat.card C with hh
  have h0 : h ≠ 0 := Nat.card_pos.ne'
  have : NeZero h := ⟨h0⟩
  let g := (rootsOfUnityReduction₂ h h0 j).toHomUnits
  have gi := rootsOfUnityReduction_injective h h0 hl j
  have hg : ∀ ζ, g ζ ∈ rootsOfUnity h (kl l) := fun ζ => by
    rw [mem_rootsOfUnity, ← map_pow, (show ζ ^ h = 1 from Subtype.ext ((mem_rootsOfUnity _ _).1 ζ.2)), map_one]
  let g' : rootsOfUnity h Qb →* rootsOfUnity h (kl l) := g.codRestrict _ hg
  have gi' : Function.Injective g' := fun a b e => gi (congrArg Subtype.val e)
  have c1 : Nat.card (rootsOfUnity h Qb) = h := HasEnoughRootsOfUnity.natCard_rootsOfUnity Qb h
  have c2 : Nat.card (rootsOfUnity h (kl l)) ≤ h := card_rootsOfUnity _ _
  have : Finite (rootsOfUnity h Qb) := Nat.finite_of_card_ne_zero (by rw [c1]; exact h0)
  have gb : Function.Bijective g' := by
    refine (Function.Injective.bijective_of_nat_card_le gi' (by rw [c1]; exact c2))
  let e := MulEquiv.ofBijective g' gb
  let ψ' : C →* rootsOfUnity h (kl l) := ψ.codRestrict _ fun c => by
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  refine ⟨e.symm.toMonoidHom.comp ψ', fun c => ?_⟩
  have hc : g' (e.symm (ψ' c)) = ψ' c := e.apply_symm_apply _
  have hc2 : rootsOfUnityReduction₂ h h0 j (e.symm (ψ' c)) = (ψ c : kl l) := congrArg (fun z : rootsOfUnity h (kl l) => ((z : (kl l)ˣ) : kl l)) hc
  exact ⟨_, rfl, hc2⟩
end ModularityOverCMFields.FiniteOrderCorrection
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ModularityOverCMFields.PadicNormBounds

lemma arch_fin {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] {ι κ : Type*} [Finite ι] [Finite κ]
    (g : ((ι → ℝˣ) × (κ → ℂˣ)) →* Q) (hg : Continuous g) : (Set.range g).Finite := by
  let e : (ι → ℝ) × (κ → ℂ) → (ι → ℝˣ) × (κ → ℂˣ) := fun p =>
    (fun w => Units.mk0 (Real.exp (p.1 w)) (Real.exp_ne_zero _),
      fun w => Units.mk0 (Complex.exp (p.2 w)) (Complex.exp_ne_zero _))
  have c1 : Continuous fun x : ℝ => Units.mk0 (Real.exp x) (Real.exp_ne_zero _) :=
    Units.isEmbedding_val₀.continuous_iff.2 Real.continuous_exp
  have c2 : Continuous fun x : ℂ => Units.mk0 (Complex.exp x) (Complex.exp_ne_zero _) :=
    Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
  have he : Continuous e :=
    Continuous.prodMk (continuous_pi fun w => c1.comp ((continuous_apply w).comp continuous_fst))
      (continuous_pi fun w => c2.comp ((continuous_apply w).comp continuous_snd))
  have hc : ∀ p, g (e p) = 1 := fun p => by
    have h0 : e 0 = 1 := by
      refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_) <;> simp [e]
    have := PreconnectedSpace.constant inferInstance (hg.comp he) (x := p) (y := 0)
    simpa [h0] using this
  let s : (ι → Bool) → Q := fun b => g (fun w => if b w then -1 else 1, 1)
  refine (Set.finite_range s).subset ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  refine ⟨fun w => decide ((x w : ℝ) < 0), ?_⟩
  have key : ((x, y) : (ι → ℝˣ) × (κ → ℂˣ)) = (fun w => if decide ((x w : ℝ) < 0) then -1 else 1, 1) *
      e (fun w => Real.log |(x w : ℝ)|, fun w => Complex.log (y w)) := by
    refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)
    · have hE : Real.exp (Real.log (x w : ℝ)) = |(x w : ℝ)| := Real.exp_log_eq_abs (x w).ne_zero
      by_cases h : (x w : ℝ) < 0
      · simp [e, h, hE, abs_of_neg h]
      · simp [e, h, hE, abs_of_nonneg (not_lt.1 h)]
    · simp [e, Complex.exp_log (y w).ne_zero]
  rw [key, map_mul, hc, mul_one]

theorem cov_idele {k : Type} [Field k] [NumberField k] : ∃ C : Set (WeilDeligneTheory.IdeleGroup₄ k), IsCompact C ∧
    ∀ a, ∃ c ∈ C, ∃ u x, a = c * (WeilDeligneTheory.principalIdele₄ k u * (x, 1)) := by
  obtain ⟨X, hX⟩ := ClassFieldsTheory.B.idele_fin' (E := k)
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have h : IsCompact {c : (FiniteAdeleRing (𝓞 k) k)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (WeilDeligneTheory.A.cpt_int.prod WeilDeligneTheory.A.cpt_int)
  refine ⟨_, (h.prod X.finite_toSet.isCompact).image (f := fun p => ((1, p.1 * p.2) : WeilDeligneTheory.IdeleGroup₄ k)) (by fun_prop),
    fun a => ?_⟩
  obtain ⟨z, hz, u, e⟩ := hX a.2
  refine ⟨_, ⟨(_, z), ⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, rfl⟩, u, (WeilDeligneTheory.principalIdele₄ k u).1⁻¹ * a.1, Prod.ext (by simp) ?_⟩
  · exact ((map_inv (vl v) _).trans (by rw [e v, inv_one])).le
  · change a.2 = _ * z * (FiniteAdeleRing.unitEmbedding (𝓞 k) k u * 1)
    simp [mul_comm, mul_left_comm]

theorem fin_quot {k : Type} [Field k] [NumberField k] (U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k))
    (hU : IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k))) : Finite (WeilDeligneTheory.IdeleGroup₄ k ⧸ (U ⊔ (WeilDeligneTheory.principalIdele₄ k).range)) := by
  obtain ⟨C, c1, c2⟩ := cov_idele (k := k)
  have o : IsOpen ((U ⊔ (WeilDeligneTheory.principalIdele₄ k).range : Subgroup (WeilDeligneTheory.IdeleGroup₄ k)) : Set (WeilDeligneTheory.IdeleGroup₄ k)) :=
    Subgroup.isOpen_mono le_sup_left hU
  have := QuotientGroup.discreteTopology o
  let g := (QuotientGroup.mk' (U ⊔ (WeilDeligneTheory.principalIdele₄ k).range)).comp (MonoidHom.inl
    (({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ))
    (FiniteAdeleRing (𝓞 k) k)ˣ)
  have hg : Continuous g := QuotientGroup.continuous_mk.comp (Continuous.prodMk continuous_id continuous_const)
  have f1 := arch_fin ((g.comp (MonoidHom.id _))) hg
  have f2 := (c1.image (QuotientGroup.continuous_mk (N := U ⊔ (WeilDeligneTheory.principalIdele₄ k).range))).finite_of_discrete
  refine Set.finite_univ_iff.1 ((f2.mul f1).subset fun q _ => ?_)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨c, hc, u, x, rfl⟩ := c2 a
  refine Set.mem_mul.2 ⟨_, ⟨c, hc, rfl⟩, _, ⟨x, rfl⟩, ?_⟩
  change ((c * ((x, 1) : WeilDeligneTheory.IdeleGroup₄ k) : WeilDeligneTheory.IdeleGroup₄ k) : WeilDeligneTheory.IdeleGroup₄ k ⧸ (U ⊔ (WeilDeligneTheory.principalIdele₄ k).range)) = _
  refine QuotientGroup.eq.2 ?_
  have e : (c * ((x, 1) : WeilDeligneTheory.IdeleGroup₄ k))⁻¹ * (c * (WeilDeligneTheory.principalIdele₄ k u * (x, 1))) = WeilDeligneTheory.principalIdele₄ k u :=
    inv_mul_eq_iff_eq_mul.2 (by rw [mul_assoc c ((x, 1) : WeilDeligneTheory.IdeleGroup₄ k), mul_comm ((x, 1) : WeilDeligneTheory.IdeleGroup₄ k)])
  rw [e]
  exact Subgroup.mem_sup_right ⟨u, rfl⟩

lemma norm_eval {l : ℕ} [Fact l.Prime] (w : Ql l) (hw : ‖w‖ ≤ 1) (p : Polynomial ℤ) :
    ‖p.eval₂ (Int.castRingHom (Ql l)) w‖ ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, norm_mul, norm_pow]
    exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (by positivity) (pow_le_one₀ (norm_nonneg _) hw)

lemma dvd_of_norm {l : ℕ} [Fact l.Prime] (n : ℤ) (h : ‖(n : Ql l)‖ < 1) : (l : ℤ) ∣ n := by
  have e : ‖(n : Ql l)‖ = ‖(n : ℚ_[l])‖ := by rw [← PadicAlgCl.norm_extends, map_intCast]
  rw [e] at h
  exact (PadicInt.norm_int_lt_one_iff_dvd n).1 (by rw [PadicInt.norm_def]; simpa using h)

end ModularityOverCMFields.PadicNormBounds
namespace ModularityOverCMFields.M
theorem clFin : ModularityOverCMFields.M.ClFin := fun _ _ U hU => ModularityOverCMFields.PadicNormBounds.fin_quot U hU

theorem eqZeroOfSmallAtInfinitelyManyPrimes_holds : ModularityOverCMFields.M.EqZeroOfSmallAtInfinitelyManyPrimes := by
  intro z h
  by_contra hz
  obtain ⟨p, hp0, hp⟩ : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨q, e, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  have q0 : q.coeff 0 ≠ 0 := fun h0 => hq (by simpa using Polynomial.X_dvd_iff.2 h0)
  have aq : Polynomial.aeval z q = 0 := by
    rw [e, map_mul, map_pow] at hp
    simpa [hz] using hp
  obtain ⟨l, _, j, hb, hl⟩ := h (q.coeff 0).natAbs
  have e1 : q.eval₂ (Int.castRingHom (Ql l)) (j z) = 0 := by
    have := congrArg j aq
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at this
    rwa [Subsingleton.elim (j.comp (algebraMap ℤ Qb)) (Int.castRingHom (Ql l))] at this
  have e2 : ((q.coeff 0 : ℤ) : Ql l) = -((q.divX.eval₂ (Int.castRingHom (Ql l)) (j z)) * j z) := by
    rw [← Polynomial.divX_mul_X_add q] at e1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at e1
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using e1
  have n1 : ‖((q.coeff 0 : ℤ) : Ql l)‖ < 1 := by
    rw [e2, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ModularityOverCMFields.PadicNormBounds.norm_eval _ hl.le _)).trans_lt hl
  have := Int.le_of_dvd (by exact_mod_cast Int.natAbs_pos.2 q0) (Int.dvd_natAbs.2 (ModularityOverCMFields.PadicNormBounds.dvd_of_norm _ n1))
  omega
end ModularityOverCMFields.M
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields
namespace QuadraticInducedRep
variable {l : ℕ} [Fact l.Prime] {F M : Fld} {s g : G}

def quadraticInducedRep₂ {R : Type} [CommRing R] (M : Fld) (s : G) (t : G → Rˣ) : Rep 2 R := fun g =>
  if g ∈ Gal M then dg (t g) (t (s * g * s⁻¹)) else ad (t (g * s⁻¹)) (t (s * g))

theorem quadraticInducedRep₂_hom {R : Type} [CommRing R] {t : G → Rˣ} (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M)
    (ht : IsHom (Gal M) t) : IsHom (Gal F) (quadraticInducedRep₂ M s t) := by
  have hn' : s⁻¹ ∉ Gal M := fun c => hn (by simpa using (Gal M).inv_mem c)
  have hs' := (Gal F).inv_mem hs
  have cj := fun {x} (hx : x ∈ Gal M) => q_conj hQ hs hn hx
  intro g hg h hh
  by_cases a : g ∈ Gal M <;> by_cases b : h ∈ Gal M
  · have ab := (Gal M).mul_mem a b
    simp only [quadraticInducedRep₂, if_pos a, if_pos b, if_pos ab, diag_mul_diag]
    rw [ht g a h b, show s * (g * h) * s⁻¹ = (s * g * s⁻¹) * (s * h * s⁻¹) by group, ht _ (cj a) _ (cj b)]
  · have hs1 := hQ.two _ hh _ hs' b hn'
    have hs2 := hQ.two _ hs _ hh hn b
    have ab : g * h ∉ Gal M := fun c => b (by simpa using (Gal M).mul_mem ((Gal M).inv_mem a) c)
    simp only [quadraticInducedRep₂, if_pos a, if_neg b, if_neg ab, dg_mul_ad_eq_ad]
    rw [show g * h * s⁻¹ = g * (h * s⁻¹) by group, ht g a _ hs1,
      show s * (g * h) = (s * g * s⁻¹) * (s * h) by group, ht _ (cj a) _ hs2]
  · have hs1 := hQ.two _ hg _ hs' a hn'
    have hs2 := hQ.two _ hs _ hg hn a
    have ab : g * h ∉ Gal M := fun c => a (by simpa using (Gal M).mul_mem c ((Gal M).inv_mem b))
    simp only [quadraticInducedRep₂, if_neg a, if_pos b, if_neg ab, antidiag_mul_diag]
    rw [show g * h * s⁻¹ = (g * s⁻¹) * (s * h * s⁻¹) by group, ht _ hs1 _ (cj b),
      show s * (g * h) = (s * g) * h by group, ht _ hs2 h b]
  · have ab := hQ.two _ hg _ hh a b
    have p1 := hQ.two _ hg _ hs' a hn'
    have p2 := hQ.two _ hs _ hg hn a
    have p3 := hQ.two _ hh _ hs' b hn'
    have p4 := hQ.two _ hs _ hh hn b
    simp only [quadraticInducedRep₂, if_neg a, if_neg b, if_pos ab, ad_ad]
    rw [show s * (g * h) * s⁻¹ = (s * g) * (h * s⁻¹) by group, ht _ p2 _ p3,
      show g * h = (g * s⁻¹) * (s * h) by group, ht _ p1 _ p4]

theorem cyclotomicCharacter_one : ez l (1 : G) = 1 := by
  have := padicCyclotomic_map_mul (l := l) 1 1
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem off_key {θ : G → ℤ_[l]ˣ} (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M) (hθ : IsCMTypeCharacter F M θ)
    (hsq : θ (s * s) = -ez l s) (hg : g ∈ Gal F) (a : g ∉ Gal M) : θ (g * s⁻¹) * θ (s * g) = -ez l g := by
  have hn' : s⁻¹ ∉ Gal M := fun c => hn (by simpa using (Gal M).inv_mem c)
  have p := hQ.two _ hg _ ((Gal F).inv_mem hs) a hn'
  have q := hQ.two _ hs _ hg hn a
  have u := hQ.two _ hs _ hs hn hn
  have e := hθ.nrm s hs hn _ p
  have e2 : θ (s * g) = θ (s * (g * s⁻¹) * s⁻¹) * θ (s * s) := by
    rw [← hθ.cz.1 _ (q_conj hQ hs hn p) _ u]
    congr 1
    group
  have e3 : ez l (g * s⁻¹) * ez l s = ez l g := by
    rw [← padicCyclotomic_map_mul]; congr 1; group
  rw [e2, ← mul_assoc, e, hsq, mul_neg, e3]

theorem quadraticInducedRep_det_and_monomial {θ : G → ℤ_[l]ˣ} (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M) (hθ : IsCMTypeCharacter F M θ)
    (hsq : θ (s * s) = -ez l s) : IsOpenKernelHom (Gal F) (quadraticInducedRep₂ M s fun g => um l (θ g)) ∧
      (∀ g ∈ Gal F, (quadraticInducedRep₂ M s (fun g => um l (θ g)) g).val.det = um l (ez l g)) ∧
      Mon F M (fun g => um l (θ g)) (quadraticInducedRep₂ M s fun g => um l (θ g)) := by
  have thom : IsHom (Gal M) fun g => um l (θ g) := fun a ha b hb => by
    beta_reduce; rw [hθ.cz.1 a ha b hb, map_mul]
  refine ⟨⟨quadraticInducedRep₂_hom hQ hs hn thom, ?_⟩, fun g hg => ?_, 1, s, hs, hn, fun g hg => ⟨fun a => ?_, fun a => ?_⟩⟩
  · obtain ⟨N0, f0, h0⟩ := hθ.cz.2 1
    obtain ⟨N1, f1, h1⟩ := conj_fin N0 f0
    haveI := hQ.fd
    refine ⟨M ⊔ N1, inferInstance, fun g hg => ?_⟩
    have a : g ∈ Gal M := gal_anti le_sup_left hg.2
    have b : g ∈ Gal N1 := gal_anti le_sup_right hg.2
    have b' : g ∈ Gal N0 := by simpa using h1 1 g b
    simp only [quadraticInducedRep₂, if_pos a]
    rw [unitsToZMod_eq_one_of_dvd_sub_one (h0 g ⟨a, b'⟩), unitsToZMod_eq_one_of_dvd_sub_one (h0 _ ⟨q_conj hQ hs hn a, h1 s g b⟩)]
    exact Units.ext (by simp [dg, Matrix.one_fin_two])
  · by_cases a : g ∈ Gal M
    · simp only [quadraticInducedRep₂, if_pos a]
      rw [det_diag_units, ← Units.val_mul, ← map_mul, hθ.nrm s hs hn g a]
    · simp only [quadraticInducedRep₂, if_neg a]
      rw [ad_det, ← Units.val_mul, ← map_mul, off_key hQ hs hn hθ hsq hg a]
      simp [um]
  · rw [one_mul, inv_one, mul_one]; simp only [quadraticInducedRep₂, if_pos a]; rfl
  · rw [one_mul, inv_one, mul_one]; simp only [quadraticInducedRep₂, if_neg a]; exact ⟨rfl, rfl⟩

end QuadraticInducedRep
open QuadraticInducedRep
namespace M
theorem twistToPrescribedSplitValues_of_grunwaldWang (hG : GWw) : TwistToPrescribedSplitValues := by
  intro l _ F M ψ S φ α B w hQ hcc hz hl hB hψ hsq hS
  obtain ⟨s, hs, hn⟩ := hQ.ne
  obtain ⟨T, hT⟩ := ex_T (l := l)
  haveI := hQ.fd
  haveI : FiniteDimensional ℚ F :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hQ.le).toLinearMap
      (IntermediateField.inclusion hQ.le).injective
  have hMF := gal_anti hQ.le
  have sameS : ∀ P ∈ S, ∀ Q ∈ S, ∀ g ∈ Gal F, Q = g • P → P = Q ∧ g ∈ Gal M := fun P hP Q hq g hg e => by
    obtain ⟨-, -, h3, -, -, h6⟩ := hS P hP
    have pq := h6 Q hq ⟨g, hg, e⟩
    exact ⟨pq, h3 ⟨MulAction.mem_stabilizer_iff.2 (e.symm.trans pq.symm), hg⟩⟩
  have offS : ∀ P ∈ S, ∀ Q ∈ S, ∀ g ∈ Gal M, s • Q ≠ g • P := fun P hP Q hq g hg e => by
    have e' : Q = (s⁻¹ * g) • P := by rw [mul_smul, ← e, inv_smul_smul]
    have := (sameS P hP Q hq _ ((Gal F).mul_mem ((Gal F).inv_mem hs) (hMF hg)) e').2
    exact hn (by simpa using (Gal M).inv_mem ((Gal M).mul_mem this ((Gal M).inv_mem hg)))
  have hnS : ∀ Q ∈ S, s • Q ∉ S := fun Q hq c => offS _ c Q hq 1 (Gal M).one_mem (by simp)
  let c : Ideal Zb → (ZMod l)ˣ := fun P => if P ∈ S then α P / um l (ψ (φ P)) else 1
  have hc1 : ∀ P ∈ S, c P = α P / um l (ψ (φ P)) := fun P h => if_pos h
  have hc2 : ∀ Q ∈ S, c (s • Q) = 1 := fun Q h => if_neg (hnS Q h)
  have card : Nat.card (ZMod l)ˣ = l - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hl1 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  obtain ⟨χ, hχ, hu, hv⟩ := hG M (ZMod l)ˣ (S ∪ S.image (s • ·)) c B w hQ.fd hcc (by rwa [card]) (by
    intro P hP
    rcases Finset.mem_union.1 hP with a | a
    · obtain ⟨m, o, -, -, q, -⟩ := hS P a
      refine ⟨m, o, ?_, fun P' hP' => ?_⟩
      · rcases q with q | q
        · exact Or.inl (by rwa [hc1 P a])
        · refine Or.inr fun c' => ?_
          rw [card] at c'
          have : (1 : Zb) ∈ P := by
            have e : (1 : Zb) = (l : Zb) - ((l - 1 : ℕ) : Zb) := by
              rw [Nat.cast_sub hl1]; simp
            rw [e]; exact P.sub_mem q c'
          exact m.ne_top ((Ideal.eq_top_iff_one _).2 this)
      · rintro ⟨g, hg, e⟩
        rcases Finset.mem_union.1 hP' with b | b
        · exact (sameS P a P' b g (hMF hg) e).1
        · obtain ⟨Q, hq, rfl⟩ := Finset.mem_image.1 b
          exact absurd e (offS P a Q hq g hg)
    · obtain ⟨Q, hq, rfl⟩ := Finset.mem_image.1 a
      obtain ⟨m, o, -⟩ := hS Q hq
      refine ⟨WeilDeligneTheory.smul_max m s, by rwa [off_smul], Or.inl ⟨1, by rw [hc2 Q hq, one_pow]⟩, fun P' hP' => ?_⟩
      rintro ⟨g, hg, e⟩
      rcases Finset.mem_union.1 hP' with b | b
      · exact absurd (by rw [e, inv_smul_smul]) (offS P' b Q hq g⁻¹ ((Gal M).inv_mem hg))
      · obtain ⟨Q', hq', rfl⟩ := Finset.mem_image.1 b
        have e' : Q' = (s⁻¹ * g * s) • Q := by
          rw [mul_smul, mul_smul, ← e, inv_smul_smul]
        have := (sameS Q hq Q' hq' _ ((Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) (hMF hg)) hs) e').1
        rw [this])
  have hθ := cm_tw T hQ hs hn hl hB hψ hχ hu
  have hsq' : ψ (s * s) * T (tw s χ (s * s)) = -ez l s := by
    rw [tw, show s * (s * s) * s⁻¹ = s * s by group, div_self', map_one, mul_one]
    exact hsq s hs hn
  obtain ⟨i1, i2, i3⟩ := quadraticInducedRep_det_and_monomial hQ hs hn hθ hsq'
  refine ⟨_, _, hθ, fun P hP ho g hg => ?_, fun P hP => ?_, i1, i2, i3⟩
  · beta_reduce; rw [tw_unr hQ hs hn hu hP ho hg, map_one, mul_one]
  · obtain ⟨m, -, h3, h4, -, -⟩ := hS P hP
    haveI := m
    haveI := WeilDeligneTheory.smul_max m s
    have f1 : IsFrob M P (φ P) := frob_up hQ.le h3 h4
    have hl' : loc F (s • P) ≤ Gal M := fun g hg => by
      have a : s⁻¹ * g * s ∈ Gal M := h3 ⟨MulAction.mem_stabilizer_iff.2 (by
        rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 hg.1, inv_smul_smul]),
        (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) hg.2) hs⟩
      simpa [mul_assoc] using q_conj hQ hs hn a
    have f2 : IsFrob M (s • P) (s * φ P * s⁻¹) := frob_up hQ.le hl' (frob_conj hs h4)
    have v1 := hv P (Finset.mem_union_left _ hP) _ f1
    have v2 := hv (s • P) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP)) _ f2
    simp only [map_mul, hT]
    rw [tw, v1, v2, hc1 P hP, hc2 P hP, div_one, mul_div_cancel]
end M
end ModularityOverCMFields
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory EllipticTateModule EllipticTateModule.SahLemmaCyclotomic IsDedekindDomain NumberField Filter Topology WithZero
noncomputable section
namespace ModularityOverCMFields
namespace GrunwaldWangSah
variable {k : Fld} [NumberField k]
lemma sah_lemma_dvd_mul_ord {n w : ℕ} (hn : n ≠ 0) (hk : ∀ z ∈ k, z ^ n = 1 → z ^ w = 1) (v : HeightOneSpectrum (𝓞 k)) (u : kˣ)
    {y : Qb} (hyN : y ∈ k ⊔ AutomorphyLiftingStatement.cyc n) (hy : y ^ n = ((u : k) : Qb)) : (n : ℤ) ∣ w * ord v u := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have y0 : y ≠ 0 := by rintro rfl; simp [hn, eq_comm] at hy
  have fu : ∀ g ∈ Gal k, g y ^ n = y ^ n := fun g hg => by rw [← map_pow, hy, mem_Gal.1 hg _ (u : k).2]
  have h1 : (ζ ^ ord v u) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  rw [← hζ.zpow_eq_one_iff_dvd, mul_comm, zpow_mul, zpow_natCast]
  refine hk _ (mem_of_fixed fun s hs => ?_) h1
  obtain ⟨a, ha⟩ := act_mu hn s
  have hw : s y / y ^ a ∈ k := mem_of_fixed fun t ht => by
    obtain ⟨b, hb⟩ := act_mu hn t
    have e : ((s * t)⁻¹ * (t * s)) y = y := (mem_Gal (k := k ⊔ AutomorphyLiftingStatement.cyc n)).1 (by
      rw [Gal_sup]
      refine ⟨(Gal k).mul_mem (inv_mem (mul_mem hs ht)) (mul_mem ht hs), mem_Gal_cyc.2 fun z hz => (s * t).injective ?_⟩
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha z hz, hb z hz,
        map_pow, map_pow, ha z hz, hb z hz, pow_right_comm]) y hyN
    have e' := congrArg (s * t) e
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at e'
    have e2 := ha (t y / y) (by rw [div_pow, fu t ht, div_self (pow_ne_zero _ y0)])
    have : t y ≠ 0 := by simpa
    have : s y ≠ 0 := by simpa
    rw [map_div₀, div_pow] at e2
    rw [map_div₀, map_pow, e']
    field_simp at e2 ⊢
    linear_combination e2
  let w' : kˣ := Units.mk0 ⟨_, hw⟩ fun e => by simpa [y0] using congrArg Subtype.val e
  have e : w' ^ n * u ^ a = u := Units.ext (Subtype.ext (by
    change (s y / y ^ a) ^ n * ((u : k) : Qb) ^ a = (u : k)
    rw [div_pow, fu s hs, ← hy, pow_right_comm, div_mul_cancel₀ _ (by simp [y0])]))
  have e1 := congrArg (ord v) e
  rw [ord_mul, ord_pow, ord_pow] at e1
  rw [ha _ h1, ← zpow_natCast, ← zpow_mul]
  conv_rhs => rw [← e1, zpow_add₀ (hζ.ne_zero hn), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul, mul_comm]
end GrunwaldWangSah
open GrunwaldWangSah

theorem M.liftingAuxiliaryStatement_holds : M.GWw := by
  have hCh : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  intro k A _ _ _ S c B w hk _ hμ hS
  have := nf k
  have hn : 0 < Nat.card A := Nat.card_pos
  set n := Nat.card A
  have := fd_cyc hn
  have hN : GalOver k (k ⊔ AutomorphyLiftingStatement.cyc n) := ⟨le_sup_left, fun g hg h hh => by
    rw [Gal_sup] at hh ⊢
    refine ⟨(Gal k).mul_mem (mul_mem hg hh.1) (inv_mem hg), mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Gal_cyc.1 hh.2 _ (by rw [← map_pow, hz, map_one]),
      ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl⟩
  have hB : ∀ p ∈ B.filter Nat.Prime ∪ n.primeFactors, p.Prime := fun p hp =>
    (Finset.mem_union.1 hp).elim (fun h => (Finset.mem_filter.1 h).2) Nat.prime_of_mem_primeFactors
  obtain ⟨S', hS'⟩ := exists_places k _ hB
  have hm : ∀ (P : Ideal Zb) [P.IsMaximal], ¬ Off B P → placeUnderMaximalIdeal₃ k P ∈ S' := fun P _ h => by
    simp only [Off, not_forall, not_not] at h
    obtain ⟨p, h1, h2, h3⟩ := h
    exact (hS' _).2 ⟨p, by simp [h1, h2], (nat_mem_under k P p).2 h3⟩
  obtain ⟨U, hU⟩ := vFinite k n hn S'
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hn
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hCh hN.1 _ hB (y u)
  let c' : HeightOneSpectrum (𝓞 k) → A := fun v =>
    if h : ∃ P ∈ S, P.under (𝓞 k) = v.asIdeal then c h.choose else 1
  obtain ⟨ξ, N, h0, h1, h2⟩ := crit S' (U.image fun u => placeUnderMaximalIdeal₃ k (Q u)) (fun v hv hT => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, h⟩ := (hS' _).1 hv
    exact hQB u p hp ((nat_mem_under k _ p).1 h)) c' fun u hu hT => by
      obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
      have hyN : y u₀ ∈ k ⊔ AutomorphyLiftingStatement.cyc n := by
        by_contra hc
        obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
        obtain ⟨z, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
        refine hne (fix_of_loc (r := n) (fun h => ?_) u₀
          (z / CharactersWithLocalConditions.loc _ b) ?_ (hy u₀) hφ.2 hφ.1 fun e he => NumberField.RingOfIntegers.ext ?_)
        · obtain ⟨p, hp, h⟩ := exists_prime_mem hn.ne' h
          exact hQB u₀ p (Finset.mem_union_right _ hp) h
        · rw [div_pow, ← hz, map_mul, map_pow, mul_div_cancel_right]
        · exact mem_Gal_cyc.1 (Gal_anti le_sup_right (hQs u₀ hφ)) _ (congrArg (fun x : Zb => (x : Qb)) he)
      have e1 := mul_mem hyN (hN.1 (b : k).2)
      have e2 : (y u₀ * ((b : k) : Qb)) ^ n = ((u₀ * b ^ n : kˣ) : k) := by rw [mul_pow, hy]; simp
      refine Finset.prod_eq_one fun v _ => ?_
      simp only [c']
      split_ifs with h
      · obtain ⟨hP, -, ⟨d, hd⟩ | hd, -⟩ := hS _ h.choose_spec.1
        · rw [hd, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one]
          exact (Int.natCast_dvd_natCast.2 (orderOf_dvd_natCard d)).trans (sah_lemma_dvd_mul_ord hn.ne' hμ v _ e1 e2)
        · rw [← orderOf_dvd_iff_zpow_eq_one]
          refine (Int.natCast_dvd_natCast.2 (orderOf_dvd_natCard _)).trans ?_
          rw [← show placeUnderMaximalIdeal₃ k h.choose = v from HeightOneSpectrum.ext h.choose_spec.2]
          refine dvd_ord hN (fun g hg => ?_) _ e1 e2
          rw [Gal_sup]
          refine ⟨hg.2, mem_Gal_cyc.2 fun z hz => ?_⟩
          exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ hd
            (z := ⟨z, IsIntegral.of_pow hn (hz ▸ isIntegral_one)⟩) (RingOfIntegers.ext hz) hg.1)
      · simp
  refine ⟨fun g => if h : g ∈ Gal k then ξ ⟨g, h⟩ else 1, ⟨fun a ha b hb => ?_, N, h0, fun g hg => ?_⟩,
    fun P hP hO g hg => ?_, fun P hP φ hφ => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  · exact (dif_pos hg.1).trans (h1 _ hg.2)
  · exact (dif_pos hg.2).trans ((h2 _ (hm P hO)).1 P hP rfl _ hg.1)
  · obtain ⟨hM, hO, -, -⟩ := hS P hP
    have h : ∃ P' ∈ S, P'.under (𝓞 k) = (placeUnderMaximalIdeal₃ k P).asIdeal := ⟨P, hP, rfl⟩
    have := (hS _ h.choose_spec.1).1
    refine (dif_pos hφ.1).trans (((h2 _ (hm P hO)).2 P hM rfl _ hφ).trans ((dif_pos h).trans ?_))
    rw [(hS _ h.choose_spec.1).2.2.2 P hP (trans_primes k _ _ h.choose_spec.2)]
end ModularityOverCMFields
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.NonDihedralAuxiliaryChoice
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.AuxiliaryPrimeChoices
variable {l : ℕ} [Fact l.Prime] {F M : Fld}

theorem c0w (hL1 : T.UnramifiedLocalIsomorphism) (hL2 : T.CharactersAgreeInertiaFrobenius) (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hI : T.AbelianInertiaImages) (l2 : l ≠ 2)
    {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver F W) (q : IsQuadraticExtensionFld F M) {ψ : G → ℤ_[l]ˣ} {B : Finset ℕ} (l₀ w : ℕ) (w0 : w ≠ 0)
    {P : Ideal Zb} {a : ℤ} (hP : P.IsMaximal) (hB : ¬ Off B P) (hl : (l : Zb) ∉ P) (hPM : loc F P ≤ Gal M)
    (g : GoodAt F W P a) (hx : ∃ x : ZMod l, (x ^ w) ^ 2 - a * x ^ w + normOfPlaceUnder F P = 0)
    (hdisc : a ^ 2 ≠ 4 * normOfPlaceUnder F P → (a : ZMod l) ^ 2 ≠ 4 * (normOfPlaceUnder F P : ZMod l))
    (hin : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) (hsq : ∀ g ∈ loc F P, ∃ y, um l (ψ g) = y ^ w) :
    ∃ (φ : G) (α : (ZMod l)ˣ), IsFrob F P φ ∧ (∃ y, α / um l (ψ φ) = y ^ w) ∧
      ∀ θ r, Tw F M ψ B θ r → um l (θ φ) = α → Cl l₀ F W W r P := by
  obtain ⟨φ, hφ⟩ := hI.2.2.1 F P o.fd hP
  have hφl := (hI.2.2.2 F F P φ o.fd o.fd hP hφ).1
  obtain ⟨-, -, -, -, hb⟩ := hX F W o
  obtain ⟨e, ρ, t⟩ := (hb l).1
  obtain ⟨-, -, -, -, uq, -⟩ := frob hX hT hD o t hP g hl hφ
  obtain ⟨x, hx⟩ := hx
  have x0 : x ≠ 0 := fun h => Units.ne_zero (um l (ez l φ)) (by rw [uq]; simpa [h, w0] using hx)
  obtain ⟨y, hy⟩ := hsq φ hφl
  refine ⟨φ, Units.mk0 x x0 ^ w, hφ, ⟨Units.mk0 x x0 / y, ?_⟩, fun θ r t e => ?_⟩
  · rw [hy, div_pow]
  · obtain ⟨c, hψ, hz, -, m⟩ := t
    refine ⟨hP, o, ⟨a, g⟩, Or.inl rfl, l0 hL1 hL2 hX hT hD l2 o q c m hz hP hl hPM hφ hφl g hdisc ?_ ?_⟩
    · intro g hg; rw [hψ P hP hB g ⟨hg.1, hPM (mem_decomposition_of_mem_inertia_inf_gal hg)⟩, hin g hg]
    · rw [e]; simpa using hx

theorem exists_twist_forall_mem (hTh : ModularityOverCMFields.M.TwistToPrescribedSplitValues) {w : ℕ} {ψ : G → ℤ_[l]ˣ} {B : Finset ℕ} {S : Finset (Ideal Zb)}
    {Q : Rep 2 (ZMod l) → Ideal Zb → Prop} (q : IsQuadraticExtensionFld F M) (cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M)
    (rt : ∀ z ∈ M, z ^ (l - 1) = 1 → z ^ w = 1) (sp : SplC l M) (lB : l ∈ B) (c : IsCMTypeCharacter F M ψ)
    (hs : ∀ s ∈ Gal F, s ∉ Gal M → ψ (s * s) = -ez l s)
    (h : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P ∧ loc F P ≤ Gal M ∧ (∀ P' ∈ S, Same F P P' → P = P') ∧
      ∃ (φ : G) (α : (ZMod l)ˣ), IsFrob F P φ ∧ ((∃ y, α / um l (ψ φ) = y ^ w) ∨ (l : Zb) ∈ P) ∧
        ∀ θ r, Tw F M ψ B θ r → um l (θ φ) = α → Q r P) :
    ∃ θ r, Tw F M ψ B θ r ∧ ∀ P ∈ S, Q r P := by
  have h' : ∀ P, ∃ (φ : G) (α : (ZMod l)ˣ), P ∈ S → IsFrob F P φ ∧ ((∃ y, α / um l (ψ φ) = y ^ w) ∨ (l : Zb) ∈ P) ∧
      ∀ θ r, Tw F M ψ B θ r → um l (θ φ) = α → Q r P := fun P => by
    by_cases hP : P ∈ S
    · obtain ⟨φ, α, a⟩ := (h P hP).2.2.2.2; exact ⟨φ, α, fun _ => a⟩
    · exact ⟨1, 1, fun x => absurd x hP⟩
  choose φ α hφ using h'
  obtain ⟨θ, r, a, b, d, e, f, g⟩ := hTh l F M ψ S φ α B w q cx rt sp lB c hs fun P hP =>
    ⟨(h P hP).1, (h P hP).2.1, (h P hP).2.2.1, (hφ P hP).1, (hφ P hP).2.1, (h P hP).2.2.2.1⟩
  exact ⟨θ, r, ⟨a, b, e, f, g⟩, fun P hP => (hφ P hP).2.2 θ r ⟨a, b, e, f, g⟩ (d P hP)⟩

theorem gal_bot (g : G) : g ∈ Gal (⊥ : Fld) := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem conj_mem_gal_of_quadratic {M₀ : Fld} (q : IsQuadraticExtensionFld ⊥ M₀) (s : G) {g : G} (hg : g ∈ Gal M₀) : s * g * s⁻¹ ∈ Gal M₀ := by
  by_cases hs : s ∈ Gal M₀
  · exact mul_mem (mul_mem hs hg) (inv_mem hs)
  · by_contra h
    have h1 : s * g ∉ Gal M₀ := fun x => hs (by simpa using mul_mem x (inv_mem hg))
    have h2 : s⁻¹ ∉ Gal M₀ := fun x => hs (by simpa using inv_mem x)
    exact h (q.two _ (gal_bot _) _ (gal_bot _) h1 h2)

theorem decompositionGroup_smul_le_gal_of_conj_mem {X : Fld} {Q : Ideal Zb} {s : G} (h : Dec Q ≤ Gal X) (nm : ∀ g ∈ Gal X, s * g * s⁻¹ ∈ Gal X) :
    Dec (s • Q) ≤ Gal X := fun x hx => by
  have e : x • s • Q = s • Q := hx
  have m : s⁻¹ * x * s ∈ Dec Q := by
    show (s⁻¹ * x * s) • Q = Q
    rw [mul_smul, mul_smul, e, inv_smul_smul]
  simpa [mul_assoc] using nm _ (h m)

theorem isFrob_smul_conj_of_mem_gal_realSubfield (fd : FiniteDimensional ℚ F) (nm : ∀ s ∈ Gal (kp F), ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F) {s : G}
    (hs : s ∈ Gal (kp F)) {P : Ideal Zb} (hP : P.IsMaximal) {φ : G} (h : IsFrob F P φ) :
    IsFrob F (s • P) (s * φ * s⁻¹) := by
  have t : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s F F := fun g => ⟨nm s hs g, fun h => by simpa [mul_assoc] using nm _ (inv_mem hs) _ h⟩
  haveI := fd
  haveI := hP
  exact t.frob.2 (by simpa [mul_assoc] using h)

theorem pure_of_eq_on_inertia {M₀ : Fld} {ψ θ : G → ℤ_[l]ˣ} (c : IsCMTypeCharacter ⊥ M₀ ψ) (cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M₀) (sM : SplC l M₀)
    (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, θ g = ψ g) : ModularityOverCMFields.M.ConjugationSwapsPlaces θ := by
  intro P s mP lP hc
  have mc := max_smul s mP
  have lc := (nat_smul s l).2 lP
  have nr : ∀ g ∈ Gal M₀, ψ g * ψ (s * g * s⁻¹) = ez l g := c.nrm s (gal_bot s) (cx s hc)
  constructor
  · intro a g hg
    have g' : s⁻¹ * g * s ∈ Ine P := AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 hg
    rw [h _ mc lc g hg]
    have := nr (s⁻¹ * g * s) (sM P mP lP (Ine_le_Dec P g'))
    rw [show s * (s⁻¹ * g * s) * s⁻¹ = g by group, ← h P mP lP _ g', a _ g'] at this
    exact mul_left_cancel (this.trans (mul_one _).symm)
  · intro a g hg
    have g' : s * g * s⁻¹ ∈ Ine (s • P) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hg)
    have := nr g (sM P mP lP (Ine_le_Dec P hg))
    rw [← h _ mc lc _ g', a _ g', mul_one] at this
    rw [h P mP lP g hg, this]

end ModularityOverCMFields.AuxiliaryPrimeChoices
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.NonDihedralAuxiliaryChoice Polynomial
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.AuxiliaryPrimeChoices

theorem two_le {A B : Fld} (h : A ≤ B) (ne : A ≠ B) (fB : FiniteDimensional ℚ B) :
    2 * Module.finrank ℚ A ≤ Module.finrank ℚ B := by
  obtain ⟨k, hk⟩ := IntermediateField.finrank_dvd_of_le_right h
  have p : 0 < Module.finrank ℚ B := Module.finrank_pos
  rcases k with _ | _ | k
  · simp at hk; omega
  · exact absurd (IntermediateField.eq_of_le_of_finrank_eq h (by simpa using hk.symm)) ne
  · rw [hk, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)

theorem fr_adj {δ : Qb} {d : ℕ} (h : δ ^ 2 = -(d : Qb)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {δ}) ≤ 2 := by
  have ii : IsIntegral ℚ δ := Algebra.IsIntegral.isIntegral δ
  rw [IntermediateField.adjoin.finrank ii]
  have hd : minpoly ℚ δ ∣ (X ^ 2 + C (d : ℚ) : ℚ[X]) := minpoly.dvd ℚ δ (by simp [h])
  have n0 : (X ^ 2 + C (d : ℚ) : ℚ[X]) ≠ 0 := (monic_X_pow_add_C _ two_ne_zero).ne_zero
  calc (minpoly ℚ δ).natDegree ≤ (X ^ 2 + C (d : ℚ) : ℚ[X]).natDegree := natDegree_le_of_dvd hd n0
    _ = 2 := natDegree_X_pow_add_C

theorem qm (hR : ModularityOverCMFields.M.FrobeniusRootsAndCMFields) {M₀ : Fld} (h : ImaginaryQuadratic M₀) : IsQuadraticExtensionFld ⊥ M₀ ∧ ∀ c, IsComplexConjugation₄ c → c ∉ Gal M₀ := by
  have a := hR.2.2.2.1 ⊥ M₀ tr_bot h
  have b := hR.2.2.1 _ a.1
  rw [a.2, bot_sup_eq] at b
  exact ⟨b.2.1, fun c hc => (b.2.2.1 c hc).2⟩

structure Fl (K K₀ D E₀ M₀ : Fld) (d r b : ℕ) (δ' : Qb) (B : Finset ℕ) : Prop where
  fK : FiniteDimensional ℚ K₀
  cm : IsCMNumberField₃ K₀
  eK : K₀ = K ⊔ D
  le : E₀ ≤ D
  d7 : d % 8 = 7
  im : ∃ δ : Qb, δ ^ 2 = -(d : Qb) ∧ E₀ = IntermediateField.adjoin ℚ {δ}
  imaginaryQuadratic₂ : ImaginaryQuadratic E₀
  fE : FiniteDimensional ℚ E₀
  s2 : SplC 2 E₀
  s3 : SplC 3 E₀
  spD : ∀ p ∈ B, p.Prime → SplC p D
  real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K₀ ∧ x ^ 2 = m
  deg : 4 ≤ Module.finrank ℚ (kp K₀)
  rb : b < r
  rp : r.Prime
  r3 : 3 < r
  r4 : r % 4 = 3
  rδ : δ' ^ 2 = -(r : Qb)
  eM : M₀ = IntermediateField.adjoin ℚ {δ'}
  spM : ∀ p ∈ B, p.Prime → SplC p M₀
  inM : ∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∉ P → Ine P ≤ Gal M₀
  s : ∃ g ∈ Gal K₀, g ∉ Gal M₀
  fM : FiniteDimensional ℚ M₀

theorem not_sq {d e : ℕ} (dp : d.Prime) (ep : e.Prime) (h : d < e) : ¬ IsSquare (d * e) := by
  rintro ⟨n, hn⟩
  have h1 : d ∣ n := by
    rcases (Nat.Prime.dvd_mul dp).1 (Dvd.intro _ hn : d ∣ n * n) with a | a <;> exact a
  obtain ⟨k, rfl⟩ := h1
  have h2 : e = d * (k * k) := Nat.eq_of_mul_eq_mul_left dp.pos (by rw [hn]; ring)
  have := (Nat.prime_dvd_prime_iff_eq dp ep).1 ⟨k * k, h2⟩
  omega

theorem fields (hS : T.SplitPrimesBoundedPPart) (hR : ModularityOverCMFields.M.FrobeniusRootsAndCMFields) {K : Fld} (cK : IsCMNumberField₃ K) (fK : FiniteDimensional ℚ K) (B : Finset ℕ)
    (b : ℕ) : ∃ (K₀ D E₀ M₀ : Fld) (d r : ℕ) (δ' : Qb), Fl K K₀ D E₀ M₀ d r b δ' B := by
  have key : ∀ (N : Fld) (b : ℕ), FiniteDimensional ℚ N → ∃ (d : ℕ) (δ : Qb) (E : Fld), E = IntermediateField.adjoin ℚ {δ} ∧
      d.Prime ∧ b < d ∧ d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧ (∀ p ∈ insert 2 (insert 3 B), p.Prime → SplC p E) ∧
      (∃ g ∈ Gal N, g ∉ Gal E) ∧ ∀ P : Ideal Zb, P.IsMaximal → (d : Zb) ∉ P → Ine P ≤ Gal E := by
    intro N b fN
    obtain ⟨d, δ, hd, hb, h8, h2, sp, ex, ine⟩ := hS.2 N (insert 2 (insert 3 B)) b (-1) fN
    refine ⟨d, δ, _, rfl, hd, hb, ?_, ?_, sp, ex, ine⟩
    · simp at h8; omega
    · rw [h2]; simp
  have up : ∀ {E : Fld}, (∀ p ∈ insert 2 (insert 3 B), p.Prime → SplC p E) → ∀ p ∈ B, p.Prime → SplC p E :=
    fun h p hp pp => h p (by simp [hp]) pp
  obtain ⟨d, δ, E, eE, dp, -, d7, dδ, spE, ⟨g0, -, n0⟩, -⟩ := key ⊥ 0 inferInstance
  have fE : FiniteDimensional ℚ E := eE ▸ fd_adj δ
  obtain ⟨d₁, δ₁, D₁, eD₁, d1p, d1b, -, dδ₁, sp1, ⟨g1, h1, n1⟩, -⟩ := key E d fE
  have fD₁ : FiniteDimensional ℚ D₁ := eD₁ ▸ fd_adj δ₁
  obtain ⟨d₂, δ₂, D₂, eD₂, d2p, -, -, dδ₂, sp2, ⟨g2, h2, n2⟩, -⟩ := key (E ⊔ D₁) 0 (NonDihedralAuxiliaryChoice.fd_sup fE fD₁)
  have fD₂ : FiniteDimensional ℚ D₂ := eD₂ ▸ fd_adj δ₂
  have imE : ImaginaryQuadratic E := ⟨d, δ, dp.pos, dδ, eE⟩
  have imD₁ : ImaginaryQuadratic D₁ := ⟨d₁, δ₁, d1p.pos, dδ₁, eD₁⟩
  have imD₂ : ImaginaryQuadratic D₂ := ⟨d₂, δ₂, d2p.pos, dδ₂, eD₂⟩
  have cm : IsCMNumberField₃ (K ⊔ (E ⊔ D₁ ⊔ D₂)) := by
    have c1 := ((hR.2.2.1 K cK).2.2.2.2.1 E imE).1
    have c2 := ((hR.2.2.1 _ c1).2.2.2.2.1 D₁ imD₁).1
    have c3 := ((hR.2.2.1 _ c2).2.2.2.2.1 D₂ imD₂).1
    simpa only [sup_assoc] using c3
  have fD : FiniteDimensional ℚ (E ⊔ D₁ ⊔ D₂ : Fld) := NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup fE fD₁) fD₂
  have fK₀ : FiniteDimensional ℚ (K ⊔ (E ⊔ D₁ ⊔ D₂) : Fld) := NonDihedralAuxiliaryChoice.fd_sup fK fD
  have hD8 : 8 ≤ Module.finrank ℚ (E ⊔ D₁ ⊔ D₂ : Fld) := by
    have a1 := two_le (A := ⊥) (B := E) bot_le (fun e => n0 (by rw [← e]; exact Gal_bot g0)) fE
    have a2 := two_le (A := E) (B := E ⊔ D₁) le_sup_left
      (fun e => n1 (Gal_anti (le_sup_right.trans e.ge) h1)) (NonDihedralAuxiliaryChoice.fd_sup fE fD₁)
    have a3 := two_le (A := E ⊔ D₁) (B := E ⊔ D₁ ⊔ D₂) le_sup_left
      (fun e => n2 (Gal_anti (le_sup_right.trans e.ge) h2)) fD
    rw [IntermediateField.finrank_bot] at a1
    omega
  have hED : E ≤ E ⊔ D₁ ⊔ D₂ := le_sup_left.trans le_sup_left
  have hEK : E ≤ K ⊔ (E ⊔ D₁ ⊔ D₂) := hED.trans le_sup_right
  have deg : 4 ≤ Module.finrank ℚ (kp (K ⊔ (E ⊔ D₁ ⊔ D₂))) := by
    have e := ((hR.2.2.1 _ cm).2.2.2.2.1 E imE).2 hEK
    have a := IntermediateField.finrank_sup_le (kp (K ⊔ (E ⊔ D₁ ⊔ D₂))) E
    rw [e] at a
    have a2 : Module.finrank ℚ E ≤ 2 := eE ▸ fr_adj dδ
    have a3 := Nat.mul_le_mul_left (Module.finrank ℚ (kp (K ⊔ (E ⊔ D₁ ⊔ D₂)))) a2
    have a4 := IntermediateField.finrank_le_of_le_right (le_sup_right : E ⊔ D₁ ⊔ D₂ ≤ K ⊔ (E ⊔ D₁ ⊔ D₂))
    omega
  have hδ : δ ∈ K ⊔ (E ⊔ D₁ ⊔ D₂) := hEK (eE ▸ IntermediateField.mem_adjoin_simple_self ℚ δ)
  have hδ₁ : δ₁ ∈ K ⊔ (E ⊔ D₁ ⊔ D₂) :=
    (le_sup_right.trans (le_sup_left.trans le_sup_right) : D₁ ≤ K ⊔ (E ⊔ D₁ ⊔ D₂))
      (eD₁ ▸ IntermediateField.mem_adjoin_simple_self ℚ δ₁)
  obtain ⟨r, δ', M₀, eM, rp, rb, r7, rδ, spM, ⟨g, hg, hgM⟩, inM⟩ := key _ (b + 3) fK₀
  exact ⟨_, _, E, M₀, d, r, δ', fK₀, cm, rfl, hED, d7, ⟨δ, dδ, eE⟩, imE, fE, spE 2 (by simp) Nat.prime_two,
    spE 3 (by simp) Nat.prime_three, fun p hp pp => splitsCompletely_sup (splitsCompletely_sup (up spE p hp pp) (up sp1 p hp pp)) (up sp2 p hp pp),
    ⟨d * d₁, δ * δ₁, not_sq dp d1p d1b, mul_mem hδ hδ₁, by rw [mul_pow, dδ, dδ₁]; push_cast; ring⟩, deg,
    by omega, rp, by omega, by omega, rδ, eM, up spM, inM, ⟨g, hg, hgM⟩, eM ▸ fd_adj δ'⟩

theorem pick (hS : T.SplitPrimesBoundedPPart) (hX : T.TateModuleExistence) {K : Fld} {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver K W) (hb : ModularityOverCMFields.HasUniformlyBigImage K W) (N : Fld)
    (fN : FiniteDimensional ℚ N) (b : ℕ) : ∃ (l : ℕ) (_ : Fact l.Prime), b < l ∧ SplC l N ∧
      ∀ e (ρ : Rep 2 ℤ_[l]), Tate K W e ρ → Full K ρ := by
  obtain ⟨B, h⟩ := hb
  obtain ⟨-, -, -, a, -⟩ := hX K W o
  have f5 : FiniteDimensional ℚ (N ⊔ tf K W 5 : Fld) := NonDihedralAuxiliaryChoice.fd_sup fN (a 5 (by norm_num)).1
  obtain ⟨c, hc⟩ := hS.1 _ B f5
  obtain ⟨b₀, hb₀⟩ := h c
  obtain ⟨l, lp, lb, sl, hl⟩ := hc (b + b₀)
  have il : Fact l.Prime := ⟨lp⟩
  exact ⟨l, il, by omega, splitsCompletely_of_le₂ le_sup_left sl, (hb₀ l (by omega) (splitsCompletely_of_le₂ le_sup_right sl) hl).2⟩

end ModularityOverCMFields.AuxiliaryPrimeChoices
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.NonDihedralAuxiliaryChoice
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.AuxiliaryPrimeChoices

theorem prec (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hL2 : T.CharactersAgreeInertiaFrobenius) {F F₁ E₀ M₀ : Fld} {W A : WeierstrassCurve Qb} {l l' p₀ : ℕ}
    [Fact l.Prime] [Fact l'.Prime] {e} {ρ : Rep 2 ℤ_[l]} {θ : G → ℤ_[l']ˣ} {r : Rep 2 (ZMod l')} {Y : Finset (Ideal Zb)}
    {P₂ : Ideal Zb} {φ₂ : G} (ne : l ≠ l') (oF : IsEllipticCurveOver F W) (tF : Tate F W e ρ) (eL : F ⊔ F₁ = F₁ ⊔ E₀)
    (hkp : kp F ≤ F₁) (hkF : kp F ≤ F) (hEF : E₀ ≤ F) (hF₁ : TR F₁)
    (real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F ∧ x ^ 2 = m) (deg : 4 ≤ Module.finrank ℚ (kp F))
    (im : ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧ E₀ = IntermediateField.adjoin ℚ {δ})
    (six : SplC 2 E₀ ∧ SplC 3 E₀) (imM : ImaginaryQuadratic M₀) (fE : FiniteDimensional ℚ E₀) (q : IsQuadraticExtensionFld F (F ⊔ M₀))
    (c : IsCMTypeCharacter F (F ⊔ M₀) θ) (pu : ModularityOverCMFields.M.ConjugationSwapsPlaces θ) (m : Mon F (F ⊔ M₀) (fun g => um l' (θ g)) r)
    (oA : IsEllipticCurveOver (F₁ ⊔ E₀) A)
    (hY : ∀ P ∈ Y, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F₁ ∧ ∃ a, GoodAt (F₁ ⊔ E₀) A (g • P) a)
    (i1 : TorIso (F₁ ⊔ E₀) (Gal (F₁ ⊔ E₀)) A (md ρ)) (i2 : TorIso (F₁ ⊔ E₀) (Gal (F₁ ⊔ E₀)) A r)
    (gd : ∀ P ∈ Y, P.IsMaximal ∧ ∃ a, GoodAt F W P a)
    (ie : ∀ P ∈ Y, ∀ g ∈ Gal F, Dec (g • P) ≤ Gal E₀)
    (fin : ∃ B : Finset ℕ, ∀ P ∈ Y, ¬ Off B P)
    (cl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q)
    (cl' : ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∈ P → ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q)
    (cl₀ : ∀ P : Ideal Zb, P.IsMaximal → (p₀ : Zb) ∈ P → ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q)
    (cj : ∀ Q ∈ Y, ∀ s ∈ Gal (kp F), ∃ Q' ∈ Y, ∃ g ∈ Gal F, s • Q = g • Q')
    (sF : SplC l F) (sF' : SplC l' F) (sF₀ : SplC p₀ F) (sM' : SplC l' M₀)
    (h₂ : P₂ ∈ Y) (hφ₂ : φ₂ ∈ loc F P₂) (nM : φ₂ ∉ Gal (F ⊔ M₀))
    (full : SplC l (F₁ ⊔ E₀) → Full (F₁ ⊔ E₀) ρ) :
    ∃ ρ' : Rep 2 ℤ_[l'], ModularityOverCMFields.M.Prec F₁ E₀ (F₁ ⊔ E₀ ⊔ M₀) W A ρ ρ' θ {P | ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q} p₀ := by
  have hFL : F ≤ F₁ ⊔ E₀ := le_sup_left.trans eL.le
  have fL : FiniteDimensional ℚ (F₁ ⊔ E₀ : Fld) := NonDihedralAuxiliaryChoice.fd_sup hF₁.1 fE
  have oL := isEllipticCurveOver_of_le oF hFL fL
  obtain ⟨-, -, -, -, hb⟩ := hX _ A oA
  obtain ⟨e', ρ', t'⟩ := (hb l').1
  have gE : ∀ {p : ℕ}, SplC p F → SplC p E₀ := fun h => splitsCompletely_of_le₂ hEF h
  have hφ' : φ₂ ∈ Gal (F₁ ⊔ E₀) := by
    rw [gal_sup]
    exact ⟨(hY P₂ h₂ 1 (one_mem _)).1 (by rw [one_smul]; exact hφ₂), Gal_anti hEF hφ₂.2⟩
  obtain ⟨q', h⟩ := hL2.2.2 l' F (F ⊔ M₀) (F₁ ⊔ E₀) θ q hFL fL ⟨φ₂, hφ', nM⟩
  obtain ⟨c', hm⟩ := h c
  have mon := hm r (md ρ') m (i2 e' ρ' t')
  have eM : F₁ ⊔ E₀ ⊔ (F ⊔ M₀) = F₁ ⊔ E₀ ⊔ M₀ := by rw [← sup_assoc, sup_eq_left.2 hFL]
  rw [eM] at q' c' mon
  have spl : ∀ {p : ℕ}, SplC p F → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q) →
      SplC p F₁ := fun sp h P hP hl => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := h P hP hl
    exact fun x hx => (hY Q hQ g hg).1 ⟨hx, sp _ hP hl hx⟩
  have sL : SplC l (F₁ ⊔ E₀) := splitsCompletely_sup (spl sF cl) (gE sF)
  have sL' : SplC l' (F₁ ⊔ E₀) := splitsCompletely_sup (spl sF' cl') (gE sF')
  refine ⟨ρ', {
    tr := hF₁, real := ?_, deg := ?_, im := im, six := six, ne := ne, ovr := ⟨oL, oA⟩,
    tate := ⟨⟨e, tate_mono tF hFL⟩, ⟨e', t'⟩⟩, iso := i1, qd := q', gal := ⟨M₀, imM, rfl⟩, cm := c', conjugationSwapsPlaces₂ := pu, mon := mon,
    spl := ⟨sL, splitsCompletely_sup sL' sM'⟩, good := ?_, max := ?_, fin := ?_, inv := ?_, out := ?_, full := full sL,
    gen := ⟨splitsCompletely_sup (spl sF₀ cl₀) (gE sF₀), cl₀⟩ }⟩
  · obtain ⟨m, x, a, b, c⟩ := real; exact ⟨m, x, a, hFL b, c⟩
  · have := hF₁.1
    exact deg.trans (IntermediateField.finrank_le_of_le_right hkp)
  · intro P hP h
    have hS : ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q := by
      rcases h with h | h | h
      · exact h
      · exact cl P hP h
      · exact cl' P hP h
    obtain ⟨Q, hQ, g, hg, rfl⟩ := hS
    obtain ⟨a, ga⟩ := (gd Q hQ).2
    obtain ⟨-, hbd⟩ := hB F W oF
    have g2 := (hbd Q a (gd Q hQ).1 ga).2.1 g hg
    exact ⟨((hbd _ a hP g2).2.2.2 _ hFL fL).1, (hY Q hQ g hg).2⟩
  · rintro P ⟨Q, hQ, g, hg, rfl⟩
    exact ⟨max_smul g (gd Q hQ).1, inf_le_left.trans (ie Q hQ g hg)⟩
  · obtain ⟨B, hB'⟩ := fin
    refine ⟨B, ?_⟩
    rintro P ⟨Q, hQ, g, hg, rfl⟩ ho
    exact hB' Q hQ fun p a b c => ho p a b ((nat_smul g p).2 c)
  · rintro P ⟨Q, hQ, h, hh, rfl⟩ g hg
    obtain ⟨Q', hQ', g', hg', e⟩ := cj Q hQ (g * h) (mul_mem (Gal_anti hkp hg) (Gal_anti hkF hh))
    exact ⟨Q', hQ', g', hg', by rw [← e, mul_smul]⟩
  · exact ⟨P₂, ⟨P₂, h₂, 1, one_mem _, (one_smul _ _).symm⟩, φ₂, ⟨hφ₂.1, hφ'⟩,
      fun x => nM (by rw [gal_sup]; exact ⟨hφ₂.2, (gal_sup _ _ ▸ x : _ ∧ _).2⟩)⟩

end ModularityOverCMFields.AuxiliaryPrimeChoices
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.ResidualFullImage
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.ModLCharacterType
variable {l : ℕ} [Fact l.Prime]

theorem exists_forall_of_finite_of_antitone {α : Type} [Finite α] (Q : ℕ → α → Prop) (hm : ∀ a b b', b' ≤ b → Q b a → Q b' a)
    (h : ∀ b, ∃ a, Q b a) : ∃ a, ∀ b, Q b a := by
  by_contra hn
  push_neg at hn
  choose f hf using hn
  have := Fintype.ofFinite α
  obtain ⟨a, ha⟩ := h (Finset.univ.sup f)
  exact hf a (hm a _ _ (Finset.le_sup (f := f) (Finset.mem_univ a)) ha)

theorem exists_hasModLCharacterType_of_triangular {k : Fld} {W : WeierstrassCurve Qb} {B : Finset ℕ} {r : G → GL (Fin 2) (ZMod l)} {M c : ℕ}
    (pk : ResidualRepBasisProperties k W r) (hI : T.AbelianInertiaImages) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k)
    (hgood : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a)
    (hMB : ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (normOfPlaceUnder k P - 1) * p ^ c ∣ M)
    (hc : ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) (st : ∀ g ∈ Gal k, (r g).val 1 0 = 0)
    [Fintype (k →+* Qb)] (j : Qb →+* Ql l) :
    ∃ (Φ : Finset (k →+* Qb)) (χ : G → (ZMod l)ˣ), ModularityOverCMFields.M.HasModLCharacterType k W Φ M l j χ := by
  let χ : G → (ZMod l)ˣ := fun g => if h : (r g).val 0 0 = 0 then 1 else Units.mk0 _ h
  have hχ : ∀ g ∈ Gal k, (χ g : ZMod l) = (r g).val 0 0 := fun g hg => by
    have h0 : (r g).val 0 0 ≠ 0 := fun e => (r g).det_ne_zero (by
      rw [Matrix.det_fin_two, e, st g hg]; simp)
    simp [χ, h0]
  have hh : IsHom (Gal k) χ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hχ _ (mul_mem hx hy), hχ _ hx, hχ _ hy, pk.hom x hx y hy]
    simp [Matrix.mul_apply, Fin.sum_univ_two, st y hy])
  have hF : IsOpenKernelHom (Gal k) χ := by
    obtain ⟨N, a, b⟩ := pk.fz
    exact ⟨hh, N, a, fun g hg => Units.ext (by
      rw [hχ g hg.1, b g hg]; simp)⟩
  let e : G → (ZMod l)ˣ := fun g => um l (ez l g)
  have he : IsHom (Gal k) e := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, ← pk.det _ (mul_mem hx hy), ← pk.det _ hx, ← pk.det _ hy, pk.hom x hx y hy]
    simp [Matrix.det_mul])
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P a b =>
    (Ine_le_Dec P).trans (hsp P a b)
  have key : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, χ g = 1 ∨ χ g = e g := by
    intro P hP hl g hg
    have hk := hIk P hP hl hg
    have t := tri (st g hk)
    rw [pk.tr P hP hl g ⟨hg, hk⟩, pk.det g hk, ← hχ g hk] at t
    have : ((χ g : ZMod l) - 1) * ((χ g : ZMod l) - (e g : ZMod l)) = 0 := by
      show _ * (_ - (um l (ez l g) : ZMod l)) = 0
      linear_combination t
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (Units.ext (sub_eq_zero.1 h))
    · exact .inr (Units.ext (sub_eq_zero.1 h))
  have dich : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      (∀ g ∈ Ine P, χ g = e g) ∨ ∀ g ∈ Ine P, χ g = 1 := by
    intro P hP hl
    by_contra hn
    push_neg at hn
    obtain ⟨⟨g, hg, h1⟩, y, hy, h2⟩ := hn
    have hgk := hIk P hP hl hg
    have hyk := hIk P hP hl hy
    have a1 := (key P hP hl g hg).resolve_right h1
    have a2 := (key P hP hl y hy).resolve_left h2
    rcases key P hP hl _ (mul_mem hg hy) with a3 | a3
    · rw [hh _ hgk _ hyk, a1, one_mul] at a3; exact h2 a3
    · rw [hh _ hgk _ hyk, he _ hgk _ hyk, a1, a2, one_mul] at a3
      exact h1 (a1.trans (mul_eq_right.1 a3.symm).symm)
  let Φ : Finset (k →+* Qb) := Finset.univ.filter fun τ => ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧
    (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖j (τ (x : k))‖ < 1) ∧ ∀ g ∈ Ine P, χ g = e g
  refine ⟨Φ, χ, hh, hF, ?_, ?_, ?_, ?_⟩
  · intro P a hP ha hl g hg
    exact Units.ext (by rw [hχ g hg.2, pk.unr P a hP ha hl g hg]; simp)
  · intro P a φ hP ha hl hφ
    have t := tri (st φ hφ.1)
    obtain ⟨f1, f2⟩ := pk.fr P a φ hP ha hl hφ
    rw [f1, f2, ← hχ φ hφ.1] at t
    simpa using t
  · intro P hP hl g hg
    by_cases ho : Off B P
    · obtain ⟨a, ha⟩ := hgood P hP ho
      have : χ g = 1 := Units.ext (by rw [hχ g hg.2, pk.unr P a hP ha hl g hg]; simp)
      rw [this, one_pow]
    · simp only [Off, not_forall, not_not] at ho
      obtain ⟨p', hB, hp', hm'⟩ := ho
      obtain ⟨b, hb⟩ := hI.1 k _ χ p' P hfd hp' hP hm' ⟨fun x hx y hy => hh x hx.2 y hy.2, by
        obtain ⟨-, N, a, b⟩ := hF
        exact ⟨N, a, fun g hg => b g ⟨hg.1.2, hg.2⟩⟩⟩ g hg
      exact unit_pow _ hp' hb (hc p' hB hp') (hMB p' hB hp' P hP hm')
  · intro τ P hP hl hx g hg
    by_cases hcs : τ ∈ Φ
    · rw [if_pos hcs]
      obtain ⟨Q, hQ, hlQ, hxQ, hall⟩ := (Finset.mem_filter.1 hcs).2
      have := hP.isPrime
      have := hQ.isPrime
      obtain ⟨t, ht, rfl⟩ := trans_primes k Q P (Ideal.ext fun x => by rw [hxQ, hx])
      have hgk := hIk _ hP hl hg.1
      have := hall _ (mem_Ine_smul.1 hg.1)
      rwa [hom_conj hh ht hgk, hom_conj he ht hgk] at this
    · rw [if_neg hcs]
      exact (dich P hP hl).resolve_left (fun h => hcs (Finset.mem_filter.2
        ⟨Finset.mem_univ _, P, hP, hl, hx, h⟩)) g hg.1
end ModularityOverCMFields.ModLCharacterType
end
end
