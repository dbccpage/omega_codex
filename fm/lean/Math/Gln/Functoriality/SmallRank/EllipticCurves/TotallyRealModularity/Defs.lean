import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.Defs
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
noncomputable section
namespace TotallyRealModularity
def GoodM {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (b : ℤ) : Prop := ∃ (V : WeierstrassCurve (v.adicCompletionIntegers F))
  (C : WeierstrassCurve.VariableChange (v.adicCompletion F)), IsUnit V.Δ ∧
  C • W.baseChange (v.adicCompletion F) = V.baseChange (v.adicCompletion F) ∧
  b = q v + 1 - Nat.card (V.map (residue (v.adicCompletionIntegers F))).toAffine.Point
section
variable {K : Fld} [NumberField K] {n l : ℕ} [Fact l.Prime]
def pl (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  (pt K P hP).v
def W2 (π : Cusp K (Fin 2)) : Prop := QuaternionJacquetLanglands.IsWeightTwo π ∧ π.IsCC (Hecke.one K)
def hp2 (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) : ℂ[X] :=
  ((AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map fun α : ℂ => X - C (((√(GaloisComparison.qq K P) : ℝ) : ℂ) * α)).prod
def HeckeCongruentAtSplitPlaces (ι : Ql l ≃+* ℂ) (E₀ : Fld) (π : Cusp K (Fin 2)) (ρb : Rep 2 (kl l)) : Prop := ∃ B : Finset ℕ, ∀ P hP, Off B P →
  Dec P ≤ Gal E₀ → Sph π P ∧ ∀ φ, IsFrob K P φ → ∃ H : (Ol l)[X],
    (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly
def HeckePolynomialOfCurve (W : WeierstrassCurve K) (P : Ideal Zb) (hP : P.IsMaximal) : ℤ[X] :=
  X ^ 2 - C (a W (pl K P hP)) * X + C (GaloisComparison.qq K P : ℤ)
def IsEllipticCurveGaloisRep (W : WeierstrassCurve K) (R : Rep 2 (Ol l)) : Prop := IsRep (Gal K) R ∧ ∀ P hP, (l : Zb) ∉ P →
  Good W (pl K P hP) → Unram K P R ∧ ∀ φ, IsFrob K P φ → (R φ⁻¹).val.charpoly = (HeckePolynomialOfCurve W P hP).map (Int.castRingHom _)
end
def IsAdmissibleBasePair (K E₀ : Fld) : Prop := TR K ∧ (∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧
  E₀ = IntermediateField.adjoin ℚ {δ}) ∧ PolarisedDeformation.Fd (K ⊔ E₀) ∧ PolarisedDeformation.kp (K ⊔ E₀) = K
structure IsAuxiliaryLevelSet (l : ℕ) (K E₀ : Fld) (U : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ U, P.IsMaximal
  ne : ∀ P ∈ U, (l : Zb) ∉ P
  fin : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P
  inv : ∀ P ∈ U, ∀ g ∈ Gal K, g • P ∈ U
  spl : ∀ P ∈ U, loc K P ≤ Gal E₀
  q : ∀ P ∈ U, loc K P ≤ Gal (cyc (l ^ 2))
variable {l : ℕ} [Fact l.Prime]
structure ModularityLiftingTarget (K E₀ : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal K) R
  det : ∀ g ∈ Gal K, eps l g * (gen R g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram K P R
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 K P R
  triv : ∀ P ∈ U, ∀ g ∈ loc K P, red R g = 1
  uni : ∀ P ∈ U, ∀ g ∈ Ine P ⊓ Gal K, ((R g).val - 1) ^ 2 = 0
  big : Big (K ⊔ E₀) (red R)
  cx : ∃ g ∈ Gal (K ⊔ E₀), ‖eps l g + 1‖ < 1 ∧ (red R g).val.trace = 0
def Lev {K : Fld} [NumberField K] (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)) : Prop :=
  W2 π ∧ (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π P) ∧ ∀ P ∈ U, HasIwahoriFixedVector π P
def Lift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
  (π' : Cusp K (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleBasePair K E₀ → Lrg C l (K ⊔ E₀) → IsAuxiliaryLevelSet l K E₀ U → ModularityLiftingTarget K E₀ U R → Lev U π' →
  HeckeCongruentAtSplitPlaces ι E₀ π' (red R) → ∃ π : Cusp K (Fin 2), Lev U π ∧
    ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
structure DihedralInducedData (K M : Fld) (θ : G → (Ol l)ˣ) (σ : Fin 2 → G) (T : Rep 2 (Ol l)) : Prop where
  cm : PolarisedDeformation.CM K M
  rep : IsRep (Gal M) (c1 θ)
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1
  ht : ∃ w : (Qb →+* Ql l) → ℤ, (∀ j, w j = 0 ∨ w j = 1) ∧ (∀ j c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w j + w (j.comp (c : Qb →+* Qb)) = 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l M P (c1 θ) ∧ PadicHodge.D.dR 1 l M P (c1 θ) fun j => {w j}
  cos : (∀ j, σ j ∈ Gal K) ∧ ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M
  ind : TensorProductLifting.IsInd K M σ θ T
  det : ∀ g ∈ Gal K, eps l g * (gen T g).val.det = 1
structure CompatibleSystemChainData {l' : ℕ} [Fact l'.Prime] (C : ℕ) (K E₀ : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')) :
    Prop where
  bs : IsAdmissibleBasePair K E₀
  lrg : Lrg C l (K ⊔ E₀) ∧ Lrg C l' (K ⊔ E₀)
  lv : IsAuxiliaryLevelSet l K E₀ U ∧ IsAuxiliaryLevelSet l' K E₀ U
  tg : ModularityLiftingTarget K E₀ U R ∧ ModularityLiftingTarget K E₀ U S
  cmp : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob K P φ → ∃ H : ℤ[X],
    (S φ⁻¹).val.charpoly = H.map (Int.castRingHom _) ∧ (red R φ⁻¹).val.charpoly = H.map (Int.castRingHom _)
  dih : ∃ M θ σ T, DihedralInducedData K M θ σ T ∧ ∀ g ∈ Gal K, (red T g).val.charpoly = (red S g).val.charpoly
def Setup : Prop := ∀ (C : ℕ) (F : Fld) [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (Z : Finset (Ideal Zb)),
  TR F → (∀ P ∈ Z, ∃ hP, Good W (pl F P hP)) →
  ∃ (l l' : ℕ) (_ : Fact l.Prime) (_ : Fact l'.Prime) (K E₀ : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l))
    (S : Rep 2 (Ol l')), F ≤ K ∧ IsEllipticCurveGaloisRep W R ∧ CompatibleSystemChainData C K E₀ U R S ∧
    ∀ P ∈ Z, (l : Zb) ∉ P ∧ ∀ g ∈ Gal F, Dec (g • P) ≤ Gal E₀ ∧ loc F (g • P) ≤ Gal K ∧ g • P ∉ U
end TotallyRealModularity
