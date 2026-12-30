import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)

noncomputable section
namespace PolarisedDeformation
section gal
variable {m n : ℕ} {A : Type} [CommRing A]
def tn (r : Rep m A) (w : Rep n A) : Rep (m * n) A := fun g =>
  Units.map (Matrix.reindexAlgEquiv A A finProdFinEquiv).toMulEquiv.toMonoidHom
    (Matrix.GeneralLinearGroup.kronecker (r g) (w g))
def IsPolarisedOnTraces₂ (c : ℕ) (F L : Fld) (e : G → A) (r : Rep n A) : Prop :=
  ∀ s ∈ Gal F, s ∉ Gal L → ∀ g ∈ Gal L, e g ^ c * (r (s * g * s⁻¹)).val.trace = (r g⁻¹).val.trace
abbrev c1 (θ : G → Aˣ) : Rep 1 A := TensorProductLifting.dg fun _ => θ
end gal
def Step (d : ℕ) (K K' : Fld) : Prop := Fd K ∧ Fd K' ∧ d.Prime ∧ K ≤ K' ∧
  (∃ ξ : G → Multiplicative (ZMod d), IsHom (Gal K) ξ ∧ (∀ g ∈ Gal K, ξ g = 1 ↔ g ∈ Gal K') ∧
    ∃ s ∈ Gal K, ξ s = Multiplicative.ofAdd 1) ∧
  ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal K ≤ Gal K'
def FieldTower₃ : Fld → Fld → Prop := Relation.ReflTransGen fun K K' => ∃ d, Step d K K'
def Tm (K : Fld) (P : Ideal Zb) (e : ℕ) (ϑ : G → ℂˣ) : Prop := IsHom (Ine P ⊓ Gal K) ϑ ∧
  Sm (Ine P ⊓ Gal K) ϑ ∧ (∀ g ∈ Ine P ⊓ Gal K, ϑ g ^ e = 1) ∧ ∃ g ∈ Ine P ⊓ Gal K, orderOf (ϑ g) = e
def charPowerOrbit (n q : ℕ) (ϑ : G → ℂˣ) : Multiset (G → ℂ) :=
  (Multiset.range n).map fun j g => ((ϑ g ^ q ^ j : ℂˣ) : ℂ)
def apM (n u : ℕ) : Multiset ℂ := (Multiset.range n).map fun i : ℕ => (u : ℂ) * ((i : ℂ) - ((n : ℂ) - 1) / 2)
def multisetSumset {R : Type} [Add R] (s t : Multiset R) : Multiset R := s.bind fun a => t.map (a + ·)

section forms
variable {K K' : Fld} [NumberField K] [NumberField K'] {n m : ℕ}
def IsWeakBaseChangeOf (π : Cusp K (Fin n)) (π' : Cusp K' (Fin n)) : Prop :=
  ∃ (h : K ≤ K') (hn : 0 < n), AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π' hn}
def Gd (π : Cusp K (Fin n)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Sph π P
def HasArithmeticProgressionWeights (π : Cusp K (Fin n)) (u : ℕ) : Prop := ∀ φ, π.inf φ = apM n u
def HasIwahoriFixedVector (π : Cusp K (Fin n)) (P : Ideal Zb) : Prop := ∃ hP, Fixes (π.loc (pt K P hP).v) (AutomorphicRepresentationsGL.Iw _ n)
def IsTemperedSpherical (π : Cusp K (Fin n)) (P : Ideal Zb) : Prop :=
  Sph π P ∧ ∀ hP, ∀ α ∈ AutomorphicTensorProduct.sat (π.loc (pt K P hP).v), ‖α‖ = 1
def IsWeakTensorProduct₃ (π : Cusp K (Fin m)) (π' : Cusp K (Fin n)) (A : Cusp K (Fin (m * n))) : Prop :=
  ∃ h h' h'', AutomorphicTensorProduct.IsWeakTensorProduct₂ {AutomorphicTensorProduct.cf π h} {AutomorphicTensorProduct.cf π' h'} {AutomorphicTensorProduct.cf A h''}
def PTa (π : Cusp K (Fin m)) (π' : Cusp K (Fin n)) (A : Cusp K (Fin (m * n))) : Prop :=
  IsUnitaryConjSelfDual A ∧ IsWeakTensorProduct₃ π π' A ∧ ∀ φ, A.inf φ = multisetSumset (π.inf φ) (π'.inf φ)
def PT (π : Cusp K (Fin m)) (π' : Cusp K (Fin n)) : Prop :=
  ∃ A, PTa π π' A ∧ ∀ P, Sph π P → Sph π' P → Sph A P
def IsUnlinkedPrincipalSeriesIsobaric (A : AutomorphicTensorProduct.Isob K) (P : Ideal Zb) (X : Multiset (G → ℂ)) : Prop :=
  ∃ hP, ∃ Y : Multiset (BaseChangeAndInduction.Chr (pt K P hP)), (A.bind fun π => supp (clP π.f P hP)) = Y.map BaseChangeAndInduction.ch ∧
    (∀ χ ∈ Y, Continuous χ ∧ ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu _ z a : ℂ)‖) ∧
    Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K, WeilDeligneTheory.chQ _ χ g = ξ g) Y X
def IsPotentiallyPrincipalSeries (π : Cusp K (Fin n)) (P : Ideal Zb) (X : Multiset (G → ℂ)) : Prop :=
  ∃ (K' : Fld) (_ : NumberField K') (h : K ≤ K') (hn : 0 < n) (A' : AutomorphicTensorProduct.Isob K'), FieldTower₃ K K' ∧
    Ine P ⊓ Gal K ≤ Gal K' ∧ AutomorphicTensorProduct.Unit A' ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} A' ∧ IsUnlinkedPrincipalSeriesIsobaric A' P X
def IsDepthZeroSupercuspidalType (π : Cusp K (Fin n)) (P : Ideal Zb) (e : ℕ) (ϑ : G → ℂˣ) : Prop :=
  Tm K P e ϑ ∧ e.Coprime (GaloisComparison.qq K P) ∧ orderOf (GaloisComparison.qq K P : ZMod e) = n ∧
    IsPotentiallyPrincipalSeries π P (charPowerOrbit n (GaloisComparison.qq K P) ϑ)
def Act (σ : ℂ ≃+* ℂ) (π π' : Cusp K (Fin n)) : Prop := ∀ P hP, (Sph π P ↔ Sph π' P) ∧
  (Sph π P → hp π' (hf n) P hP = (hp π (hf n) P hP).map σ.toRingHom)
variable {l : ℕ} [Fact l.Prime]
def HasCongruentHeckePolynomials (ι : Ql l ≃+* ℂ) (π π' : Cusp K (Fin n)) : Prop := ∃ B : Finset ℕ, ∀ P hP, Off B P → Spl K P →
  ∀ i, ‖ι.symm ((hp π (hf n) P hP).coeff i) - ι.symm ((hp π' (hf n) P hP).coeff i)‖ < 1
def InT (ι : Ql l ≃+* ℂ) (K : Fld) (P : Ideal Zb) (R : Rep n (Ol l)) (X : Multiset (G → ℂ)) : Prop :=
  ∃ (χ : Fin n → G → ℂ) (Y : GL (Fin n) (Ql l)), Finset.univ.val.map χ = X ∧ ∀ g ∈ Ine P ⊓ Gal K,
    (Y * gen R g * Y⁻¹).val.map ι = Matrix.diagonal fun j => χ j g
def HasOtherSupercuspidalPlace (l : ℕ) (π : Cusp K (Fin n)) (P : Ideal Zb) : Prop :=
  ∃ P', Spl K P' ∧ IsSupercuspidalAt₂ π P' ∧ (l : Zb) ∉ P' ∧ Far P P'
def WeightZeroOrSplitOverEll (l : ℕ) (π : Cusp K (Fin n)) : Prop :=
  π.Wt 0 ∨ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P
def Cmp (π : Cusp K (Fin n)) (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)) : Prop :=
  Pol (kp K) K (eps l) (gen R) ∧ ∀ P hP, HasOtherSupercuspidalPlace l π P →
    ((l : Zb) ∉ P → (Sph π P → UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf n) P hP)) ∧ ∀ X, IsUnlinkedPrincipalSeries π P X → InT ι K P R X) ∧
    ((l : Zb) ∈ P → π.Wt 0 → Sph π P → TameTaylorWilesSystems.Box n (n - 1) K P R)
structure Rg (π : Cusp K (Fin n)) : Prop where
  odd : Odd n
  one : 1 < n
  fd : Fd K
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  ra : π.IsRegularAlgebraic
  gd : Gd π
def IsWeightZeroTypedForm (T : Finset (Ideal Zb)) (t : Ideal Zb → ℕ) (θ : Ideal Zb → G → ℂˣ) (π : Cusp K (Fin n)) : Prop :=
  W0 π ∧ (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → Sph π P) ∧ ∀ P ∈ T, IsDepthZeroSupercuspidalType π P (t P) (θ P)
end forms

def GaloisRepresentationAtSplitPlace : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n))
  (P₁ : Ideal Zb), Rg π → WeightZeroOrSplitOverEll l π → Spl K P₁ → IsSupercuspidalAt₂ π P₁ → (l : Zb) ∉ P₁ →
  ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) ∧ Cmp π ι R
def G4 : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (D : Set (Ideal Zb)) (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ)
  (τ : G), Rg π → π.Wt 0 → IsAttachedIntegerExponent π ι (hf n) R → Lrg C l K → IsSplitPlaceSetAwayFromEll l K D → Two D ∅ →
  (∀ P' ∈ D, IsSupercuspidalAt₂ π P' ∧ DivAt False K P' R R) → (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → Sph π P') →
  P ∉ D → (l : Zb) ∉ P → Spl K P → loc K P ≤ Gal (cyc l) → (∀ g ∈ loc K P, red R g = 1) →
  TameTaylorWilesSystems.GeneratesProLInertia l K P τ → HasParahoricFixedVector π P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val
def IwahoriTamePrincipalCongruence : Prop := ∀ n u : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K]
  (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (D U : Set (Ideal Zb)), Rg π → HasArithmeticProgressionWeights π u → Lrg C l K →
  IsSplitPlaceSetAwayFromEll l K D → IsSplitPlaceSetAwayFromEll l K U → D.Nonempty → Disjoint D U → (∀ P ∈ D, IsSupercuspidalAt₂ π P) →
  (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc l)) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π P) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ HasCongruentHeckePolynomials ι π π₁ ∧ (∀ P ∈ D, IsUnramifiedTwistAt π₁ π P) ∧
    (∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π₁ P X) ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π₁ P
def W2 : Prop := ∀ (l n u u' : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (D : Set (Ideal Zb)), Rg π → HasArithmeticProgressionWeights π u → 0 < u' → IsSplitPlaceSetAwayFromEll l K D → D.Nonempty →
  (∀ P ∈ D, IsSupercuspidalAt₂ π P) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ n ≤ GaloisComparison.qq K P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π P) →
  ∃ π₃ : Cusp K (Fin n), IsUnitaryConjSelfDual π₃ ∧ HasArithmeticProgressionWeights π₃ u' ∧ HasCongruentHeckePolynomials ι π π₃ ∧ (∀ P ∈ D, IsUnramifiedTwistAt π₃ π P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → ((l : Zb) ∉ P → Sph π₃ P) ∧ ((l : Zb) ∈ P → ∃ X, IsUnlinkedPrincipalSeries π₃ P X)
def PrimeRankTameTypeExistence : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K], m.Prime → m ≠ 2 → Fd K → ∃ d : ℕ,
  ∀ (T : Finset (Ideal Zb)) (t : Ideal Zb → ℕ) (θ : Ideal Zb → G → ℂˣ) (M : IntermediateField ℚ ℂ),
    GreenbergWilesCohomology.Reps (kp K) T → T.Nonempty → FiniteDimensional ℚ M →
    (∀ P ∈ T, Spl K P ∧ Dec P ≤ Gal K ∧ (t P).Prime ∧ d < t P ∧ d < GaloisComparison.qq K P) →
    ∀ π π' : Cusp K (Fin m), IsWeightZeroTypedForm T t θ π → IsWeightZeroTypedForm T t θ π' → Relation.ReflTransGen
      (fun x y : Cusp K (Fin m) => IsWeightZeroTypedForm T t θ x ∧ IsWeightZeroTypedForm T t θ y ∧
        ((∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), HasCongruentHeckePolynomials ι x y) ∨
          ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ M, σ z = z) ∧ Act σ x y)) π π'
def ClozelAlgebraicConjugates : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (P₁ : Ideal Zb), Rg π →
  Spl K P₁ → IsSupercuspidalAt₂ π P₁ → (∀ σ : ℂ ≃+* ℂ, ∃ π' : Cusp K (Fin n), IsUnitaryConjSelfDual π' ∧ Act σ π π' ∧
    ∀ φ, π'.inf φ = π.inf (σ.symm.toRingHom.comp φ)) ∧
  ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧
    ∀ P hP, Sph π P → ∀ i, (hp π (hf n) P hP).coeff i ∈ M

end PolarisedDeformation
