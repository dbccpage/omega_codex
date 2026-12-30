import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.Statements
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RegularNilpotentJordanForm
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
abbrev rsC (K : Fld) (φ : Qb →+* ℂ) : K →+* ℂ := φ.comp (algebraMap K Qb)
def HasHookParahoricFixedVector {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (P : Ideal Zb) (d : ℕ) : Prop :=
  ∃ hP β, AutomorphicTensorProduct.Hook β d ∧ Fixes (π.loc (pt K P hP).v) (AutomorphicTensorProduct.Par _ β)
namespace K
def At : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (e : ℤ) (R : Rep n (Ol l)),
  0 < n → π.Unitary → IsAttachedIntegerExponent π ι e R →
  (∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), K ≤ K' → (IsWeakBaseChangeOf π π' ↔ IsAttachedIntegerExponent π' ι e R)) ∧
  (∀ (m : ℕ) (π' : Cusp K (Fin m)) e' R' (A : Cusp K (Fin (n * m))), 0 < m → IsAttachedIntegerExponent π' ι e' R' →
    (IsWeakTensorProduct₃ π π' A ↔ IsAttachedIntegerExponent A ι (e + e') (tn R R'))) ∧
  (∀ (c : ℕ) (θ : G → (Ol l)ˣ), (∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) →
    IsAttachedIntegerExponent π ι (e + c) (TensorProductLifting.tw R θ) ∧ IsAttachedIntegerExponent π ι (e - c) (TensorProductLifting.tw R fun g => (θ g)⁻¹)) ∧
  (∀ R', IsAttachedIntegerExponent π ι e R' → (∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly) ∧
    (Irr (Gal K) (gen R) → Iso (Gal K) (gen R) (gen R')) ∧
    (Irr (Gal K) (red R) → ∃ X : GL (Fin n) (Ol l), ∀ g ∈ Gal K, R' g = cj X R g)) ∧
  (∀ R', IsRep (Gal K) R' → (∀ g ∈ Gal K, (gen R g).val.charpoly = (gen R' g).val.charpoly) →
    (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R') → IsAttachedIntegerExponent π ι e R') ∧
  (∀ π' : Cusp K (Fin n), π'.Unitary → IsAttachedIntegerExponent π' ι e R → π' = π) ∧
  (∀ (π' : Cusp K (Fin n)) R', Fd K → e = hf n → IsAttachedIntegerExponent π' ι e R' → HasCongruentHeckePolynomials ι π π' →
    (∀ g ∈ Gal K, (red R g).val.charpoly = (red R' g).val.charpoly) ∧
    (Irr (Gal K) (red R) → Iso (Gal K) (red R) (red R'))) ∧
  ∀ P₁, Rg π → WeightZeroOrSplitOverEll l π → e = hf n → Spl K P₁ → IsSupercuspidalAt₂ π P₁ → (l : Zb) ∉ P₁ → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) →
    Cmp π ι R
def BaseChangeExistsAlongTower : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K'] ι
  (π : Cusp K (Fin n)) (e : ℤ) (R : Rep n (Ol l)), 0 < n → FieldTower₃ K K' → π.Unitary → IsAttachedIntegerExponent π ι e R →
  Irr (Gal K') (gen R) → ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π'
def BaseChangeSupercuspidalSplit : Prop := ∀ (n : ℕ) (K K' : Fld) [NumberField K] [NumberField K'] (π : Cusp K (Fin n))
  (P : Ideal Zb), 0 < n → Fd K → FieldTower₃ K K' → π.Unitary → IsSupercuspidalAt₂ π P → loc K P ≤ Gal K' →
  ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π'
def GaloisCompatibilityAwayFromEll : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n))
  (P₁ : Ideal Zb), Rg π → Spl K P₁ → IsSupercuspidalAt₂ π P₁ → (l : Zb) ∉ P₁ →
  (∀ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → Cmp π ι R) ∧
  ∀ P₂ e ϑ, Far P₁ P₂ → Spl K P₂ → (l : Zb) ∉ P₂ → IsDepthZeroSupercuspidalType π P₂ e ϑ →
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ Irr (loc K P₂) (gen R)
def Up : Prop := ∀ (n : ℕ) (K K' : Fld) [NumberField K] [NumberField K'] (π : Cusp K (Fin n))
  (π' : Cusp K' (Fin n)), Fd K → FieldTower₃ K K' → π.Unitary → π'.Unitary → IsWeakBaseChangeOf π π' →
  Fd K' ∧ (IsUnitaryConjSelfDual π → IsUnitaryConjSelfDual π') ∧ (∀ φ, π'.inf (rsC K' φ) = π.inf (rsC K φ)) ∧ (Gd π → Gd π') ∧
  (Rg π → Rg π') ∧ (∀ u, HasArithmeticProgressionWeights π u ↔ HasArithmeticProgressionWeights π' u) ∧ ∀ P : Ideal Zb, (Spl K P → Spl K' P) ∧
    (Sph π P → Sph π' P) ∧ (HasIwahoriFixedVector π P → HasIwahoriFixedVector π' P) ∧ (∀ X, IsUnlinkedPrincipalSeries π P X → IsUnlinkedPrincipalSeries π' P X) ∧
    (HasIwahoriFixedVector π P → (∀ s (b : Fin s → ℕ), HasParahoricFixedVector π P b ↔ HasParahoricFixedVector π' P b) ∧ ∀ d, HasHookParahoricFixedVector π P d ↔ HasHookParahoricFixedVector π' P d) ∧
    (IsSupercuspidalAt₂ π' P → IsSupercuspidalAt₂ π P) ∧ (∀ X, Ine P ⊓ Gal K ≤ Gal K' → IsPotentiallyPrincipalSeries π' P X → IsPotentiallyPrincipalSeries π P X) ∧
    (∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → (Tm K' P e ϑ → orderOf (GaloisComparison.qq K' P : ZMod e) = n → IsDepthZeroSupercuspidalType π' P e ϑ) ∧
      (GaloisComparison.qq K' P ≡ 1 [MOD e] → (∀ g ∈ Ine P ⊓ Gal K', ϑ g = 1) → IsTemperedSpherical π' P)) ∧
    (loc K P ≤ Gal K' → (Sph π' P → Sph π P) ∧ (IsSupercuspidalAt₂ π P → IsSupercuspidalAt₂ π' P) ∧ (HasIwahoriFixedVector π' P → HasIwahoriFixedVector π P) ∧
      (∀ X, IsPotentiallyPrincipalSeries π P X ↔ IsPotentiallyPrincipalSeries π' P X) ∧ ∀ X, IsUnlinkedPrincipalSeries π' P X → IsUnlinkedPrincipalSeries π P X)
def Lo : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (P : Ideal Zb), 0 < n → Fd K →
  π.Unitary → (W0 π ↔ IsUnitaryConjSelfDual π ∧ HasArithmeticProgressionWeights π 1) ∧ (∀ u, 0 < u → Odd n → HasArithmeticProgressionWeights π u → π.IsRegularAlgebraic) ∧
  (∃ B : Finset ℕ, ∀ P' : Ideal Zb, P'.IsMaximal → Off B P' → Sph π P') ∧
  (Sph π P ↔ IsUnlinkedPrincipalSeries π P (Multiset.replicate n 1)) ∧ (Sph π P → HasIwahoriFixedVector π P) ∧
  (∀ s (b : Fin s → ℕ), HasParahoricFixedVector π P b → HasIwahoriFixedVector π P) ∧ (∀ d, HasHookParahoricFixedVector π P d → HasIwahoriFixedVector π P ∧ ∀ d', 0 < d' → d' ≤ d → HasHookParahoricFixedVector π P d') ∧
  (∀ X, IsUnlinkedPrincipalSeries π P X → IsPotentiallyPrincipalSeries π P X ∧ X.card = n ∧
    (∀ X', Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) X X' → IsUnlinkedPrincipalSeries π P X') ∧
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ ξ ∈ X, ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, ξ g = 1) ∧
  (∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsSupercuspidalAt₂ π P) ∧
  (∀ π' : Cusp K (Fin n), π'.Unitary → IsUnramifiedTwistAt π π' P → IsUnramifiedTwistAt π' π P ∧ (IsSupercuspidalAt₂ π' P → IsSupercuspidalAt₂ π P) ∧
    ∀ e ϑ, IsDepthZeroSupercuspidalType π' P e ϑ → IsDepthZeroSupercuspidalType π P e ϑ) ∧
  ∀ g ∈ Gal (kp K), IsUnitaryConjSelfDual π → (Spl K P → Spl K (g • P)) ∧ (Sph π P → Sph π (g • P)) ∧
    (IsSupercuspidalAt₂ π P → IsSupercuspidalAt₂ π (g • P)) ∧ (HasIwahoriFixedVector π P → HasIwahoriFixedVector π (g • P)) ∧
    (∀ d, HasHookParahoricFixedVector π P d → HasHookParahoricFixedVector π (g • P) d) ∧ (∀ X, IsUnlinkedPrincipalSeries π P X → ∃ X', IsUnlinkedPrincipalSeries π (g • P) X') ∧
    (∀ s (b : Fin s → ℕ), HasParahoricFixedVector π P b → Antitone b → HasParahoricFixedVector π (g • P) b) ∧
    ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π (g • P) e fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ)
def Kill : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (U : Set (Ideal Zb))
  (B : Finset ℕ), Fd K → π.Unitary → (∀ P ∈ U, ¬ Off B P) → ∃ N : Fld, FiniteDimensional ℚ N ∧
    GalOver ⊥ N ∧ ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary →
      IsWeakBaseChangeOf π π' → ∀ P ∈ U, loc K' P ≤ Gal N → ((∃ X, IsUnlinkedPrincipalSeries π P X) → Sph π' P) ∧
        ((∃ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ) → IsTemperedSpherical π' P)
def InertialTypeCompatibility : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n))
  (R : Rep n (Ol l)) (P P' : Ideal Zb), Rg π → IsAttachedIntegerExponent π ι (hf n) R → Spl K P' → IsSupercuspidalAt₂ π P' → (l : Zb) ∉ P' →
  Far P P' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → P.IsMaximal → (l : Zb) ∉ P →
  (∀ X, IsPotentiallyPrincipalSeries π P X → InT ι K P R X ∧ ∀ X', InT ι K P R X' → IsPotentiallyPrincipalSeries π P X') ∧
  ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf π π' → Sph π' P →
    Unram K P R → Sph π P
def TypeIrreducibleModEll : Prop := ∀ (l n e : ℕ) [Fact l.Prime] (K : Fld) ι (R : Rep n (Ol l)) (P : Ideal Zb) ϑ,
  FiniteDimensional ℚ K → P.IsMaximal → IsRep (loc K P) R → Tm K P e ϑ → e.Coprime (GaloisComparison.qq K P) →
  orderOf (GaloisComparison.qq K P : ZMod e) = n → InT ι K P R (charPowerOrbit n (GaloisComparison.qq K P) ϑ) → Irr (loc K P) (gen R) ∧
  (¬ l ∣ e → Irr (loc K P) (red R) ∧ ∃ k', Shape K k' P (red R) ∧ Ine P ⊓ Gal K ≤ Gal k' ∧
    TameTaylorWilesSystems.residueFieldCard₃ k' P = GaloisComparison.qq K P ^ n ∧ ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1)
def WeakTensorLocalConsequences : Prop := ∀ (m n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin m)) (π' : Cusp K (Fin n))
  (A : Cusp K (Fin (m * n))) (P : Ideal Zb), Fd K → π.Unitary → π'.Unitary → A.Unitary → IsWeakTensorProduct₃ π π' A →
  (Sph π P → Sph π' P → (IsTemperedSpherical π P ∨ IsTemperedSpherical π' P) → Sph A P) ∧ (HasIwahoriFixedVector π P → HasIwahoriFixedVector π' P → HasIwahoriFixedVector A P) ∧
  (∀ (K' : Fld) [NumberField K'] (A' : Cusp K' (Fin (m * n))), FieldTower₃ K K' → A'.Unitary → IsWeakBaseChangeOf A A' →
    Sph π P → Sph π' P → Sph A' P → Sph A P) ∧
  ∀ e ϑ e' ϑ', e.Coprime e' → m.Coprime n → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π' P e' ϑ' → IsDepthZeroSupercuspidalType A P (e * e') (ϑ * ϑ')
def DescentAlongOneStep : Prop := ∀ (l n d e : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K'] ι
  (π' : Cusp K' (Fin n)) (R : Rep n (Ol l)) (P₁ : Ideal Zb), Step d K K' → Rg π' →
  (π'.Wt 0 ∨ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P) → IsRep (Gal K) R →
  IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R) → Irr (Gal K') (gen R) → IsAttachedIntegerExponent π' ι e R → Spl K P₁ → IsSupercuspidalAt₂ π' P₁ →
  (l : Zb) ∉ P₁ → (∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Sph π' P) →
  ∃ π : Cusp K (Fin n), Rg π ∧ IsWeakBaseChangeOf π π' ∧ IsAttachedIntegerExponent π ι e R
def Ch : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (e : ℤ)
  (θ : G → (Ol l)ˣ) (w : (Qb →+* Ql l) → ℤ), Fd K → IsRep (Gal K) (c1 θ) →
  (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
    eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.dR 1 l K P (c1 θ) fun j => {w j}) →
  ∃ χ : Cusp K (Fin 1), IsUnitaryConjSelfDual χ ∧ IsAttachedIntegerExponent χ ι e (c1 θ) ∧
    (∀ j : Qb →+* Ql l, χ.inf (rsC K (ι.toRingHom.comp j)) = {((e - w j : ℤ) : ℂ)}) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}) ∧
      ((l : Zb) ∈ P → (∃ X, IsUnlinkedPrincipalSeries χ P X) ∧ (PadicHodge.D.cris 1 l K P (c1 θ) → Sph χ P))) ∧
    ∀ (l' : ℕ) [Fact l'.Prime] (ι' : Ql l' ≃+* ℂ), ∃ θ' : G → (Ol l')ˣ, IsAttachedIntegerExponent χ ι' e (c1 θ')
def Fl : Prop := (∀ (K X : Fld) (S : Finset (Ideal Zb)) (N : Ideal Zb → Fld), Fd K →
  FiniteDimensional ℚ X → GalOver (kp K) X → GreenbergWilesCohomology.Reps (kp K) S →
  (∀ P ∈ S, FiniteDimensional ℚ (N P) ∧ ∀ g ∈ loc (kp K) P, ∀ h ∈ loc K P ⊓ Gal (N P), g * h * g⁻¹ ∈ Gal (N P)) →
  ∃ K', FieldTower₃ K K' ∧ Fd K' ∧ LinearlyDisjointFromGalois (kp K) (kp K') X ∧ LinearlyDisjointFromGalois K K' X ∧ ∀ P ∈ S, ∀ g ∈ Gal (kp K),
    Spl K' (g • P) ∧ ∀ x, g * x * g⁻¹ ∈ loc K' (g • P) ↔ x ∈ loc K P ⊓ Gal (N P)) ∧
  (∀ (K : Fld) (P : Ideal Zb) (f : ℕ), FiniteDimensional ℚ K → P.IsMaximal → 0 < f → ∃ N : Fld,
    FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ Ine P ≤ Gal N ∧ GaloisComparison.qq (K ⊔ N) P = GaloisComparison.qq K P ^ f) ∧
  (∀ (D : Set (Ideal Zb)) (F : Fld) (B : Finset ℕ) (T₀ : Finset (Ideal Zb)), FiniteDimensional ℚ F →
    (∀ P ∈ D, P.IsMaximal ∧ ¬ Off B P) → GreenbergWilesCohomology.Reps F T₀ → (∀ P ∈ T₀, P ∈ D) →
    ∃ T, T₀ ⊆ T ∧ GreenbergWilesCohomology.Reps F T ∧ (∀ P ∈ T, P ∈ D) ∧ ∀ P ∈ D, ¬ GreenbergWilesCohomology.Out F T P) ∧
  (∀ K K' K₁, Fd K → FieldTower₃ K K' → FieldTower₃ K K₁ → FieldTower₃ K₁ (K₁ ⊔ K')) ∧
  (∀ K K' (B : Set (Ideal Zb)), FieldTower₃ K K' → (∀ P ∈ B, Spl K P) → AutomorphicTensorProduct.Tower B K K') ∧
  (∀ K K' (B : Set (Ideal Zb)), Fd K → AutomorphicTensorProduct.Tower B K K' → FieldTower₃ K K') ∧
  (∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → Fd K) ∧
  ∀ (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) hP, Fd K →
    (Spl K P ↔ AutomorphicTensorProduct.Split (k := K) (pt K P hP).v) ∧ ∀ (K' : Fld) [NumberField K'] (h : K ≤ K'),
      (AutomorphicTensorProduct.SplitIn h (pt K P hP).v ↔ ∀ g ∈ Gal K, loc K (g • P) ≤ Gal K') ∧ AutomorphicTensorProduct.und h (pt K' P hP).v = (pt K P hP).v
def Sim : Prop := ∀ (l m n : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l))
  (w : Rep n (Ol l)), LocalLiftingRing.At l k P → IsRep (loc k P) σ → IsRep (loc k P) w →
  (PadicHodge.D.cris m l k P σ → PadicHodge.D.cris n l k P w → PadicHodge.D.cris (m * n) l k P (tn σ w)) ∧
  (∀ h h', PadicHodge.D.dR m l k P σ h → PadicHodge.D.dR n l k P w h' →
    PadicHodge.D.dR (m * n) l k P (tn σ w) fun j => multisetSumset (h j) (h' j)) ∧
  (PadicHodge.D.cris (m * n) l k P (tn σ w) → (0 < n → PadicHodge.D.cris n l k P w → PadicHodge.D.cris m l k P σ) ∧
    (0 < m → PadicHodge.D.cris m l k P σ → PadicHodge.D.cris n l k P w)) ∧
  (∀ σ' w', simB PadicHodge.D m l k P σ σ' → simB PadicHodge.D n l k P w w' →
    simB PadicHodge.D (m * n) l k P (tn σ w) (tn σ' w')) ∧
  (∀ χ : Fin n → G → (Ol l)ˣ, w = TensorProductLifting.dg χ → (PadicHodge.D.cris n l k P w ↔ ∀ i, PadicHodge.D.cris 1 l k P (c1 (χ i))) ∧
    ∀ a : Fin n → (Qb →+* Ql l) → ℤ, (∀ i, PadicHodge.D.dR 1 l k P (c1 (χ i)) fun j => {a i j}) →
      PadicHodge.D.dR n l k P w fun j => Finset.univ.val.map fun i => a i j) ∧
  (∀ (c : ℤ) (θ : G → (Ol l)ˣ), (∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) →
    IsRep (loc k P) (c1 θ) ∧ PadicHodge.D.cris 1 l k P (c1 θ) ∧ PadicHodge.D.dR 1 l k P (c1 θ) fun _ => {c}) ∧
  ∀ h, PadicHodge.D.dR m l k P σ h → ∀ j, Induces j P → (h j).card = m
def Til : Prop := (∀ s s' t : Multiset ℤ, t ≠ 0 → multisetSumset s t = multisetSumset s' t → s = s') ∧
  (∀ s s' t : Multiset ℂ, t ≠ 0 → multisetSumset s t = multisetSumset s' t → s = s') ∧
  (∀ a b u : ℕ, multisetSumset (apM a u) (apM b (u * a)) = apM (a * b) u) ∧
  ∀ r s t : Multiset ℂ, multisetSumset s t = multisetSumset t s ∧ multisetSumset (multisetSumset r s) t = multisetSumset r (multisetSumset s t)
end K
end PolarisedDeformation
