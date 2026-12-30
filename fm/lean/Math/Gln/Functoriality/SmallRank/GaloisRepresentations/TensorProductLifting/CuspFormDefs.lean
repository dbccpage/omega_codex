import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)

noncomputable section
namespace PolarisedDeformation
def kp (K : Fld) : Fld := K ⊓ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c})
def Fd (K : Fld) : Prop := CM (kp K) K ∧ (∃ E₀, ImaginaryQuadratic E₀ ∧ E₀ ≤ K ∧
    ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ∈ E₀ ∧ δ ^ 2 = -(d : Qb)) ∧
  ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m
def Spl (K : Fld) (P : Ideal Zb) : Prop := loc (kp K) P ≤ Gal K
def Far (P P' : Ideal Zb) : Prop := ∀ p : ℕ, p.Prime → (p : Zb) ∈ P → (p : Zb) ∉ P'

section forms
variable {K : Fld} [NumberField K] {n : ℕ}
abbrev pt (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) : WeilDeligneTheory.Pt :=
  WeilDeligneTheory.ptP K inferInstance P hP
def clP (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) : Cl (pt K P hP) :=
  cl (x := pt K P hP) (π.loc (pt K P hP).v)
def IsUnitaryConjSelfDual (π : Cusp K (Fin n)) : Prop := π.Unitary ∧
  ∃ _ : IsCMField K, π.cj (IsCMField.complexConj K).toRingEquiv = π.dual
def W0 (π : Cusp K (Fin n)) : Prop := IsUnitaryConjSelfDual π ∧ π.Wt 0
def Sph (π : Cusp K (Fin n)) (P : Ideal Zb) : Prop := ∃ hP, (π.loc (pt K P hP).v).Sph
def IsSupercuspidalAt₂ (π : Cusp K (Fin n)) (P : Ideal Zb) : Prop := ∃ hP, Cu (clP π P hP)
def IsUnramifiedTwistAt (π π' : Cusp K (Fin n)) (P : Ideal Zb) : Prop :=
  ∃ hP z, clP π P hP = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) (clP π' P hP)
def HasParahoricFixedVector (π : Cusp K (Fin n)) (P : Ideal Zb) {s : ℕ} (b : Fin s → ℕ) : Prop :=
  ∃ hP β, β.r = s ∧ (∀ j : Fin s, AutomorphicTensorProduct.sz β j = b j) ∧ Fixes (π.loc (pt K P hP).v) (AutomorphicTensorProduct.Par _ β)
def IsUnlinkedPrincipalSeries (π : Cusp K (Fin n)) (P : Ideal Zb) (X : Multiset (G → ℂ)) : Prop :=
  ∃ hP, ∃ Y : Multiset (BaseChangeAndInduction.Chr (pt K P hP)), supp (clP π P hP) = Y.map BaseChangeAndInduction.ch ∧
    (∀ χ ∈ Y, Continuous χ ∧ ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu _ z a : ℂ)‖) ∧
    Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K, WeilDeligneTheory.chQ _ χ g = ξ g) Y X
def hp (π : Cusp K (Fin n)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) : ℂ[X] :=
  ((AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map fun α => X - C ((GaloisComparison.qq K P : ℂ) ^ e * α)).prod
variable {l : ℕ} [Fact l.Prime]
def UnramifiedWithFrobeniusCharpoly (ι : Ql l ≃+* ℂ) (K : Fld) (P : Ideal Zb) (R : Rep n (Ol l)) (H : ℂ[X]) : Prop :=
  Unram K P R ∧ ∀ φ, IsFrob K P φ → (gen R φ⁻¹).val.charpoly.map ι.toRingHom = H
def IsAttachedIntegerExponent (π : Cusp K (Fin n)) (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) : Prop :=
  IsRep (Gal K) R ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P R (hp π e P hP)
end forms

variable {l : ℕ} [Fact l.Prime] {a : ℕ}
abbrev hf (a : ℕ) : ℤ := ((a - 1) / 2 : ℕ)
structure IsSplitPlaceSetAwayFromEll (l : ℕ) (K : Fld) (D : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ D, P.IsMaximal
  spl : ∀ P ∈ D, Spl K P
  ne : ∀ P ∈ D, (l : Zb) ∉ P
  fin : ∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P
  inv : ∀ P ∈ D, ∀ g ∈ Gal (kp K), g • P ∈ D
def Shape (K k' : Fld) (P : Ideal Zb) (ρb : Rep a (kl l)) : Prop := K ≤ k' ∧ FiniteDimensional ℚ k' ∧
  (∀ g ∈ loc K P, ∀ h ∈ loc k' P, g * h * g⁻¹ ∈ loc k' P) ∧ (loc k' P).relIndex (loc K P) = a ∧
  ∃ (X : GL (Fin a) (kl l)) (ψ : Fin a → G → (kl l)ˣ), (∀ g ∈ loc k' P, cj X ρb g = TensorProductLifting.dg ψ g) ∧
    (∀ i j, i ≠ j → ∃ g ∈ Ine P ⊓ Gal k', ψ i g ≠ ψ j g) ∧
    ∀ i j, ∃ g ∈ loc K P, (cj X ρb g).val i j ≠ 0
def DivAt (b : Prop) (K : Fld) (P : Ideal Zb) (R R' : Rep a (Ol l)) : Prop := ∃ k',
  Shape K k' P (red R') ∧ (b → ¬ TameTaylorWilesSystems.residueFieldCard₃ k' P ≡ 1 [MOD l]) ∧
    ∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal k', R g ^ e = 1 ∧ R' g ^ e = 1
def Big (K : Fld) (ρb : Rep a (kl l)) : Prop := Irr (Gal K ⊓ Gal (cyc l)) ρb ∧
  Adequate (ρb '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) ∧ (l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K)
def eta (l : ℕ) [Fact l.Prime] (a : ℕ) : HodgeTateWeightFamily l := fun _ => Finset.univ.val.map fun i : Fin a => (i.val : ℤ)

structure Known (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π' : Cusp K (Fin a)) (R' : Rep a (Ol l))
    (D : Set (Ideal Zb)) : Prop where
  odd : Odd a
  one : 1 < a
  fd : Fd K
  w0 : W0 π'
  att : IsAttachedIntegerExponent π' ι (hf a) R'
  dv : IsSplitPlaceSetAwayFromEll l K D
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P
  sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P
  sc : ∀ P ∈ D, IsSupercuspidalAt₂ π' P
  irr : Irr (Gal K ⊓ Gal (cyc l)) (red R')
  pol : Pol (kp K) K (eps l) (gen R')
  unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P R'
def Two (D X : Set (Ideal Zb)) : Prop := ∃ P ∈ D, ∃ P' ∈ D, Far P P' ∧ P ∉ X ∧ P' ∉ X
def Out {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (π' π : Cusp K (Fin a)) (R : Rep a (Ol l))
    (D U X : Set (Ideal Zb)) : Prop := W0 π ∧ IsAttachedIntegerExponent π ι (hf a) R ∧
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph π P) ∧ ∀ P ∈ D, P ∉ X → IsUnramifiedTwistAt π π' P
def Cov (l : ℕ) (K : Fld) (T : Finset (Ideal Zb)) (D : Set (Ideal Zb)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out (kp K) T P ↔ P ∉ D ∧ (l : Zb) ∉ P)

structure TameTypeData (l : ℕ) [Fact l.Prime] (a : ℕ) where
  T : Finset (Ideal Zb)
  s : Ideal Zb → ℕ
  n : ∀ P, Fin (s P) → ℕ
  τ : Ideal Zb → G
  c : ∀ P, Fin (s P) → Ql l
def TameTypeData.U (Y : TameTypeData l a) (K : Fld) : Set (Ideal Zb) := {P | ¬ GreenbergWilesCohomology.Out (kp K) Y.T P}
structure TameTypeData.Ok (Y : TameTypeData l a) (K : Fld) (D : Set (Ideal Zb)) (ρb : Rep a (kl l)) : Prop where
  reps : GreenbergWilesCohomology.Reps (kp K) Y.T
  dv : IsSplitPlaceSetAwayFromEll l K (Y.U K)
  disj : Disjoint D (Y.U K)
  q : ∀ P ∈ Y.T, loc K P ≤ Gal (cyc l)
  triv : ∀ P ∈ Y.T, ∀ g ∈ loc K P, ρb g = 1
  sum : ∀ P ∈ Y.T, ∑ j, Y.n P j = a
  pos : ∀ P ∈ Y.T, ∀ j, 0 < Y.n P j
  gen : ∀ P ∈ Y.T, TameTaylorWilesSystems.GeneratesProLInertia l K P (Y.τ P)
  inj : ∀ P ∈ Y.T, Function.Injective (Y.c P)
  root : ∀ P ∈ Y.T, ∀ j, Y.c P j ^ TameTaylorWilesSystems.residueFieldCard₃ K P = Y.c P j ∧ ‖Y.c P j - 1‖ < 1
def TameTypeData.S (Y : TameTypeData l a) (K : Fld) (b : Bool) (P : Ideal Zb) (σ : Rep a (Ol l)) : Prop :=
  ((l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) ∧
    (P ∈ Y.T → TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (if b then fun _ => 1 else Y.c P) (gen σ (Y.τ P)).val)
def TameTypeData.Lev (Y : TameTypeData l a) {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (b : Bool) (π : Cusp K (Fin a)) :
    Prop := ∀ P ∈ Y.T, if b then HasParahoricFixedVector π P (Y.n P) else ∃ ξ : Fin (Y.s P) → G → ℂ,
  (∀ j, ξ j (Y.τ P) = ι (Y.c P j) ∧ ∀ g ∈ Ine P ⊓ Gal K, ∃ i : ℕ, ξ j g ^ l ^ i = 1) ∧
    IsUnlinkedPrincipalSeries π P (∑ j, Y.n P j • {ξ j})
def Lrg (C l : ℕ) (K : Fld) : Prop := C < l ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K

def MinimalTaylorWilesSystem : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R' D
  (P₃ : Ideal Zb) (T : Finset (Ideal Zb)), Known K ι π' R' D → P₃ ∈ D → Two D {P | Same (kp K) P₃ P} →
  Cov l K T D → ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → Res (kp K) K T E (red R') →
    ∃ (d : ℕ) (M₀ : Unit → HeckeModule E (Gal K) a (Fin d → OE E)),
      Sys (kp K) K T (red R') (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) M₀ ∧
      (∃ x, Iso (Gal K) (gen R') (gen ((M₀ ()).r x))) ∧
      ∀ x, ∃ π, Out ι π' π ((M₀ ()).r x) D ∅ {P | Same (kp K) P₃ P}
def IharaAvoidanceSystems : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : Cusp K (Fin a)) R' D (Y : TameTypeData l a) (T : Finset (Ideal Zb)), Known K ι π' R' D → Two D ∅ →
  Lrg C l K → Y.Ok K D (red R') → Y.T ⊆ T → Cov l K T (D ∪ Y.U K) →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → Res (kp K) K T E (red R') →
    ∃ (d : ℕ) (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), Sys (kp K) K T (red R') (Y.S K) M₀ ∧
      ∀ b x, ∃ π, Out ι π' π ((M₀ b).r x) D (Y.U K) ∅ ∧ Y.Lev ι b π

structure Tgt (K : Fld) (R R' : Rep a (Ol l)) (D : Set (Ideal Zb)) : Prop where
  rep : IsRep (Gal K) R
  pol : Pol (kp K) K (eps l) (gen R)
  iso : Iso (Gal K) (red R) (red R')
  unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P R
def L1 : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R' D
  (P₃ : Ideal Zb), Known K ι π' R' D → P₃ ∈ D → Two D {P | Same (kp K) P₃ P} → Big K (red R') →
  ((∀ P ∈ D, DivAt False K P R' R') → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)) ∧
  ∀ R, Tgt K R R' D → (∀ P ∈ D, DivAt False K P R R') →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → simB PadicHodge.D a l K P R R') →
    ∃ π, Out ι π' π R D ∅ {P | Same (kp K) P₃ P}
def Lim {E : Cf l} (H : Subgroup G) (ρb : Rep a (kl l)) (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R)
    (S : Rep a (Ol l) → Prop) : Prop :=
  ∃ (B : CompleteNoetherianLocalAlgebra E) (σ : Rep a B.R) (u : B.R →ₐ[OE E] A.R) (γ : GL (Fin a) A.R) (Z : Set (Pt B)),
    IsLift E H ρb (maximalIdeal B.R) σ ∧ One A γ ∧ (∀ g ∈ H, push (u : B.R →+* A.R) σ g = cj γ r g) ∧
    van B Z ≤ RingHom.ker u ∧ ∀ y ∈ Z, ∀ σ', IsPt H σ (y : B.R →+* Ql l) σ' → S σ'
def L2 : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : Cusp K (Fin a)) R' D (Y : TameTypeData l a), Known K ι π' R' D → Two D ∅ → Lrg C l K →
  Y.Ok K D (red R') → Big K (red R') → (∀ P ∈ D, DivAt True K P R' R') →
  (∀ (b : Bool) R, Tgt K R R' (D ∪ Y.U K) →
    (∀ P : Ideal Zb, P.IsMaximal → Y.S K b P R) →
    (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) →
    ∃ π, Out ι π' π R D (Y.U K) ∅ ∧ Y.Lev ι b π) ∧
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), IsLift E (Gal K) (red R') (maximalIdeal A.R) r →
      Pol (kp K) K (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ Y.U K → (l : Zb) ∉ P → Unram K P r) →
      (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ P ∈ Y.T) →
        Lim (loc K P) (red R') A r (Y.S K false P)) →
      ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i)

end PolarisedDeformation
