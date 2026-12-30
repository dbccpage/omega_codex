import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.LiftStatement

namespace PadicSections.G.GeometricGaloisSubgroup

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.LocallyConstantClassFunctions HE

def ArtinFamilyHypotheses (p : ℕ) {K L : Type} [Field K] [Field L] (j : Cl L → Cl K) (F0 : Subgroup (GK L))
    (Ph : ∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}), LCs E' →ₐ[ℂ] LCs G') : Prop :=
  (∀ g : GK K, ∃ e : GK L, Lift p j e g) ∧
  (∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}) (V : OpenKernelComplexRep E') (f : LCs E'), (∀ x, (f : LocallyConstant E' ℂ) x = tr V.r x) →
      ∃ rh : OpenKernelComplexRep G', (∀ g, (Ph E' hE hF G' hG f : LocallyConstant G' ℂ) g = tr rh.r g) ∧
        (NoInv V.r {x : E' | (x : GK L) ∈ F0} → NoInv rh.r {g : G' | (g : GK K) ∈ GeometricGaloisSubgroup₅ K p})) ∧
  (∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}) (a : ℕ) (f f' : LCs E'),
      (∀ x, (f' : LocallyConstant E' ℂ) x = (f : LocallyConstant E' ℂ) (x ^ a)) →
      ∀ g, (Ph E' hE hF G' hG f' : LocallyConstant G' ℂ) g = (Ph E' hE hF G' hG f : LocallyConstant G' ℂ) (g ^ a)) ∧
  (∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}) (E'2 : Subgroup (GK L)) (hE2 : IsOpen (E'2 : Set (GK L))) (hF2 : GeometricGaloisSubgroup₅ L p ≤ E'2)
      (G'2 : Subgroup (GK K)) (hG2 : (G'2 : Set (GK K)) = {g | ∃ e ∈ E'2, Lift p j e g}) (hle : E'2 ≤ E') (hleG : G'2 ≤ G') (f : LCs E') (f2 : LCs E'2),
      (∀ x : E'2, (f2 : LocallyConstant E'2 ℂ) x = (f : LocallyConstant E' ℂ) ⟨x, hle x.2⟩) →
      ∀ g : G'2, (Ph E'2 hE2 hF2 G'2 hG2 f2 : LocallyConstant G'2 ℂ) g = (Ph E' hE hF G' hG f : LocallyConstant G' ℂ) ⟨g, hleG g.2⟩) ∧
  (∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}) (e : GK L) (g : GK K), Lift p j e g → ∀ f f' : LCs E',
      (∀ (x : E') (hx : e * (x : GK L) * e⁻¹ ∈ E'),
        (f' : LocallyConstant E' ℂ) x = (f : LocallyConstant E' ℂ) ⟨_, hx⟩) →
      ∀ (h : G') (hh : g * (h : GK K) * g⁻¹ ∈ G'),
        (Ph E' hE hF G' hG f' : LocallyConstant G' ℂ) h = (Ph E' hE hF G' hG f : LocallyConstant G' ℂ) ⟨_, hh⟩) ∧
  (∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}) (f : LCs E'),
      (∀ x φ : E', (φ : GK L) ∈ GeometricGaloisSubgroup₅ L p → (f : LocallyConstant E' ℂ) (x * φ) = (f : LocallyConstant E' ℂ) x) →
      ∀ (g : G') (e : E'), Lift p j e g → (Ph E' hE hF G' hG f : LocallyConstant G' ℂ) g = (f : LocallyConstant E' ℂ) e)

def IsPullbackFamilyAlong (p : ℕ) {K L : Type} [Field K] [Field L] (j : Cl L → Cl K) (Ph : ∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}), LCs E' →ₐ[ℂ] LCs G')
    (si : GK K → GK L) : Prop :=
  ∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}) (f : LCs E') (g : G') (hc : si g ∈ E'),
    (Ph E' hE hF G' hG f : LocallyConstant G' ℂ) g = (f : LocallyConstant E' ℂ) ⟨_, hc⟩

end PadicSections.G.GeometricGaloisSubgroup

namespace PadicSections.G

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.LocallyConstantClassFunctions PadicSections.G.GeometricGaloisSubgroup HE

def ClassFunctionMapIsPullback : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L],
    B.IsFunField kb L →
  ∀ j : Cl L → Cl K, ConstIso p j →
  ∀ F0 : Subgroup (GK L), F0 ≤ GeometricGaloisSubgroup₅ L p →
    IsOpen ((F0.subgroupOf (GeometricGaloisSubgroup₅ L p) : Subgroup (GeometricGaloisSubgroup₅ L p)) : Set (GeometricGaloisSubgroup₅ L p)) → F0.Normal →
  ∀ Ph : ∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}), LCs E' →ₐ[ℂ] LCs G', ArtinFamilyHypotheses p j F0 Ph →
  ∃ (pi : Cl L →+* Cl K) (si : GK K →* GK L), Continuous si ∧ IsOpen (Set.range si) ∧
    (∀ g x, pi (si g x) = g (pi x)) ∧ (∀ g, Lift p j (si g) g) ∧ IsPullbackFamilyAlong p j Ph si ∧
    ∀ si' : GK K →* GK L, Continuous si' → (∀ g, Lift p j (si' g) g) → IsPullbackFamilyAlong p j Ph si' →
      ∃ f ∈ GeometricGaloisSubgroup₅ L p, ∀ g, si' g = f * si g * f⁻¹

def PullbackSatisfiesHypotheses : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L],
    B.IsFunField kb L →
  ∀ j : Cl L → Cl K, ConstIso p j → ∀ si : GK K →* GK L, Continuous si →
    IsOpen (Set.range si) → (∀ g, Lift p j (si g) g) →
    ∃ Ph : ∀ (E' : Subgroup (GK L)) (hE : IsOpen (E' : Set (GK L))) (hF : GeometricGaloisSubgroup₅ L p ≤ E')
      (G' : Subgroup (GK K)) (hG : (G' : Set (GK K)) = {g | ∃ e ∈ E', Lift p j e g}), LCs E' →ₐ[ℂ] LCs G', IsPullbackFamilyAlong p j Ph si ∧ ArtinFamilyHypotheses p j (GeometricGaloisSubgroup₅ L p ⊓ Subgroup.normalCore si.range) Ph

def ClassFunctionMapIsPullbackOfParts : Prop :=
  ClassFunctionAlgebraMapRigidity → GaloisMapFunctionFieldRigidity → GeometricSubgroupProfinite → ConstantQuotientMapContinuousHom → ClassFunctionMapIsPullback

end PadicSections.G
