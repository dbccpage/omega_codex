import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GroupStatement

namespace PadicSections.G.GeometricGaloisSubgroup

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy HE

def GeometricGaloisSubgroup₅ (L : Type) [Field L] (p : ℕ) : Subgroup (GK L) where
  carrier := {g | ∀ x ∈ kSet (K := L) p, g x = x}
  mul_mem' := by
    intro a b ha hb x hx
    show a (b x) = x
    rw [hb x hx, ha x hx]
  one_mem' := by intro x _; rfl
  inv_mem' := by
    intro a ha x hx
    have h := ha x hx
    show a.symm x = x
    conv_lhs => rw [← h]
    exact a.symm_apply_apply x

end PadicSections.G.GeometricGaloisSubgroup

namespace PadicSections.G

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.GeometricGaloisSubgroup HE

def GaloisMapFunctionFieldRigidity : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L],
    B.IsFunField kb L →
  ∀ j : Cl L → Cl K, ConstIso p j → ∀ c : GK K → GK L,
    (∀ g, ∀ x ∈ kSet (K := L) p, j (c g x) = g (j x)) →
    (∀ (g : GK K) (a : ℕ), IsConjBySubgroup (GeometricGaloisSubgroup₅ L p) (c (g ^ a)) ((c g) ^ a)) →
    (∀ s g : GK K, IsConjBySubgroup (GeometricGaloisSubgroup₅ L p) (c (s * g * s⁻¹)) (c s * c g * (c s)⁻¹)) →
  ∀ F0 : Subgroup (GK L), F0 ≤ GeometricGaloisSubgroup₅ L p → IsOpen ((F0.subgroupOf (GeometricGaloisSubgroup₅ L p) : Subgroup (GeometricGaloisSubgroup₅ L p)) : Set (GeometricGaloisSubgroup₅ L p)) →
    F0.Normal →
    (∀ E' : Subgroup (GK L), IsOpen (E' : Set (GK L)) → GeometricGaloisSubgroup₅ L p ≤ E' →
      ∀ G' : Subgroup (GK K), (G' : Set (GK K)) = {g | c g ∈ E'} → ∀ V : OpenKernelComplexRep E',
        ∃ rh : OpenKernelComplexRep G', (∀ g : G', tr rh.r g = trOn E' V.r (c g)) ∧
          (NoInv V.r {x : E' | (x : GK L) ∈ F0} →
            NoInv rh.r {g : G' | (g : GK K) ∈ GeometricGaloisSubgroup₅ K p})) →
  ∃ (pi : Cl L →+* Cl K) (si : GK K →* GK L), Continuous si ∧ IsOpen (Set.range si) ∧
    (∀ g x, pi (si g x) = g (pi x)) ∧ (∀ g, IsConjBySubgroup (GeometricGaloisSubgroup₅ L p) (c g) (si g)) ∧
    ∀ si' : GK K →* GK L, Continuous si' → (∀ g, IsConjBySubgroup (GeometricGaloisSubgroup₅ L p) (c g) (si' g)) →
      ∃ f ∈ GeometricGaloisSubgroup₅ L p, ∀ g, si' g = f * si g * f⁻¹

end PadicSections.G
