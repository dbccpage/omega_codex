import Gln.ForMathlib.NumberTheory.SplitGroups.Defs

open MulAction MonoidAlgebra

noncomputable section

namespace Science.SphericalFunctions

variable (C : Type*) [Field C] {G : Type*} [Group G]

abbrev cosetRep (H : Subgroup G) : Representation C G (MonoidAlgebra C (G ⧸ H)) :=
  Representation.ofMulAction C G (G ⧸ H)

def pair (H : Subgroup G) {A : Type*} [CommRing A] [Algebra C A] (φ : G → A) :
    MonoidAlgebra C (G ⧸ H) →ₗ[C] A :=
  Finsupp.linearCombination C (fun y : G ⧸ H => φ y.out) ∘ₗ (coeffLinearEquiv C).toLinearMap

def orbitSum {H : Subgroup G} (hfin : ∀ g : G, (orbit H (g : G ⧸ H)).Finite) (a : G) :
    MonoidAlgebra C (G ⧸ H) := ∑ y ∈ (hfin a).toFinset, single y 1

variable (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K] [IsLocalRing R] {n : ℕ}

def satakeTransform (ϖ : Kˣ) (T : SplitGroups.HeckeAlgebra ℂ (maximalCompact R K n)) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  T.coeff.sum fun y c => AddMonoidAlgebra.single (iwasawaExponent R ϖ y.out)
    (c * sqrtCard R ^ (-twoRho (iwasawaExponent R ϖ y.out)))

end Science.SphericalFunctions
