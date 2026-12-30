import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.ResidueAssembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.TraceMomentSum

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def omitVarAdjoinField (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra k Ω] (a : Fin (d + 1)) : IntermediateField k Ω :=
  IntermediateField.adjoin k
    (Set.range fun l : {l : Fin (d + 1) // l ≠ a} => algebraMap HH Ω (extensionVar K d HH l.1))

def omitVarAlgClosure (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra k Ω] (a : Fin (d + 1)) : IntermediateField k Ω :=
  (algebraicClosure (omitVarAdjoinField K d HH Ω k a) Ω).restrictScalars k

instance instCharZeroLocalResidueBaseField (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra K k] [Algebra k Ω] (a : Fin (d + 1)) :
    CharZero (omitVarAlgClosure K d HH Ω k a) :=
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  charZero_of_injective_algebraMap (algebraMap k (omitVarAlgClosure K d HH Ω k a)).injective

def varInOmitVarAlgClosure (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra k Ω] (a l : Fin (d + 1)) : omitVarAlgClosure K d HH Ω k a :=
  open scoped Classical in
  if hl : algebraMap HH Ω (extensionVar K d HH l) ∈ omitVarAlgClosure K d HH Ω k a then ⟨_, hl⟩ else 0

def incidenceParameter (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra k Ω] (a : Fin (d + 1)) (q : Fin (d + 1) → k) :
    omitVarAlgClosure K d HH Ω k a :=
  -(∑ l ∈ Finset.univ.erase a, varInOmitVarAlgClosure K d HH Ω k a l * algebraMap k (omitVarAlgClosure K d HH Ω k a) (q l)) /
    algebraMap k (omitVarAlgClosure K d HH Ω k a) (q a)

def formCoeffInComponentField (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] {Y : Type} (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Ω : Type) [Field Ω] [Algebra HH Ω] (k : Type) [Field k] [Algebra k Ω] (a : Fin (d + 1))
    (w : Fin (d + 1) → K) (y : Y) :
    IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j)) :=
  Classical.epsilon fun g => ∀ (y' : Y)
    (σ : IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j))
      →ₐ[omitVarAlgClosure K d HH Ω k a] Ω),
    (∀ j, σ ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ =
      algebraMap HH Ω (u y' j)) →
    σ g = algebraMap HH Ω (M y' * (∑ j, extensionConstHom K d HH (w j) * u y' j) * u y' a)

def scaledFormCoeffInComponentField (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] {Y : Type} (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Ω : Type) [Field Ω] [Algebra HH Ω] (k : Type) [Field k] [Algebra k Ω] (a : Fin (d + 1))
    (w : Fin (d + 1) → K) (y : Y) (A B : MvPolynomial (Fin (d + 1)) k) :
    IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j)) :=
  rationalFunctionAtGenerators (omitVarAlgClosure K d HH Ω k a) (fun j => algebraMap HH Ω (u y j))
      (A.map (algebraMap k (omitVarAlgClosure K d HH Ω k a))) (B.map (algebraMap k (omitVarAlgClosure K d HH Ω k a))) *
    formCoeffInComponentField K d HH u M Ω k a w y

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
