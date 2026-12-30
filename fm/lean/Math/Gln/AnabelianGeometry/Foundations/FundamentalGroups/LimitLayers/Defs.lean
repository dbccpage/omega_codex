import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

abbrev FrattiniLayerField (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
    (S : Set (HPlace K F)) : IntermediateField F (twT K F E l S) :=
  IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)

def layerDegree₂ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
    (S : Set (HPlace K F)) (y : twT K F E l S) : ℕ :=
  letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
  open Classical in if h : y ∈ FrattiniLayerField K F E l j S then functionDegree₂ K (FrattiniLayerField K F E l j S) ⟨y, h⟩ else 0

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def FramedCurveLimitHypotheses : Prop :=
  Std (k := k) (L := L) g ∧ p.Prime ∧ (∀ i, CharP (k i) p) ∧ (∀ i, V.IsAlgebraicOverFiniteField (k i)) ∧ l.Prime ∧
  (∀ i, (l : k i) ≠ 0) ∧ 2 ≤ n ∧ (∀ i, IsAlgClosed (A i) ∧ Algebra.IsAlgebraic (L i) (A i)) ∧
  (∀ i, Function.Injective (fun c => S c i) ∧ twHypS (Set.range fun c => S c i) ∧
    Function.Surjective (nu i) ∧
    (nu i).ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m ∧
    IsPrimitiveRoot (ze i) (l ^ b)) ∧
  Set.range iota = BoundedDegreeClasses (k := k) U ∧
  (∀ P (x : Sf), x ∈ (pl P).1 ↔ iota x ∈ limitPlaceSet (U := U) P) ∧ Function.Surjective pl ∧
  (∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i) ∧ IsAlgClosed As ∧ Algebra.IsAlgebraic Sf As

def IsEmb (J : As →+* UP U A) : Prop :=
  ∀ x : Sf, J (algebraMap Sf As x) = algebraMap (UP U L) (UP U A) (iota x)

abbrev Sst : Set (HPlace (UP U k) Sf) := Set.range fun c => pl (S c)

def IsLimNu (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q) : Prop :=
  IsEmb Sf iota As J ∧ Function.Surjective nuL ∧
  nuL.ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl)) l m ∧
  ∀ (gL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl)) (gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)),
    (∀ᶠ i in (U : Filter ℕ), nu i (gi i) = nuL gL) →
    ∀ (y : twT (UP U k) Sf As l (Sst S Sf pl)) (yi : ∀ i, twT (k i) (L i) (A i) l (Set.range fun c => S c i)),
      y ∈ FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl) →
      (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l m (Set.range fun c => S c i)) →
      J (y : As) = mk U (fun i => (yi i : A i)) →
      J ((gL y : twT (UP U k) Sf As l (Sst S Sf pl)) : As) = mk U (fun i => ((gi i (yi i) : twT (k i) (L i) (A i) l _) : A i))

def LimitEmbeddingExists : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∃ J : As →+* UP U A, IsEmb Sf iota As J

def LEx : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∃ nuL, IsLimNu (m := m) S nu Sf iota pl As J nuL

def LimitUniqueUpToInner : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ (J J' : As →+* UP U A) (nuL nuL' : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q),
      IsLimNu (m := m) S nu Sf iota pl As J nuL → IsLimNu (m := m) S nu Sf iota pl As J' nuL' →
      ∃ q : Q, ∀ x, nuL' x = q * nuL x * q⁻¹

def LimitLayerDataAgree : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q),
      IsLimNu (m := m) S nu Sf iota pl As J nuL →
      ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
        (∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) → ∀ j : ℕ,
        ∀ᶠ i in (U : Filter ℕ),
          Same (FrattiniFrame.dat (k i) (L i) (A i) l m b j (fun c => S c i) (nu i) (ze i) (fun a => P a i))
            (FrattiniFrame.dat (UP U k) Sf As l m b j (fun c => pl (S c)) nuL (mk U ze) (fun a => pl (P a)))

def LimitLayerEqBoundedGerms : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J →
      ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
        (∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) → ∀ j : ℕ,
        (J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
            (⟨y, h⟩ : twT (UP U k) Sf As l _) ∈
              FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))} =
          {x | ∃ yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
            (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
            (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
              layerDegree₂ (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (yi i) ≤ N) ∧
            x = mk U (fun i => (yi i : A i))}) ∧
        ∃ d : ℕ, (∀ᶠ i in (U : Filter ℕ),
            FiniteDimensional (L i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
            Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) = d) ∧
          Module.finrank Sf (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) = d ∧
          ∃ gM : ℤ, (∀ᶠ i in (U : Filter ℕ),
            letI : Algebra (k i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) :=
              ((algebraMap (L i) _).comp (algebraMap (k i) (L i))).toAlgebra
            IsGenus (k i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) gM) ∧
          letI : Algebra (UP U k) (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) :=
            ((algebraMap Sf _).comp (algebraMap (UP U k) Sf)).toAlgebra
          IsGenus (UP U k) (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) gM

def LimitPicardTorsionCount : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ E : IntermediateField Sf As, FiniteDimensional Sf E →
      (E : Set As) ⊆ (twT (UP U k) Sf As l Set.univ : Set As) →
      letI : Algebra (UP U k) E := ((algebraMap Sf E).comp (algebraMap (UP U k) Sf)).toAlgebra
      PicHyp (UP U k) E ∧ ∀ gE : ℤ, IsGenus (UP U k) E gE →
        Nat.card (Pic0Tors (UP U k) E l) = l ^ (2 * gE.toNat)

end UltralimitFunctionField
end G
end PadicSections
