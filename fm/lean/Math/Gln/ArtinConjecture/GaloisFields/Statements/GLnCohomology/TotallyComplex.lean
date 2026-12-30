import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter ArtinSoluble ArtinSoluble.Z Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.GLnCohomologyOccurrence
open ArtinGalois.ZCoh
def kn (π : Form) : NumberFieldOddRank := ⟨π.K, π.f.n, π.odd⟩
def SameRep (π : Form) (g : RamanujanSelberg.Form π.K) : Prop :=
  ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w π.f.φ a → RamanujanSelberg.Sat w g.φ a
def FormVec : Prop := ∀ π : Form, ArtinGalois.ZZ.IsOverTotallyComplexField π → ∃ g : RamanujanSelberg.Form π.K, g.n = π.f.n ∧ SameRep π g ∧
  ArtinGalois.Aut.Sph g.φ ∧ RegAlgX (kn π) g π.x ∧
  (∀ s : π.K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter s g.φ ((π.weights s).val.map fun k : ℤ => (k : ℂ) - π.x)) ∧
  ∀ v : QPlace, π.Unr v → ∃ a, RamanujanSelberg.Sat (π.pl v) g.φ a
def UnrSat : Prop := ∀ (π : Form) (g : RamanujanSelberg.Form π.K) (v : QPlace) (a : Multiset ℂ), ArtinGalois.ZZ.IsOverTotallyComplexField π → g.n = π.f.n →
  SameRep π g → RamanujanSelberg.Sat (π.pl v) g.φ a →
  π.Unr v ∧ π.euler (π.pl v) = ofRoots (a.map (· * ((RamanujanSelberg.q (π.pl v) ^ (-π.x) : ℝ) : ℂ)))
def MkForm : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (g : RamanujanSelberg.Form K) (x : ℝ)
  (wts : (K →+* ℂ) → Finset ℤ), Odd g.n → ArtinGalois.Aut.Sph g.φ →
  (∀ s, RamanujanSelberg.HasInfinitesimalCharacter s g.φ ((wts s).val.map fun k : ℤ => (k : ℂ) - x)) →
  ∃ π : Form, π.K = K ∧ HEq π.f g ∧ π.x = x ∧ HEq π.weights wts
def TotallyComplexOfForm : Prop := ∀ π : Form, ArtinGalois.ZZ.IsOverTotallyComplexField π → IsTotallyComplex π.K
def ClozelJ : Prop := FormVec → UnrSat → MkForm → TotallyComplexOfForm → (∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], TwistedRegAlgConjugateExists L) → ArtinGalois.ZZ.Clozel
def TrivialCharacterFormExists : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K], ∃ π : Form, π.K = K ∧ π.f.n = 1 ∧ π.x = 0
def HalfIntegralFormExists : Prop := ∃ π : Form, Module.finrank ℚ π.K = 2 ∧ π.f.n = 1 ∧ ∃ m : ℤ, π.x = m + 1 / 2
section CohomologyClassExistence
open ArtinGalois.Z
def asc (π : Form) (s : π.K →+* ℂ) (j : Fin π.f.n) : ℤ := ((π.weights s).sort (· ≤ ·)).getD j 0
def wtOf (π : Form) (s : π.K →+* ℂ) (j : Fin π.f.n) : ℤ := -asc π s j + j.val - ((π.f.n : ℤ) - 1) / 2
def WtIs (L : NumberFieldOddRank) (f : RamanujanSelberg.Form L.K) (x : ℝ) (wt : (L.K →+* ℂ) → Fin L.N → ℤ) : Prop :=
  ∀ s, RamanujanSelberg.HasInfinitesimalCharacter s f.φ ((Finset.univ : Finset (Fin L.N)).val.map fun j => ((-wt s j + j.val - ((L.N : ℤ) - 1) / 2 : ℤ) : ℂ) - x)
def fin (K : Type) [Field K] [NumberField K] (n : ℕ) : RamanujanSelberg.G K n →* GL (Fin n) (FiniteAdeleRing (𝓞 K) K) :=
  Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
def OccurrenceSomeDegree (L : NumberFieldOddRank) : Prop := ∀ (wt : (L.K →+* ℂ) → Fin L.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin L.N) L.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form L.K) (x : ℝ) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (hn : f.n = L.N), Lev L U Uw S → ArtinGalois.Aut.Sph f.φ →
  WtIs L f x wt → (∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w f.φ a ∧ A w = shift L w x a) →
  (∀ (h g : RamanujanSelberg.G L.K L.N), fin L.K L.N h ∈ U → Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing L.K)
    (FiniteAdeleRing (𝓞 L.K) L.K)) h = 1 → (hn ▸ f.φ) (g * h) = (hn ▸ f.φ) g) → ∃ i, GeneralisedEigenspace L U σ S A i ≠ ⊥
def OccurrenceSomeDegreeTotallyComplex : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], ArtinGalois.RCt.A2i → ArtinGalois.RCt.ParDAll → OccurrenceSomeDegree L
def OccurrenceInDegreeQ : Prop := ∀ π : Form, ArtinGalois.ZZ.IsOverTotallyComplexField π → ∀ (S : Set (RamanujanSelberg.Pl π.K)) (w₀ : RamanujanSelberg.Pl π.K) (A : RamanujanSelberg.Pl π.K → Multiset ℂ),
  S.Finite → w₀ ∈ S → (∀ w ∉ S, (A w).card = π.f.n ∧ π.euler w = ofRoots (A w) ∧ ∃ v, π.pl v = w ∧ π.Unr v) →
  ∃ (U : Subgroup (FiniteAdelicGL₁₂ (kn π))) (Uw : ∀ w : RamanujanSelberg.Pl π.K, Subgroup (GL (Fin π.f.n) (w.adicCompletion π.K))),
    Lev (kn π) U Uw S ∧ (∀ k ∈ Uw w₀, IsOfFinOrder k → k = 1) ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (σ : Representation ℂ (GL (Fin π.f.n) π.K) V),
      ArtinGalois.RCt.IsWt (wtOf π) σ ∧ GeneralisedEigenspace (kn π) U σ S A (β (kn π)) ≠ ⊥
def OccurrenceInDegreeQOfSomeDegree : Prop := (∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], OccurrenceSomeDegree L) → (∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], TwistedCohomologyAllShifts L) →
  FormVec → UnrSat → TotallyComplexOfForm → OccurrenceInDegreeQ
def ModelExC : Prop := ArtinGalois.ZZ.ForallPadicBases fun _ _ B => ∀ star Mx (G : Geo B star Mx) (R : Type) [CommRing R] [Algebra G.O R] (nb : ℕ)
  (_ : Module.Basis (Fin nb) G.O R) (U : Subgroup (FiniteAdelicGeneralLinear₂ G.K G.N)) (κ : U →* Rˣ) (ρ : Representation R U (Fin G.nd → R)),
  IsLevelK (auxiliaryObject₂ G.K (G.S \ Mx)) U κ → IsCoef (O := G.O) G.V κ ρ →
  ∃ (rk : ℕ → ℕ) (C : MatrixComplex₂ R rk) (T : RamanujanSelberg.Pl G.K → ℕ → GradedMatrixEnd rk R) (i : C.cc ⟶ LevelCochainComplex₄ U ρ) (r : LevelCochainComplex₄ U ρ ⟶ C.cc),
    Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp i r) (CategoryTheory.CategoryStruct.id _)) ∧
    Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp r i) (CategoryTheory.CategoryStruct.id _)) ∧
    ∀ w ∉ auxiliaryObject₂ G.K G.S, ∀ j ≤ G.N, ∃ (t : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ) (t' : C.cc ⟶ C.cc), IsHecke w j t ∧
      (∀ q x, (t'.f q).hom x = T w j q *ᵥ x) ∧
      Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp t' i) (CategoryTheory.CategoryStruct.comp i t))
def ClassExJ : Prop := OccurrenceInDegreeQ → ModelExC → ArtinGalois.ZZ.LatEx → ArtinGalois.ZZ.LocWell → ArtinGalois.ZZ.ClassEx
def KWt : Prop := ∀ π : Form, (π.f.n = 3 → ∀ s, π.weights s = {-1, 0, 1} → ∀ j, wtOf π s j = 0) ∧
  (π.f.n = 1 → ∀ s, π.weights s = {0} → ∀ j, wtOf π s j = 0)
end CohomologyClassExistence
end ArtinGalois.GLnCohomologyOccurrence
