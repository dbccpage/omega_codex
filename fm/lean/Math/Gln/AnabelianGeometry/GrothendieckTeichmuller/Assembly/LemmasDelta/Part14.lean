import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

def SmallPolynomialsSplit : Prop := ∀ (K : Type) [Field K] (ι : K →+* ℂ) (d : ℕ),
  (∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) → ∀ p : K[X], p ≠ 0 →
  p.natDegree ≤ d → p.Splits ∧ ∀ z, p.eval₂ ι z = 0 → ∃ x, p.IsRoot x ∧ z = ι x
def SquarePathsHomotopic : Prop := ∀ (Y : Type) [TopologicalSpace Y] (F : C(unitInterval × unitInterval, Y))
  (b r t l : C(unitInterval, Y)), (∀ s, b s = F (s, 0) ∧ t s = F (s, 1) ∧ l s = F (0, s) ∧ r s = F (1, s)) →
  curveClass₂ t * curveClass₂ l = curveClass₂ r * curveClass₂ b
def IsLogarithmAlongPath {Y : Type} [TopologicalSpace Y] (w : Y → ℂ) {x y : Y} (γ : Path x y) (u : ℂ) : Prop :=
  ∃ θ : C(unitInterval, ℂ), (∀ s, w (γ s) = Complex.exp (θ s)) ∧ θ 1 - θ 0 = u
def ConvexTimesAnnulusCyclic : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set V) (R : Set ℝ),
  Convex ℝ U → R.OrdConnected → 0 ∉ R → ∀ x y : {v : V × ℂ // v.1 ∈ U ∧ ‖v.2‖ ∈ R},
  (∀ (γ δ : Path x y) u, IsLogarithmAlongPath (fun v => v.1.2) γ u → IsLogarithmAlongPath (fun v => v.1.2) δ u → cls γ = cls δ) ∧
  ∀ (γ δ : Path x x) (n : ℤ), IsLogarithmAlongPath (fun v => v.1.2) γ (2 * Real.pi * Complex.I * n) →
    IsLogarithmAlongPath (fun v => v.1.2) δ (2 * Real.pi * Complex.I) → cls γ = cls δ ^ n
def PathsAvoidVerticals : Prop := ∀ (c : ℂ × ℂ → Prop) (Z : Set ℂ), IsOpen {z | c z} → Z.Finite →
  ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, Subtype c)), Topology.IsEmbedding i →
  Set.range i = {z | z.1.1 ∉ Z} → ∀ x y, Set.SurjOn (profinitePathMap i) (P x y) (P (i x) (i y))
def FibrationWithSection : Prop := ∀ (Z I : Type) [TopologicalSpace Z] [Finite I] (τ : C(Z, PlaneConfiguration I)) (s : C(Z, PuncturedLineFamily τ)),
  (∀ z, PuncturedLineFamily.pr τ (s z) = z) → ∀ (z : Z) (u : PuncturedLine (τ z)), PuncturedLineFamily.fib τ z u = s z → ∀ p ∈ P (s z) (s z),
  ∃ l ∈ P u u, p = profinitePathMap (PuncturedLineFamily.fib τ z) l * profinitePathMap s (profinitePathMap (PuncturedLineFamily.pr τ) p)
def IsGraphComplementOffVerticals (c : ℂ × ℂ → Prop) (Z : Set ℂ) {J : Type} (u : J → ℂ → ℂ) : Prop :=
  IsOpen {z | c z} ∧ Z.Finite ∧ (∀ j, ContinuousOn (u j) Zᶜ) ∧
  ∀ t ∉ Z, (Function.Injective fun j => u j t) ∧ ∀ p, c (t, p) ↔ ∀ j, p ≠ u j t
def FibreAndSectionGenerate : Prop := ∀ (c : ℂ × ℂ → Prop) (Z : Set ℂ) (J : Type) [Finite J] (u : J → ℂ → ℂ), IsGraphComplementOffVerticals c Z u →
  ∀ (e b : ℂ → Prop) (l : C(Subtype e, Subtype c)) (s : C(Subtype b, Subtype c)) (w : Subtype e)
    (x : Subtype b), {t | ¬ b t}.Finite → x.1 ∉ Z → (∀ p, c (x.1, p) → e p) →
    (∀ p, (l p).1 = (x.1, p.1)) → (∀ t, (s t).1.1 = t.1) → l w = s x →
    ∀ g ∈ P (s x) (s x), ∃ α ∈ P w w, ∃ β ∈ P x x, g = profinitePathMap l α * profinitePathMap s β
def pushImplication : Prop := T.PathGroupTopologyFacts → PathsAvoidVerticals
def baseSectionImplication : Prop := T.Fib → FibrationWithSection
def generationImplication : Prop := PathsAvoidVerticals → FibrationWithSection → FibreAndSectionGenerate

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f)
abbrev ClosedPlaneData.UnsplitPlanes : Type := {l : D.Pl // ¬ l.1.2.IsRoot l.1.1}
def ClosedPlaneData.u (ι : K →+* ℂ) : D.Gr ⊕ D.UnsplitPlanes → ℂ → ℂ :=
  Sum.elim (fun g t => g.1.eval₂ ι t) fun l t => l.1.1.2.eval₂ ι t / (t - ι l.1.1.1)
def ClosedPlaneData.V1 (y : K × K) : Set K := {p | ∃ g ∈ D.SurfaceFormSet, fv (RingHom.id K) g (y.1, p) = 0}
def ClosedPlaneData.V2 (y : K × K) : Set K := {t | ∃ g ∈ D.SurfaceFormSet, fv (RingHom.id K) g (t, y.2) = 0}
abbrev sb (V : Set K) : V ↪ K := Function.Embedding.subtype (· ∈ V)
end
def RulingStatement : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f),
  (∀ t, t ∉ ι '' (D.S : Set K) → ∀ p, (∀ g ∈ D.SurfaceFormSet, fv ι g (t, p) ≠ 0) ↔ ∀ j, p ≠ D.u ι j t) ∧
  ∀ y, D.IsGenericBasePoint y → ∃ Z, ι '' (D.S : Set K) ⊆ Z ∧ ι y.1 ∉ Z ∧
    IsGraphComplementOffVerticals (fun z => ∀ g ∈ D.SurfaceFormSet, fv ι g z ≠ 0) Z (D.u ι)
def PlaneDataClosing : Prop := One fun K _ _ d f => ∀ (S : Finset K) (Gr : Finset K[X]) (Pl : Finset (K × K[X])),
  (∀ g ∈ Gr, g.natDegree ≤ d) → (∀ l ∈ Pl, l.2.natDegree ≤ d) →
  ∃ D : ClosedPlaneData K d f, S ⊆ D.S ∧ Gr ⊆ D.Gr ∧ Pl ⊆ D.Pl
def GenericBasePointExists : Prop := One fun K _ _ d f => ∀ D : ClosedPlaneData K d f, ∃ A : Set K, A.Finite ∧ ∀ t ∉ A,
  {p | ¬ D.IsGenericBasePoint (t, p)}.Finite
def HS : Prop := One fun K _ _ d f => ∀ D : ClosedPlaneData K d f,
  IsFormTuple d {h | D.Has h} D.g0 ∧ IsFormTuple d {h | D.Has h} D.g1 ∧ IsFormTuple d {h | D.Has h} D.g2
def FormsNonvanishingOnThreefold : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) (g : SurfaceForm₂ K) (t p q : ℂ), g.2.2.natDegree ≤ d →
  D.Has g → t ∉ ι '' (D.S : Set K) → (g.1 = 0 → g.2.1 ≠ 0 → ∀ h ∈ D.Gr, p ≠ h.eval₂ ι t) →
  (g.1 ≠ 0 → ∀ l ∈ D.Pl, q ≠ ι l.1 * p + l.2.eval₂ ι t) → ι g.1 * q + ι g.2.1 * p + g.2.2.eval₂ ι t ≠ 0
def RuledSurfacePathConnected : Prop := One fun K _ ι d f => ∀ D : ClosedPlaneData K d f, PathConnectedSpace (FormSurface ι D.SurfaceFormSet)
def FibrationTower : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) y (a : SurfaceSideData D ι y),
  Nontrivial D.S ∧ Nontrivial D.Gr ∧ Nontrivial D.Pl ∧
  ∃ (τ : C(PuncturedLine (cf ι (Function.Embedding.subtype (· ∈ D.S))), PlaneConfiguration D.Gr)) (υ : C(PuncturedLineFamily τ, PlaneConfiguration D.Pl))
    (e : C(FormSurface ι D.SurfaceFormSet, PuncturedLineFamily υ)), (∀ t g, (τ t).1 g = g.1.eval₂ ι t.1) ∧
    (∀ w l, (υ w).1 l = ι l.1.1 * w.1.2 + l.1.2.eval₂ ι w.1.1.1) ∧
    (∀ z, (e z).1.1.1.1.1 = z.1.1 ∧ (e z).1.1.1.2 = z.1.2 ∧ (e z).1.2 = z.1.1 * z.1.2) ∧
    a.f0 = (inc _).comp ((PuncturedLineFamily.pr τ).comp ((PuncturedLineFamily.pr υ).comp e)) ∧
    a.f1 = (PuncturedLineFamily.up τ).comp ((PuncturedLineFamily.pr υ).comp e) ∧ a.f2 = (PuncturedLineFamily.up υ).comp e
def TwoLinesGenerate : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) y (a : SurfaceSideData D ι y), D.IsGenericBasePoint y →
  Finite (D.V1 y) ∧ Finite (D.V2 y) ∧ Nontrivial (D.V1 y) ∧ Nontrivial (D.V2 y) ∧
  ∃ (l : C(PuncturedLine (cf ι (sb (D.V1 y))), FormSurface ι D.SurfaceFormSet)) (k : C(PuncturedLine (cf ι (sb (D.V2 y))), FormSurface ι D.SurfaceFormSet))
    (w : _) (x : _), (∀ p, (l p).1 = (ι y.1, p.1)) ∧ (∀ t, (k t).1 = (t.1, ι y.2)) ∧ l w = a.b ∧
    k x = a.b ∧ ∀ g ∈ ProfiniteFundamentalGroup a.b, ∃ α ∈ P w w, ∃ β ∈ P x x, g = profinitePathMap l α * profinitePathMap k β
def IsPartnerForAllForms {m B K L} [Field K] [Field L] [Algebra K L] (s : InductionStepSetting m B K L)
    (D : ClosedPlaneData K s.d (minpoly K s.α)) (p : G (FormSurface s.i D.SurfaceFormSet)) (p' : G (FormSurface s.σ D.SurfaceFormSet)) : Prop :=
  ∀ (I : Type) [Finite I] (g : I → SurfaceForm₂ K) φ φ', IsFormTuple s.d {h | D.Has h} g →
    Rep φ (fun z i => fv s.i (g i) z.1) → Rep φ' (fun z i => fv s.σ (g i) z.1) →
    s.E I (profinitePathMap φ p) = profinitePathMap φ' p'
def LineRestrictionCompatibility : Prop := Two fun _ _ _ _ _ _ _ s D _ a a' =>
  (∀ p ∈ ProfiniteFundamentalGroup a.b, ∃ p' ∈ ProfiniteFundamentalGroup a'.b, IsPartnerForAllForms s D p p') ∧ ∀ p' ∈ ProfiniteFundamentalGroup a'.b, ∃ p ∈ ProfiniteFundamentalGroup a.b, IsPartnerForAllForms s D p p'
def deltaClauseOne : Prop := SmallPolynomialsSplit → FormsNonvanishingOnThreefold
def deltaClauseTwo : Prop := RulingStatement → RuledSurfacePathConnected
def deltaClauseThree : Prop := HS → FormsNonvanishingOnThreefold → FibrationTower
def deltaClauseFour : Prop := SmallPolynomialsSplit → RulingStatement → FibreAndSectionGenerate → TwoLinesGenerate
def assemblyFirstImplication : Prop := Base → EquivariantTuples.PartnersExist → TwoLinesGenerate → LineRestrictionCompatibility
def deltaClauseFive : Prop := PlaneDataClosing → GenericBasePointExists → HS → FormsNonvanishingOnThreefold → RuledSurfacePathConnected → DataClosure
def lXF : Prop := Base → FormsNonvanishingOnThreefold → FibrationTower → ThreefoldGroupEmbedding
def deltaClauseSix : Prop := Base → FibrationTower → FloorsStatement
def deltaClauseSeven : Prop := HS → ThreefoldGroupEmbedding → LineRestrictionCompatibility → RulingCurveGeneration

theorem rulingCurveGeneration_and_fibration_facts (b : Base) (ta : T.PathGroupTopologyFacts) (fib : T.Fib) (pa : EquivariantTuples.PartnersExist) (rt : SmallPolynomialsSplit) (ru : RulingStatement) (cl : PlaneDataClosing)
    (ty : GenericBasePointExists) (hs : HS) (k1 : pushImplication) (k2 : baseSectionImplication) (k3 : generationImplication) (k4 : deltaClauseOne) (k5 : deltaClauseTwo) (k6 : deltaClauseThree)
    (k7 : deltaClauseFour) (k8 : assemblyFirstImplication) (k9 : deltaClauseFive) (k10 : lXF) (k11 : deltaClauseSix) (k12 : deltaClauseSeven) :
    DataClosure ∧ ThreefoldGroupEmbedding ∧ FloorsStatement ∧ RulingCurveGeneration ∧ PathsAvoidVerticals ∧ FibrationWithSection ∧ FibreAndSectionGenerate ∧ FibrationTower ∧ LineRestrictionCompatibility :=
  have g := k3 (k1 ta) (k2 fib)
  have t := k6 hs (k4 rt)
  have xf := k10 b (k4 rt) t
  have x1 := k8 b pa (k7 rt ru g)
  ⟨k9 cl ty hs (k4 rt) (k5 ru), xf, k11 b t, k12 hs xf x1, k1 ta, k2 fib, g, t, x1⟩

end PadicSections.GrothendieckTeichmullerTheory.X
