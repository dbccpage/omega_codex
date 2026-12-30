import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
noncomputable section
open Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.X
abbrev SurfaceForm₂ (K : Type) [Field K] : Type := K × K × K[X]
section
variable {K : Type} [Field K]
def fv {R : Type} [Field R] (ι : K →+* R) (g : SurfaceForm₂ K) (z : R × R) : R := (ι g.1 * z.1 + ι g.2.1) * z.2 + g.2.2.eval₂ ι z.1
abbrev FormSurface (ι : K →+* ℂ) (Fo : Set (SurfaceForm₂ K)) : Type := {z : ℂ × ℂ // ∀ g ∈ Fo, fv ι g z ≠ 0}
def IsFiniteFormSet (d : ℕ) (Fo : Set (SurfaceForm₂ K)) : Prop := Fo.Finite ∧ ∀ g ∈ Fo, g ≠ 0 ∧ g.2.2.natDegree ≤ d
def IsFormTuple {I : Type} (d : ℕ) (Fo : Set (SurfaceForm₂ K)) (g : I → SurfaceForm₂ K) : Prop := (∀ i, (g i).2.2.natDegree ≤ d) ∧ ∀ i j, i ≠ j → g i - g j ∈ Fo
end
structure InductionStepSetting (m : ProfiniteInt₃) (B : Fam) (K L : Type) [Field K] [Field L] [Algebra K L] where
  ι : L →+* ℂ
  σ : K →+* ℂ
  E : Fam
  γ : GaugeType K
  α : L
  d : ℕ
  sys : Sys m B
  hd : 0 < d ∧ Module.finrank K L = d + 1 ∧ (minpoly K α).natDegree = d + 1
  spl : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1
  pre : Pre (ι.comp (algebraMap K L)) σ E B
  qd : Q (ι.comp (algebraMap K L)) σ E d
  gau : IsCompatibleGauge (ι.comp (algebraMap K L)) σ B γ ∧ IsGaugeBetween (ι.comp (algebraMap K L)) B E γ
variable {m : ProfiniteInt₃} {B : Fam} {K L : Type} [Field K] [Field L] [Algebra K L]
abbrev InductionStepSetting.i (s : InductionStepSetting m B K L) : K →+* ℂ := s.ι.comp (algebraMap K L)
def arc (a r : ℂ) (d : ℕ) (z : ℂ) : ℂ × ℂ := (a + r * z, a ^ d)
def InductionStepSetting.IsMovedFormGauge (s : InductionStepSetting m B K L) {Fo : Set (SurfaceForm₂ K)} (y : K × K) (π : G (FormSurface s.i Fo)) (π' : G (FormSurface s.σ Fo)) {I : Type}
    (g : I → SurfaceForm₂ K) (c : G (M I)) : Prop :=
  ∃ (a : I ↪ K) (φ : C(FormSurface s.i Fo, M I)) (φ' : C(FormSurface s.σ Fo, M I)), (∀ i, a i = fv (RingHom.id K) (g i) y) ∧
    Rep φ (fun z i => fv s.i (g i) z.1) ∧ Rep φ' (fun z i => fv s.σ (g i) z.1) ∧ c = mv B (s.γ I a) (profinitePathMap φ π) (profinitePathMap φ' π')
structure At (s : InductionStepSetting m B K L) (Fo : Set (SurfaceForm₂ K)) where
  σ' : L →+* ℂ
  r : ℂ
  r' : ℂ
  y : K × K
  y1 : FormSurface s.i Fo
  b : FormSurface s.i Fo
  y2 : FormSurface s.σ Fo
  b' : FormSurface s.σ Fo
  π : G (FormSurface s.i Fo)
  π' : G (FormSurface s.σ Fo)
  ext : σ'.comp (algebraMap K L) = s.σ
  hr : r ≠ 0 ∧ r' ≠ 0 ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → ∀ g ∈ Fo,
    fv s.i g (arc (s.ι s.α) r s.d z) ≠ 0 ∧ fv s.σ g (arc (σ' s.α) r' s.d z) ≠ 0
  hy : y1.1 = (s.i y.1, s.i y.2) ∧ y2.1 = (s.σ y.1, s.σ y.2) ∧ b.1 = arc (s.ι s.α) r s.d 1 ∧ b'.1 = arc (σ' s.α) r' s.d 1
  hp : π ∈ P y1 b ∧ π' ∈ P y2 b'
  fix : ∀ (I : Type) [Finite I] (g : I → SurfaceForm₂ K) c z z', IsFormTuple s.d Fo g → s.IsMovedFormGauge y π π' g c →
    Cv (fun a i => fv s.i (g i) (arc (s.ι s.α) r s.d (unitCirclePoint₂ a))) z →
    Cv (fun a i => fv s.σ (g i) (arc (σ' s.α) r' s.d (unitCirclePoint₂ a))) z' → tr B c c z = lp z' m
def At.IsGaugeAtValues {s : InductionStepSetting m B K L} {Fo} (a : At s Fo) {I : Type} (g : I → SurfaceForm₂ K) (b : I ↪ L) (e : G (M I)) : Prop :=
  IsFormTuple s.d Fo g ∧ (∀ i, b i = fv (algebraMap K L) (g i) (s.α, s.α ^ s.d)) ∧ ∃ c ρ ρ', s.IsMovedFormGauge a.y a.π a.π' g c ∧
    Cv (fun x i => fv s.i (g i) (arc (s.ι s.α) a.r s.d (1 - x))) ρ ∧
    Cv (fun x i => fv s.σ (g i) (arc (a.σ' s.α) a.r' s.d (1 - x))) ρ' ∧ e = mv B c ρ ρ'
def At.ga {s : InductionStepSetting m B K L} {Fo} (a : At s Fo) {I : Type} (b : I ↪ L) (e : G (M I)) : Prop :=
  ∃ g : I → SurfaceForm₂ K, (∀ i, (g i).1 = 0 ∧ (g i).2.2.degree < s.d) ∧ a.IsGaugeAtValues g b e
def InductionStepSetting.BasePointDataPredicateHolds (s : InductionStepSetting m B K L) (p : ∀ Fo, At s Fo → Prop) : Prop := ∃ F0, IsFiniteFormSet s.d F0 ∧ ∀ Fo, IsFiniteFormSet s.d Fo → F0 ⊆ Fo → ∀ a, p Fo a
def All (p : ∀ (m : ProfiniteInt₃) (B : Fam) (K L : Type) [Field K] [Field L] [Algebra K L], InductionStepSetting m B K L → Prop) : Prop :=
  ∀ (m : ProfiniteInt₃) (B : Fam) (K L : Type) [Field K] [Field L] [Algebra K L] (s : InductionStepSetting m B K L), p m B K L s
def AtomicCaseStatement : Prop := All fun _ _ _ _ _ _ _ s => ∀ Fo, IsFiniteFormSet s.d Fo → Nonempty (At s Fo)
def D1 : Prop := All fun _ _ K L _ _ _ s => ∀ (I : Type) [Finite I] (b : I ↪ L),
  (s.BasePointDataPredicateHolds fun _ a => ∃! e, a.ga b e) ∧ (s.BasePointDataPredicateHolds fun _ a => ∀ e, a.ga b e → e ∈ P (pt s.ι b) (pt a.σ' b)) ∧
  ∀ g : I → SurfaceForm₂ K, (∀ i, (g i).2.2.natDegree ≤ s.d ∧ b i = fv (algebraMap K L) (g i) (s.α, s.α ^ s.d)) →
    s.BasePointDataPredicateHolds fun _ a => ∀ e, a.ga b e ↔ a.IsGaugeAtValues g b e
def D2 : Prop := All fun _ B K L _ _ _ s => ∀ (I : Type) [Finite I] (b : I ↪ L),
  (∀ b' : I ↪ L, pt s.ι b = pt s.ι b' → s.BasePointDataPredicateHolds fun _ a => ∀ e, a.ga b e ↔ a.ga b' e) ∧
  (∀ (J : Type) (j : J ↪ I), s.BasePointDataPredicateHolds fun _ a => ∀ e e', a.ga b e → a.ga (j.trans b) e' → GaugeLiesOver B j (pt s.ι b) e e') ∧
  ∀ b0 : I ↪ K, (∀ i, b i = algebraMap K L (b0 i)) → s.BasePointDataPredicateHolds fun _ a => a.ga b (s.γ I b0)
def D3 : Prop := All fun _ B K L _ _ _ s => ∀ (I J : Type) [Finite I] [Finite J] [Nontrivial I] (S : I ↪ L) (h : J → L[X])
  (u v : Option I ↪ L) (hu hv : J ↪ L), (∀ j, h j ∈ AdjoinPolynomialClass K s.α) → (∀ i, u (some i) = S i ∧ v (some i) = S i) →
  (∀ j, hu j = (h j).eval (u none) ∧ hv j = (h j).eval (v none)) → s.BasePointDataPredicateHolds fun _ a =>
    ∀ (l : C(PuncturedLine (cf s.ι S), M J)) (l' : C(PuncturedLine (cf a.σ' S), M J)), Rep l (fun z j => (h j).eval₂ s.ι z.1) →
      Rep l' (fun z j => (h j).eval₂ a.σ' z.1) → ∀ x y x' y', x.1 = s.ι (u none) → y.1 = s.ι (v none) →
      x'.1 = a.σ' (u none) → y'.1 = a.σ' (v none) → ∀ e1 e2 e3 e4, a.ga u e1 → a.ga v e2 → a.ga hu e3 → a.ga hv e4 →
      ∀ p ∈ P x y, ∃ p' ∈ P x' y',
        tr B e1 e2 (profinitePathMap (inc _) p) = profinitePathMap (inc _) p' ∧ tr B e3 e4 (profinitePathMap l p) = profinitePathMap l' p'
def D4 : Prop := AtomicCaseStatement → D1 → D2 → D3 → StructureGaugeEquivalence → InverseLimitImplication → TeichmullerClauseB → InductionStep₂
end PadicSections.GrothendieckTeichmullerTheory.X
