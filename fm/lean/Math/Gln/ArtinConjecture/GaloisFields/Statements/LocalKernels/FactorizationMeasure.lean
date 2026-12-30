import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.IsometricFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev KernelCoordinateDomain (g : GlobalChoices k) (N r : ℕ) : Type := (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)

def μY (g : GlobalChoices k) (N r : ℕ) : Measure (KernelCoordinateDomain g N r) := (Measure.pi fun _ => g.μm).prod (Measure.pi fun _ => g.μ)

def uH (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
    else 0)

def aH (N r : ℕ) (a : RamanujanSelberg.G k r) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if h : i.val < r ∧ j.val < r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0)

def GlobalKernelIntegrand (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (a : RamanujanSelberg.G k r) (b : KernelCoordinateDomain g N r) : ℂ :=
  Φ (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _))) (aH N r a * uH g N r b)) * ((g.Z N).χ (uH g N r b))⁻¹

def AgreeAwayFromPlace (g : GlobalChoices k) (v : (places k).V) (x x' : RamanujanSelberg.Ad k) : Prop :=
  x.1 = x'.1 ∧ ∀ w ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, x.2 w = x'.2 w

def IsIndependentOfPlace (g : GlobalChoices k) (v : (places k).V) {N r : ℕ} (G : KernelCoordinateDomain g N r → ℂ) : Prop :=
  ∀ b b' : KernelCoordinateDomain g N r, (∀ p, AgreeAwayFromPlace g v (b.1 p).1 (b'.1 p).1) → (∀ p, AgreeAwayFromPlace g v (b.2 p) (b'.2 p)) → G b = G b'

def cw (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : w.adicCompletion k :=
  (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y)).2 w

def prS (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {N r : ℕ} (b : KernelCoordinateDomain g N r) :
    ((QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) × (QL.OffBlockIndex N r → (g.Qs v h).x.K)) × (QL.OffBlockIndex N r → (g.Qs v h).x.K) :=
  ((fun p => (b.1 p).1.2 (g.Qs v h).w, fun p => (b.2 p).2 (g.Qs v h).w),
    fun p => cw g (g.Qs v h).w ((b.2 p).2 (conjOf (g.Qs v h).w)))

def prI (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {N r : ℕ} (b : KernelCoordinateDomain g N r) :
    (QL.InertMiddleCoordinates N r → (g.Qi v h).x.K) × (QL.OffBlockIndex N r → (g.Qi v h).x.K) :=
  (fun p => (b.1 p).1.2 (g.Qi v h).w, fun p => (b.2 p).2 (g.Qi v h).w)

end glob

section loc
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

def SplitLocalIntegrand (Q : QS G) (N r : ℕ) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r)
    (z : ((QL.InertMiddleCoordinates N r → Q.x.K) × (QL.OffBlockIndex N r → Q.x.K)) × (QL.OffBlockIndex N r → Q.x.K)) : ℂ :=
  Φ ((upperLeftBlockEmbed N a₁.val * Q.splitLocalYElement N r z.1.1 z.1.2)⁻¹ * blockSwapMatrix N r * (upperLeftBlockEmbed N a₂.val * Q.splitLocalYElement N r (-z.1.1) z.2)) *
    conj (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement N r z.1.1 z.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement N r (-z.1.1) z.2)

def splitKernelCoordinateMeasure (Q : QS G) (N r : ℕ) : Measure (((QL.InertMiddleCoordinates N r → Q.x.K) × (QL.OffBlockIndex N r → Q.x.K)) × (QL.OffBlockIndex N r → Q.x.K)) :=
  ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (Measure.pi fun _ => Q.D.dx)

def inertLocalYElement (Q : QL G) (N r : ℕ) (bM : QL.InertMiddleCoordinates N r → Q.x.K) (bF : QL.OffBlockIndex N r → Q.x.K) : Matrix (Fin N) (Fin N) Q.x.K :=
  of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then bM ⟨(i, j), h.1, h'.1, h'.2⟩ else bF ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
    else 0

def InertLocalIntegrand (Q : QL G) (N r : ℕ) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (a : Q.x.G r)
    (z : (QL.InertMiddleCoordinates N r → Q.x.K) × (QL.OffBlockIndex N r → Q.x.K)) : ℂ :=
  Φ (Q.act (Q.s0 N r) (Q.ul N a.val * inertLocalYElement Q N r z.1 z.2)) * conj (Q.inertSuperdiagonalCharacter (inertLocalYElement Q N r z.1 z.2))

end loc

def HOneSplitS : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (v : (places k).V)
  (h : (places k).split v), ∃ R : (KernelCoordinateDomain g N r → ℂ) → ℂ, ∀ (F : ((QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) × (QL.OffBlockIndex N r → (g.Qs v h).x.K)) ×
    (QL.OffBlockIndex N r → (g.Qs v h).x.K) → ℂ) (Gf : KernelCoordinateDomain g N r → ℂ), IsIndependentOfPlace g v Gf →
    ∫ b, F (prS g v h b) * Gf b ∂μY g N r = (∫ z, F z ∂splitKernelCoordinateMeasure (g.Qs v h) N r) * R Gf

def HOneSplitI : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (v : (places k).V)
  (h : ¬ (places k).split v), ∃ R : (KernelCoordinateDomain g N r → ℂ) → ℂ, ∀ (F : (QL.InertMiddleCoordinates N r → (g.Qi v h).x.K) × (QL.OffBlockIndex N r → (g.Qi v h).x.K) → ℂ)
    (Gf : KernelCoordinateDomain g N r → ℂ), IsIndependentOfPlace g v Gf →
    ∫ b, F (prI g v h b) * Gf b ∂μY g N r =
      (∫ z, F (fun p => (g.Qi v h).δv * (g.Qi v h).e.f (z.1 p), z.2)
        ∂(Measure.pi fun _ => (g.Qi v h).Dy.dx).prod (Measure.pi fun _ => (g.Qi v h).Dx.dx)) * R Gf

def HIntSplitS : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ)
  (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (r : ℕ), 2 * r < 2 * n + 1 → ∀ (v : (places k).V) (h : (places k).split v)
  (D D' : FiniteLocalData g n), D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
  ∃ (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (Gf : RamanujanSelberg.G k r → KernelCoordinateDomain g (2 * n + 1) r → ℂ),
    Continuous e ∧ Continuous e.symm ∧ (∀ y, ‖e y‖ = ‖y‖) ∧
    (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
    (∀ y, e y = cw g (g.Qs v h).w y) ∧ (∀ a, IsIndependentOfPlace g v (Gf a)) ∧
    (∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, ∀ y a, Gf (a * RamanujanSelberg.finitePlaceEmbedding w y) = Gf a) ∧
    ∀ a b, GlobalKernelIntegrand g (2 * n + 1) r (S.Φa * D.Φ) a b = SplitLocalIntegrand (g.Qs v h) (2 * n + 1) r (D.Φs v h) (cpt (g.Qs v h).w a)
        (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v h).w) a)) (prS g v h b) * Gf a b ∧
      GlobalKernelIntegrand g (2 * n + 1) r (S.Φa * D'.Φ) a b = SplitLocalIntegrand (g.Qs v h) (2 * n + 1) r (D'.Φs v h) (cpt (g.Qs v h).w a)
        (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v h).w) a)) (prS g v h b) * Gf a b

def HIntSplitI : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ)
  (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (r : ℕ), 2 * r < 2 * n + 1 → ∀ (v : (places k).V) (h : ¬ (places k).split v)
  (D D' : FiniteLocalData g n), D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
  ∃ Gf : RamanujanSelberg.G k r → KernelCoordinateDomain g (2 * n + 1) r → ℂ, (∀ a, IsIndependentOfPlace g v (Gf a)) ∧
    (∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, ∀ y a, Gf (a * RamanujanSelberg.finitePlaceEmbedding w y) = Gf a) ∧
    ∀ a b, GlobalKernelIntegrand g (2 * n + 1) r (S.Φa * D.Φ) a b = InertLocalIntegrand (g.Qi v h) (2 * n + 1) r (D.Φi v h) (cpt (g.Qi v h).w a) (prI g v h b) * Gf a b ∧
      GlobalKernelIntegrand g (2 * n + 1) r (S.Φa * D'.Φ) a b = InertLocalIntegrand (g.Qi v h) (2 * n + 1) r (D'.Φi v h) (cpt (g.Qi v h).w a) (prI g v h b) * Gf a b

def SplitLocalIntegralProportional : Prop := ∀ {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G) (N r : ℕ), 2 * r < N → ∃ C : ℂ, C ≠ 0 ∧ ∀ (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r),
    Q.SplitSliceIntegral N r Φ a₁ a₂ = C * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (((N : ℂ) - r - 1) / 2) * ∫ z, SplitLocalIntegrand Q N r Φ a₁ a₂ z ∂splitKernelCoordinateMeasure Q N r

def HAbSplit : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (r : ℕ) (v : (places k).V) (z : ℂ),
  ∃ P : RamanujanSelberg.G k r → ℂ, (∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, ∀ y a, P (a * RamanujanSelberg.finitePlaceEmbedding w y) = P a) ∧
    ((∀ h : (places k).split v, ∀ a : RamanujanSelberg.G k r, ((ab a : ℝ) : ℂ) ^ z =
      P a * ((‖(cpt (g.Qs v h).w a).val.det‖ * ‖(cpt (conjOf (g.Qs v h).w) a).val.det‖ : ℝ) : ℂ) ^ z) ∧
     (∀ h : ¬ (places k).split v, ∀ a : RamanujanSelberg.G k r, ((ab a : ℝ) : ℂ) ^ z =
      P a * ((‖(cpt (g.Qi v h).w a).val.det‖ : ℝ) : ℂ) ^ z))

def HFactJ : Prop := HOneSplitS → HOneSplitI → HIntSplitS → HIntSplitI → SplitLocalIntegralProportional → HAbSplit → ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.KernelFactorizationIsometric

end ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
