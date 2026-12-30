import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SystemExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.TestFunctionSize
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalDataLift
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SupercuspidalFiniteness
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sx
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def complexPlaceAddChar (g : GlobalChoices k) (w : InfinitePlace k) : AddChar ℂ Circle :=
  g.ψ.compAddMonoidHom ((AddMonoidHom.inl (InfiniteAdeleRing k) _).comp
    ((AddMonoidHom.single (fun v : InfinitePlace k => v.Completion) w).comp
      (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.toAddEquiv.toAddMonoidHom))

def IsNormalisedArchimedeanProduct {N : ℕ} (g : GlobalChoices k) (Φa : RamanujanSelberg.G k N → ℂ) : Prop :=
  ∃ (x : ℂ) (Φ : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ), x ≠ 0 ∧ (∀ s, Φa s = x * ∏ w, Φ w (cI w s)) ∧
    ∀ w, WPhiInf (complexPlaceAddChar g w) (Φ w) = 1

structure FinSys (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (O : ℝ)
    (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ) where
  Φf : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → RamanujanSelberg.G k (2 * n + 1) → ℂ
  pure : ∀ i μ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) → ∃ Φs Φi f,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧
    (∀ᶠ v in cofinite, f v = 1) ∧ ArtinGalois.AutomorphicHeckeAnalysis.L8.IsUniformPureDatum T Tw n gc g i f (Φf i μ) Φs Φi
  size : ∃ C : ℝ, ∀ i μ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) → ∃ Lv : ℕ, (Lv : ℝ) ≤ C * (Tw.X i.1 * len μ) ^ O ∧
    Size g (Φf i μ) (C * (Tw.X i.1 * len μ) ^ O) Lv fun r => C * len μ * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))
  levelBound₂ : ∀ R : ℕ, ∃ C : ℝ, ∀ i, ∀ r ≤ R, r ≤ n → ∃ Lv : ℕ, 0 < Lv ∧ (Lv : ℝ) ≤ C * Tw.T i.1 ^ (Module.finrank ℚ k * r) ∧ ∀ s (u : RamanujanSelberg.G k r), g.InAdelicSymmetricSpace s →
    (∀ i j, (u.val i j).1 = if i = j then 1 else 0) →
    (∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (Lv : v.adicCompletion k)) →
    Φf i 0 (g.act s (GlobalChoices.un (of fun a b => if h : a.val < r ∧ b.val < r then u.val ⟨a, h.1⟩ ⟨b, h.2⟩ else if a = b then 1 else 0))) = Φf i 0 s
  hk : ∃ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ Tw.S, cpt w t = 1) ∧ (∀ a b, (t.val a b).1 = if a = b then 1 else 0) ∧ ∀ i,
    (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∉ Tw.S, ∀ x ∈ RamanujanSelberg.KO w _, Φf i 0 (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹)) = Φf i 0 s) ∧
    ∀ μ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) → ∃ (J : ℕ) (c : Fin J → ℂ)
      (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))), (∀ j, ∀ p ∈ l j, p.1 ∉ Tw.S) ∧
      (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) → ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
        mono (fun p => (∑ b, a (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ)) μ) ∧
      ∀ s, g.InAdelicSymmetricSpace s → Φf i μ s =
        ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φf i 0 (g.act s (x * t⁻¹))) t
  norm : ∀ i, g.H (2 * n + 1) 0 (Φa * Φf i 0) ab 1 = 1

def ArchimedeanProductTestFunction : Prop := ArchimedeanTestFunctionExists → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ),
  (∀ w, Continuous (complexPlaceAddChar g w) ∧ complexPlaceAddChar g w ≠ 1 ∧ ∀ x : ℝ, complexPlaceAddChar g w (x : ℂ) = 1) → 1 ≤ n → ∃ κ₀ : ℕ,
  ∀ (κ : ℕ) (Tw : Tower2 k), Tw.N = 2 * n + 1 → κ₀ ≤ κ → κ ≤ Tw.Gap → ∃ Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ, Arch Tw.l κ Φa ∧ IsNormalisedArchimedeanProduct g Φa

def ComplexPlaceCharacterProperties : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (w : InfinitePlace k),
  Continuous (complexPlaceAddChar g w) ∧ complexPlaceAddChar g w ≠ 1 ∧ ∀ x : ℝ, complexPlaceAddChar g w (x : ℂ) = 1

def FinitePlacesTestFunctionExists : Prop := In → Tree → SatakeG → LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ O : ℝ, ∀ (κ : ℕ) (Tw : Tower2 k) (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Tw.N = 2 * n + 1 →
    κ ≤ Tw.Gap → Arch Tw.l κ Φa → IsNormalisedArchimedeanProduct g Φa → ∃ c : ℂ, Nonempty (FinSys T Tw n gc g O (c • Φa))

section fin
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)

def fOf (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (v : (places k).V) (y : grp n ((places k).split v)) : ℂ :=
  ∏ p ∈ μ.support.filter (fun p => pl p = v), (W0 T Tw n gc).x i p (Pi.mulSingle v y) ^ μ p

structure LocFam where
  Φs : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → ∀ v (h : (places k).split v),
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ
  Φi : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → ∀ v (h : ¬ (places k).split v),
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ

variable {Tw n g}
def LocFam.loc (Lf : LocFam Tw n g) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (v : (places k).V)
    (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  if h : (places k).split v then Lf.Φs i μ v h (cpt (g.Qs v h).w s).val else Lf.Φi i μ v h (cpt (g.Qi v h).w s).val
def LocFam.Φf (Lf : LocFam Tw n g) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  if g.InAdelicSymmetricSpace s then ∏ᶠ v, Lf.loc i μ v s else 0
variable (Tw n g)

def ClS (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (h : (places k).split v) (fv : grp n ((places k).split v) → ℂ)
    (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) : Prop :=
  let W := W0 T Tw n gc
  ∃ (ω : _) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) Φv), (g.Qs v h).Test ω Φv ∧ IsUniformSplitFamily E ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
      if v ∈ W.S then (∀ o, E.f o = 1 ∧ Φv = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
          Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ (E.τ₁ o))
      else ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = fv (p o) ∧
        IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace

def ClI (v : (places k).V) (h : ¬ (places k).split v) (fv : grp n ((places k).split v) → ℂ)
    (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) : Prop :=
  let W := W0 T Tw n gc
  ∃ (ω : _) (E : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) Φv), (g.Qi v h).Test ω Φv ∧ IsUniformInertFamily E ∧
    ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = fv (p o) ∧
      IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace

def above (v : (places k).V) : Finset (RamanujanSelberg.Pl k) := {v.1, conjOf v.1}

def LocalFactorBounds (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (v : (places k).V) (B : ℝ) (a : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ s, g.InAdelicSymmetricSpace s → ‖φ s‖ ≤ B) ∧
  (∀ s u, g.InAdelicSymmetricSpace s → (∀ w ∈ above v, cpt w u ∈ RamanujanSelberg.KO w _ ∧ ∀ i j, Valued.v (((cpt w u).val - 1) i j) ≤
      Valued.v ((((places k).q v ^ a : ℕ)) : w.adicCompletion k)) → φ (g.act s u) = φ s) ∧
  (∀ s, g.InAdelicSymmetricSpace s → φ s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ (∀ w ∉ above v, z.val.2 w = 1) ∧ z.val.1 = 1 ∧
    ∀ w ∈ above v, ∀ i j, Valued.v ((((places k).q v ^ a : ℕ) : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val i j) ≤ 1) ∧
  ∀ s, g.InAdelicSymmetricSpace s → φ s ≠ 0 → ∀ (r : ℕ) (h : r ≤ 2 * n + 1), 1 ≤ r → 2 * r < 2 * n + 1 →
    (∀ w, ArtinGalois.KA.lowMinor (cpt w s).val r h ≠ 0) →
    ∏ w ∈ above v, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ y r ∧ (a = 0 → ∏ w ∈ above v, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ 1)

def CornerInv (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (v : (places k).V) (r b : ℕ) : Prop :=
  ∀ s (u : RamanujanSelberg.G k r), g.InAdelicSymmetricSpace s → (∀ w ∈ above v, cpt w u ∈ RamanujanSelberg.KO w r ∧ ∀ i j, Valued.v (((cpt w u).val - 1) i j) ≤
      Valued.v ((((places k).q v ^ b : ℕ)) : w.adicCompletion k)) →
    φ (g.act s (GlobalChoices.un (of fun a c => if h : a.val < r ∧ c.val < r then u.val ⟨a, h.1⟩ ⟨c, h.2⟩ else if a = c then 1 else 0))) = φ s

def lenAt (μ : (places k).P →₀ ℕ) (v : (places k).V) : ℕ := ∏ p ∈ μ.support.filter (fun p => pl p = v), nm p ^ μ p

end fin

section LocalFamilyConditions
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)

def IsSplitPlaceOfS (v : (places k).V) : Prop := v ∈ (W0 T Tw n gc).S ∧ (places k).split v

structure LocalFamilyAtSplitPlaces (O₀ : ℕ) (Lf : LocFam Tw n g) : Prop where
  cl : ∀ i μ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S → ClS T Tw n gc g i v h (fOf T Tw n gc i μ v) (Lf.Φs i μ v h)
  indep : ∀ i μ μ' v (h : (places k).split v), v ∈ (W0 T Tw n gc).S → Lf.Φs i μ v h = Lf.Φs i μ' v h
  bd : ∃ C : ℝ, ∀ i μ v, IsSplitPlaceOfS T Tw n gc v → ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (Lf.loc i μ v) v B a y ∧
    (v.1 ∈ Tw.Sd → B ≤ C * ((places k).q v : ℝ) ^ (O₀ * i.1) ∧ (a : ℝ) ≤ O₀ * i.1 + C ∧
      ∀ r, y r ≤ C * ((places k).q v : ℝ) ^ (-(2 * i.1 * r * (2 * n + 1 - r) : ℝ))) ∧
    (v.1 ∉ Tw.Sd → B ≤ C ∧ (a : ℝ) ≤ C ∧ ∀ r, y r ≤ C)
  corner : ∀ R : ℕ, ∃ C : ℕ, ∀ i v, IsSplitPlaceOfS T Tw n gc v → ∀ r ≤ R, r ≤ n →
    CornerInv n g (Lf.loc i 0 v) v r (if v.1 ∈ Tw.Sd then r * i.1 + C else C)
  shape : ∃ C : ℝ, ∀ i v, IsSplitPlaceOfS T Tw n gc v → v.1 ∈ Tw.Sd → ∀ s, g.InAdelicSymmetricSpace s → Lf.loc i 0 v s ≠ 0 →
    ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ (∀ w ∉ above v, z.val.2 w = 1) ∧ z.val.1 = 1 ∧
      ∀ w ∈ above v, ∀ a b : Fin (2 * n + 1), ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤
        (((places k).q v : ℕ) : ℝ) ^ (C + (i.1 : ℝ) * ((b.val : ℝ) - a.val))

structure LocalFamilyOffSplitPlaces (O₀ : ℕ) (Lf : LocFam Tw n g) : Prop where
  clS : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v (h : (places k).split v), v ∉ (W0 T Tw n gc).S →
    ClS T Tw n gc g i v h (fOf T Tw n gc i μ v) (Lf.Φs i μ v h)
  clI : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v (h : ¬ (places k).split v), ClI T Tw n gc g v h (fOf T Tw n gc i μ v) (Lf.Φi i μ v h)
  main : ∃ (C : ℝ) (R : Finset (places k).V) (t : RamanujanSelberg.G k (2 * n + 1)), (∀ w ∈ Tw.S, cpt w t = 1) ∧
    (∀ a b, (t.val a b).1 = if a = b then 1 else 0) ∧ t.val.IsDiag ∧ g.bar t = t ∧
    (∀ v, v ∉ R → ∀ w ∈ above v, cpt w t = 1) ∧
    (∀ i v, ¬ IsSplitPlaceOfS T Tw n gc v → ∃ c : ℂ, c ≠ 0 ∧ (v ∉ R → c = 1) ∧ ∀ s, g.InAdelicSymmetricSpace s →
      (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Lf.loc i 0 v (g.act s t⁻¹) = c) ∧
      (Lf.loc i 0 v (g.act s t⁻¹) ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧ cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, ¬ IsSplitPlaceOfS T Tw n gc v →
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (Lf.loc i μ v) v B a y ∧
        B ≤ (if v ∈ R then C else 1) * (lenAt μ v : ℝ) ^ O₀ ∧
        ((places k).q v : ℝ) ^ a ≤ (if v ∈ R then C else 1) * (lenAt μ v : ℝ) ^ O₀ ∧
        ∀ r, y r ≤ (if v ∈ R then C else 1) * lenAt μ v) ∧
      (v ∉ R → lenAt μ v = 1 → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Lf.loc i μ v s = 1) ∧
      (lenAt μ v = 1 → Lf.loc i μ v = Lf.loc i 0 v) ∧
      (∀ r ≤ n, CornerInv n g (Lf.loc i 0 v) v r (if v ∈ R then ⌈C⌉₊ else 0)) ∧
      (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _, Lf.loc i 0 v (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹)) = Lf.loc i 0 v s) ∧
      ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
        (∀ j, ∀ p ∈ l j, p.1 ∈ above v) ∧
        (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) →
          ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
            ∏ p ∈ μ.support.filter (fun p => pl p = v), ((∑ b, a (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ)) ^ μ p) ∧
        ∀ s, g.InAdelicSymmetricSpace s → Lf.loc i μ v s =
          ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Lf.loc i 0 v (g.act s (x * t⁻¹))) t

end LocalFamilyConditions

def AdelicConjugationCompatible : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k, IsConj c →
  (∀ x, c (c x) = x) ∧ ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), Valued.v ((c x).2 (conjOf w)) = Valued.v (x.2 w)

def ConjugationOnAdelicComponents : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k, IsConj c →
  (∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (c x).1 = 0) ∧
  ∀ (w : InfinitePlace k) (x : RamanujanSelberg.Ad k), x.2 = 0 → (∀ w', w' ≠ w → x.1 w' = 0) → (c x).2 = 0 ∧ ∀ w', w' ≠ w → (c x).1 w' = 0


section locS
def IsPrincipalCongruent {x : LocalCorrespondence.LF} {N : ℕ} (g : Matrix (Fin N) (Fin N) x.K) (a : ℕ) : Prop :=
  (∀ i j, ‖g i j‖ ≤ 1) ∧ ‖g.det‖ = 1 ∧ ∀ i j, ‖(g - 1) i j‖ ≤ (x.q : ℝ) ^ (-(a : ℤ))

def SplitLocalBounds {x : LocalCorrespondence.LF} {N : ℕ} (Φ : Matrix (Fin N) (Fin N) x.K → ℂ) (B : ℝ) (a : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ s, ‖Φ s‖ ≤ B) ∧
  (∀ s g₁ g₂, IsPrincipalCongruent g₁ a → IsPrincipalCongruent g₂ a → Φ (g₁⁻¹ * s * g₂) = Φ s) ∧
  (∀ s, Φ s ≠ 0 → IsUnit s.det ∧ ∃ z : x.Kˣ, (∀ i j, ‖((z : x.K) • s) i j‖ ≤ (x.q : ℝ) ^ a) ∧
    ∀ i j, ‖((z : x.K)⁻¹ • s⁻¹) i j‖ ≤ (x.q : ℝ) ^ a) ∧
  ∀ s, Φ s ≠ 0 → ∀ (r : ℕ) (h : r ≤ N), 1 ≤ r → 2 * r < N →
    ‖ArtinGalois.KA.lowMinor s r h‖ * ‖ArtinGalois.KA.lowMinor s⁻¹ r h‖ ≤ y r

def CornerLoc {x : LocalCorrespondence.LF} {N : ℕ} (Φ : Matrix (Fin N) (Fin N) x.K → ℂ) (r b : ℕ) : Prop :=
  ∀ s (u₁ u₂ : Matrix (Fin r) (Fin r) x.K), IsPrincipalCongruent u₁ b → IsPrincipalCongruent u₂ b → Φ ((upperLeftBlockEmbed N u₁)⁻¹ * s * upperLeftBlockEmbed N u₂) = Φ s

def SmoothW {x : LocalCorrespondence.LF} {N : ℕ} (W : x.G N → ℂ) : Prop :=
  ∃ V ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) x.K), ∀ g h : x.G N, h.val ∈ V → W (g * h) = W g

def FamilyComponentsAtSplitPlaces : Prop := In → Tree → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.EllipticPrimeRank.E1 →
  ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
  ∃ (M : ℕ) (τ0 : Fin M → LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1) × LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)),
    (∀ j, (τ0 j).1.SC ∧ (τ0 j).1.Generic ∧ (τ0 j).2.Generic ∧ (g.Qs v h).Dist (τ0 j).1 (τ0 j).2) ∧
    ∀ i : ArtinGalois.PW.Fam Tw, ∃ σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1),
      (∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁) ∧
      σ₁.Generic ∧ σ₂.Generic ∧ (g.Qs v h).Dist σ₁ σ₂ ∧ σ₁.IsDual σ₂ ∧ (∃ ω, σ₂.IsCentralCharacter ω) ∧
      (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
        (r (g.Qs v h).x (2 * n + 1) σ₁).IsTemperedParameter ∧ (r (g.Qs v h).x (2 * n + 1) σ₂).IsTemperedParameter) ∧
      (v.1 ∈ Tw.Sd → ArtinGalois.EllipticPrimeRank.Ell i.1 σ₁) ∧
      (v.1 ∉ Tw.Sd → σ₁.SC ∧ ∃ (j : Fin M) (χ : (g.Qs v h).x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ ∧ (τ0 j).1.IsDetCharacterTwist χ σ₁ ∧
        (τ0 j).2.IsDetCharacterTwist χ⁻¹ σ₂)

def LocTestSdP : Prop := LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → (ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ArtinGalois.EllipticWhittakerLocal.DeepTestFunctionWindowSize (F := F) (k := k)) →
  ∀ m : ℕ, Odd (m + 1) → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ C : ℝ, ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Q.SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C * (Q.x.q : ℝ) ^ (O * e) ∧
        (a : ℝ) ≤ O * e + C ∧ (∀ r, y r ≤ C * (Q.x.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ))) ∧
        (∀ r, 2 * r < m + 1 → CornerLoc (Q.SplitTestFunctionOfWhittaker W₁ W₂) r (r * e + ⌈C⌉₊)) ∧
        ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.Kˣ, ∀ a b : Fin (m + 1),
          ‖((z : Q.x.K) • s) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
          ‖((z : Q.x.K)⁻¹ • s⁻¹) a b‖ ≤ (Q.x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val))

def TestFunctionUnramifiedTwists : Prop := LocalWhittakerBounds₂ → ∀ m : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)), σ₁.SC → σ₁.Generic → σ₂.Generic → Q.Dist σ₁ σ₂ →
  ∃ C : ℝ, ∀ (χ : Q.x.Kˣ →* ℂˣ) (σ₁' σ₂' : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ → σ₁.IsDetCharacterTwist χ σ₁' →
    σ₂.IsDetCharacterTwist χ⁻¹ σ₂' → σ₂'.IsCentralCharacter ω →
    ∃ W₁ ∈ σ₁'.Wh Q.D.ψ, ∃ W₂ ∈ σ₂'.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) ∧
      (∀ g₁ g₂, Q.SplitWhittakerOfTestFunction (Q.SplitTestFunctionOfWhittaker W₁ W₂) g₁ g₂ = W₁ g₁ * W₂ g₂) ∧ SmoothW W₁ ∧ SmoothW W₂ ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Q.SplitTestFunctionOfWhittaker W₁ W₂) B a y ∧ B ≤ C ∧ (a : ℝ) ≤ C ∧ (∀ r, y r ≤ C) ∧
        ∀ r, 2 * r < m + 1 → CornerLoc (Q.SplitTestFunctionOfWhittaker W₁ W₂) r ⌈C⌉₊

def AdelicBoundsOfSplitLocalBounds : Prop := AdelicConjugationCompatible → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (n : ℕ)
  (v : (places k).V) (h : (places k).split v) (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
  (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds Φ B a y → LocalFactorBounds n g (fun s => Φ (cpt (g.Qs v h).w s).val) v B a y ∧
    (∀ r b, CornerLoc Φ r b → CornerInv n g (fun s => Φ (cpt (g.Qs v h).w s).val) v r b) ∧
    ∀ (C : ℝ) (e : ℕ), (∀ s, Φ s ≠ 0 → ∃ z : (g.Qs v h).x.Kˣ, ∀ a b : Fin (2 * n + 1),
        ‖((z : (g.Qs v h).x.K) • s) a b‖ ≤ ((g.Qs v h).x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
        ‖((z : (g.Qs v h).x.K)⁻¹ • s⁻¹) a b‖ ≤ ((g.Qs v h).x.q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val))) →
      ∀ s, g.InAdelicSymmetricSpace s → Φ (cpt (g.Qs v h).w s).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        (∀ w ∉ above v, z.val.2 w = 1) ∧ z.val.1 = 1 ∧ ∀ w ∈ above v, ∀ a b : Fin (2 * n + 1),
          ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤ (((places k).q v : ℕ) : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val))
end locS


section locO
def hkLoc {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k) (h : GL (Fin N) (w.adicCompletion k))
    (F : GL (Fin N) (w.adicCompletion k) → ℂ) (x : GL (Fin N) (w.adicCompletion k)) : ℂ :=
  ∑ᶠ (h' : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)
    (_ : h' ∈ MulAction.orbit (RamanujanSelberg.KO w N) (h : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)), F (x * Quotient.out h')

def hkS {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k) (p : Bool × GL (Fin N) (w.adicCompletion k))
    (F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ)
    (x : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)) : ℂ :=
  if p.1 then hkLoc w p.2 (fun y => F (x.1, y)) x.2 else hkLoc w p.2 (fun y => F (y, x.2)) x.1

def xLoc (n : ℕ) (sp : Prop) (ζ : Circle) (p : Bool × ℕ+) (y : grp n sp) : ℂ :=
  ((if sp then (if p.1 then (starRingEnd ℂ) ((((ζ : ℂ) • y.val.val) ^ (p.2 : ℕ)).trace)
      else (((ζ : ℂ) • y.val.val) ^ (p.2 : ℕ)).trace)
    else (y.val.val ^ (p.2 : ℕ)).trace) - (if ¬ sp ∧ Odd (p.2 : ℕ) then 1 else 0)) / (Real.sqrt (p.2 : ℕ) : ℂ)
def locMono (n : ℕ) (sp : Prop) (ζ : Circle) (ν : (Bool × ℕ+) →₀ ℕ) (y : grp n sp) : ℂ :=
  ν.prod fun p e => xLoc n sp ζ p y ^ e
def locLen (q : ℕ) (ν : (Bool × ℕ+) →₀ ℕ) : ℕ := ν.prod fun p e => (q ^ (p.2 : ℕ)) ^ e
def symMono {N : ℕ} (sp : Prop) (a₁ a₂ : Fin N → ℂ) (ν : (Bool × ℕ+) →₀ ℕ) : ℂ :=
  ν.prod fun p e => ((∑ b, (if p.1 then a₂ else a₁) b ^ (p.2 : ℕ) - (if ¬ sp ∧ Odd (p.2 : ℕ) then 1 else 0)) /
    (Real.sqrt (p.2 : ℕ) : ℂ)) ^ e

def SphericalTranslateSplitOutsideS : Prop := LocalWhittakerBounds₂ → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ∀ n : ℕ, 1 ≤ n → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G),
  IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (sp : Prop), sp → ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ →
  hμ.IsMulLeftInvariant →
  ∃ (C : ℝ) (t₁ : GL (Fin (2 * n + 1)) Q.x.K), t₁.val.IsDiag ∧ (SplitAdditiveCharactersUnramified G Q → C = 1 ∧ t₁ = 1) ∧ ∀ ζ : Circle,
  ∃ (c : ℂ) (Φ : ((Bool × ℕ+) →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ), c ≠ 0 ∧ (SplitAdditiveCharactersUnramified G Q → c = 1) ∧
    (∀ s, Φ 0 s = c * if ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K) • ((t₁⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * s * t₁.val)) 0
      then 1 else 0) ∧ ∀ ν,
      (∃ (ω : _) (E : SplitWhittakerFamily Q (2 * n) (Φ ν)), Q.Test ω (Φ ν) ∧ IsUniformSplitFamily E ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
        ∃ p : E.Ω → grp n sp, Measurable p ∧ E.μ.map p = hμ ∧ ∀ o, E.f o = locMono n sp ζ ν (p o) ∧
          IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((ζ : ℂ) • (p o).val.val) ^ m).trace) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (Φ ν) B a y ∧ B ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧
        (Q.x.q : ℝ) ^ a ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧ ∀ r, y r ≤ C * locLen Q.x.q ν) ∧
      (SplitAdditiveCharactersUnramified G Q → ν = 0 → ∀ s, IsPrincipalCongruent s 0 → Φ ν s = 1) ∧
      (∀ r ≤ n, CornerLoc (Φ 0) r (if SplitAdditiveCharactersUnramified G Q then 0 else ⌈C⌉₊)) ∧
      (∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) Q.x.K), x₁ ∈ RamanujanSelberg.KO Q.w _ → x₂ ∈ RamanujanSelberg.KO Q.w _ →
        Φ 0 ((t₁ * x₁ * t₁⁻¹).val⁻¹ * s * (t₁ * x₂ * t₁⁻¹).val) = Φ 0 s) ∧
      ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
        (∀ a₁ a₂ : Fin (2 * n + 1) → ℂ, (∀ b, a₁ b ≠ 0) → (∀ b, a₂ b ≠ 0) →
          ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ Q.w (if p.1 then a₂ else a₁) p.2).prod = symMono sp a₁ a₂ ν) ∧
        ∀ s, Φ ν s = ∑ j, c j * (l j).foldr (fun p F => hkS Q.w p F)
          (fun x => Φ 0 ((x.1 * t₁⁻¹).val⁻¹ * s * (x.2 * t₁⁻¹).val)) (t₁, t₁)

def InertLocalBounds {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
    {N : ℕ} (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (B : ℝ) (a : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ s, ‖Φ s‖ ≤ B) ∧ (∀ s g, IsPrincipalCongruent g a → Φ (Q.act s g) = Φ s) ∧
  (∀ s, Φ s ≠ 0 → Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ (Q.x.q : ℝ) ^ a) ∧
  ∀ s, Φ s ≠ 0 → ∀ (r : ℕ) (h : r ≤ N), 1 ≤ r → 2 * r < N → ‖ArtinGalois.KA.lowMinor s r h‖ ≤ y r

def SphericalTranslateInertOutsideS : Prop := LocalWhittakerBounds₂ → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ n : ℕ, 1 ≤ n → ∃ O : ℕ,
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k) (Q : QL G),
  IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ (sp : Prop), ¬ sp → ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ →
  hμ.IsMulLeftInvariant →
  ∃ (C : ℝ) (t : GL (Fin (2 * n + 1)) Q.x.K) (c : ℂ)
    (Φ : ((Bool × ℕ+) →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ),
    t.val.IsDiag ∧ (∀ i j, Q.σ (t.val i j) = t.val i j) ∧ c ≠ 0 ∧ (Unr G Q → C = 1 ∧ t = 1 ∧ c = 1) ∧
    (∀ s, Q.InLocalSymmetricSpace s → Φ 0 s = c * if IsPrincipalCongruent (Q.act s t.val) 0 then 1 else 0) ∧ ∀ ν, (∀ p ∈ ν.support, p.1 = false) →
      (∃ (ω : _) (E : ArtinGalois.EllipticWhittakerLocal.Fam Q (2 * n) (Φ ν)), Q.Test ω (Φ ν) ∧ IsUniformInertFamily E ∧
        ∃ p : E.Ω → grp n sp, Measurable p ∧ E.μ.map p = hμ ∧ ∀ o, E.f o = locMono n sp 1 ν (p o) ∧
          IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), InertLocalBounds Q (Φ ν) B a y ∧ B ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧
        (Q.x.q : ℝ) ^ a ≤ C * (locLen Q.x.q ν : ℝ) ^ O ∧ ∀ r, y r ≤ C * locLen Q.x.q ν) ∧
      (Unr G Q → ν = 0 → ∀ s, Q.InLocalSymmetricSpace s → IsPrincipalCongruent s 0 → Φ ν s = 1) ∧
      (∀ r ≤ n, ∀ s (u : Matrix (Fin r) (Fin r) Q.x.K), IsPrincipalCongruent u (if Unr G Q then 0 else ⌈C⌉₊) →
        Φ 0 (Q.act s (upperLeftBlockEmbed _ u)) = Φ 0 s) ∧
      (∀ s (x : GL (Fin (2 * n + 1)) Q.x.K), x ∈ RamanujanSelberg.KO Q.w _ → Φ 0 (Q.act s (t * x * t⁻¹).val) = Φ 0 s) ∧
      ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
        (∀ a : Fin (2 * n + 1) → ℂ, (∀ b, a b ≠ 0) →
          ∑ j, c j * ((l j).map fun h => sphericalHeckeEigenvalue₂ Q.w a h).prod = symMono sp a a ν) ∧
        ∀ s, Φ ν s = ∑ j, c j * (l j).foldr (fun h F => hkLoc Q.w h F) (fun x => Φ 0 (Q.act s (x * t⁻¹).val)) t

def splitPlaceHeckeOperators {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (w : RamanujanSelberg.Pl k)
    (ι : GL (Fin N) ((conjOf w).adicCompletion k) ≃* GL (Fin N) (w.adicCompletion k))
    (p : Bool × GL (Fin N) (w.adicCompletion k)) : Σ w' : RamanujanSelberg.Pl k, GL (Fin N) (w'.adicCompletion k) :=
  if p.1 then ⟨conjOf w, ι.symm p.2⟩ else ⟨w, p.2⟩

def AdelicOfLocalSplitOutsideS : Prop := AdelicConjugationCompatible → ConjugationOnAdelicComponents → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (n : ℕ)
  (v : (places k).V) (h : (places k).split v),
  ∃ ι : GL (Fin (2 * n + 1)) ((conjOf (g.Qs v h).w).adicCompletion k) ≃* GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k),
    (∀ (a : Fin (2 * n + 1) → ℂ) x, sphericalHeckeEigenvalue₂ (conjOf (g.Qs v h).w) a (ι.symm x) = sphericalHeckeEigenvalue₂ (g.Qs v h).w a x) ∧
    (∀ t₁ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K, t₁.val.IsDiag → ∃ tv : RamanujanSelberg.G k (2 * n + 1),
      (∀ w ∉ above v, cpt w tv = 1) ∧ (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
      cpt (g.Qs v h).w tv = t₁ ∧ ι (cpt (conjOf (g.Qs v h).w) tv) = t₁ ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧
      (t₁ = 1 → ∀ w, cpt w tv = 1)) ∧
    (∀ (t : RamanujanSelberg.G k (2 * n + 1)) (t₁ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K) (c : ℂ)
      (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ),
      cpt (g.Qs v h).w t = t₁ → ι (cpt (conjOf (g.Qs v h).w) t) = t₁ →
      (∀ s, Φ0 s = c * if ∃ z : (g.Qs v h).x.Kˣ,
        IsPrincipalCongruent ((z : (g.Qs v h).x.K) • ((t₁⁻¹ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K).val * s * t₁.val)) 0 then 1 else 0) →
      ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val = c) ∧
        (Φ0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
          cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
          cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
    ∀ (t : RamanujanSelberg.G k (2 * n + 1)) (Φ0 Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ),
      (∀ B a y, SplitLocalBounds Φν B a y → LocalFactorBounds n g (fun s => Φν (cpt (g.Qs v h).w s).val) v B a y) ∧
      (∀ r b, CornerLoc Φ0 r b → CornerInv n g (fun s => Φ0 (cpt (g.Qs v h).w s).val) v r b) ∧
      ((∀ s, IsPrincipalCongruent s 0 → Φν s = 1) → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φν (cpt (g.Qs v h).w s).val = 1) ∧
      ((∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) (g.Qs v h).x.K), x₁ ∈ RamanujanSelberg.KO (g.Qs v h).w _ → x₂ ∈ RamanujanSelberg.KO (g.Qs v h).w _ →
          Φ0 ((cpt (g.Qs v h).w t * x₁ * (cpt (g.Qs v h).w t)⁻¹).val⁻¹ * s *
            (ι (cpt (conjOf (g.Qs v h).w) t) * x₂ * (ι (cpt (conjOf (g.Qs v h).w) t))⁻¹).val) = Φ0 s) →
        ∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
          Φ0 (cpt (g.Qs v h).w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ0 (cpt (g.Qs v h).w s).val) ∧
      ∀ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k))),
        (∀ s, Φν s = ∑ j, c j * (l j).foldr (fun p F => hkS (g.Qs v h).w p F)
          (fun x => Φ0 ((x.1 * (cpt (g.Qs v h).w t)⁻¹).val⁻¹ * s * (x.2 * (ι (cpt (conjOf (g.Qs v h).w) t))⁻¹).val))
          (cpt (g.Qs v h).w t, ι (cpt (conjOf (g.Qs v h).w) t))) →
        ∀ s, g.InAdelicSymmetricSpace s → Φν (cpt (g.Qs v h).w s).val = ∑ j, c j * ((l j).map (splitPlaceHeckeOperators (g.Qs v h).w ι)).foldr
          (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ0 (cpt (g.Qs v h).w (g.act s (x * t⁻¹))).val) t

def AdelicOfLocalInertOutsideS : Prop := AdelicConjugationCompatible → ConjugationOnAdelicComponents → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k) (n : ℕ)
  (v : (places k).V) (h : ¬ (places k).split v),
  (∀ t₁ : GL (Fin (2 * n + 1)) (g.Qi v h).x.K, t₁.val.IsDiag → (∀ i j, (g.Qi v h).σ (t₁.val i j) = t₁.val i j) →
    ∃ tv : RamanujanSelberg.G k (2 * n + 1), (∀ w ∉ above v, cpt w tv = 1) ∧ (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
      cpt (g.Qi v h).w tv = t₁ ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧ (t₁ = 1 → ∀ w, cpt w tv = 1)) ∧
  (∀ (t : RamanujanSelberg.G k (2 * n + 1)) (t₁ : GL (Fin (2 * n + 1)) (g.Qi v h).x.K) (c : ℂ)
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ), cpt (g.Qi v h).w t = t₁ →
    (∀ s, (g.Qi v h).InLocalSymmetricSpace s → Φ0 s = c * if IsPrincipalCongruent ((g.Qi v h).act s t₁.val) 0 then 1 else 0) →
    ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ0 (cpt (g.Qi v h).w (g.act s t⁻¹)).val = c) ∧
      (Φ0 (cpt (g.Qi v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
        cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
  ∀ (t : RamanujanSelberg.G k (2 * n + 1)) (Φ0 Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
    (∀ B a y, InertLocalBounds (g.Qi v h) Φν B a y → LocalFactorBounds n g (fun s => Φν (cpt (g.Qi v h).w s).val) v B a y) ∧
    (∀ r b, (∀ s (u : Matrix (Fin r) (Fin r) (g.Qi v h).x.K), IsPrincipalCongruent u b → Φ0 ((g.Qi v h).act s (upperLeftBlockEmbed _ u)) = Φ0 s) →
      CornerInv n g (fun s => Φ0 (cpt (g.Qi v h).w s).val) v r b) ∧
    ((∀ s, (g.Qi v h).InLocalSymmetricSpace s → IsPrincipalCongruent s 0 → Φν s = 1) → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      Φν (cpt (g.Qi v h).w s).val = 1) ∧
    ((∀ s (x : GL (Fin (2 * n + 1)) (g.Qi v h).x.K), x ∈ RamanujanSelberg.KO (g.Qi v h).w _ →
        Φ0 ((g.Qi v h).act s (cpt (g.Qi v h).w t * x * (cpt (g.Qi v h).w t)⁻¹).val) = Φ0 s) →
      ∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
        Φ0 (cpt (g.Qi v h).w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ0 (cpt (g.Qi v h).w s).val) ∧
    ∀ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (GL (Fin (2 * n + 1)) ((g.Qi v h).w.adicCompletion k))),
      (∀ s, Φν s = ∑ j, c j * (l j).foldr (fun x F => hkLoc (g.Qi v h).w x F)
        (fun x => Φ0 ((g.Qi v h).act s (x * (cpt (g.Qi v h).w t)⁻¹).val)) (cpt (g.Qi v h).w t)) →
      ∀ s, g.InAdelicSymmetricSpace s → Φν (cpt (g.Qi v h).w s).val = ∑ j, c j * ((l j).map fun x => (⟨(g.Qi v h).w, x⟩ : Σ w' : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w'.adicCompletion k))).foldr
        (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ0 (cpt (g.Qi v h).w (g.act s (x * t⁻¹))).val) t

def PsiUnrP : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (g : GlobalChoices k),
  {v : (places k).V | (∃ h : (places k).split v, ¬ SplitAdditiveCharactersUnramified g.G (g.Qs v h)) ∨
    (∃ h : ¬ (places k).split v, ¬ Unr g.G (g.Qi v h))}.Finite

def ExistsAdelicMatrixWithComponents : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))),
  (l.map Sigma.fst).Nodup → ∃ t : RamanujanSelberg.G k N, (∀ p ∈ l, cpt p.1 t = p.2) ∧ (∀ w, w ∉ l.map Sigma.fst → cpt w t = 1) ∧
    ∀ a b, (t.val a b).1 = if a = b then 1 else 0

def HaarGrpP : Prop := ∀ (n : ℕ) (sp : Prop), ∃ μ : Measure (grp n sp), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant

def LocalHypothesesOutsideS : Prop := In ∧ Tree ∧ SatakeG ∧ LocalWhittakerBounds₂ ∧ ArtinGalois.EllipticPrimeRank.E1 ∧ AsaiContinuation ∧ ArtinGalois.BaseChangeLemmaOfInputs.WeylSU ∧ ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic ∧ ArtinGalois.PW.MemShape ∧
  ArtinGalois.BaseChangeIntermediate.NearPar ∧ ArtinGalois.LocalGlobalCompatibilityInputs.One ∧ ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc

def LocOSplitAP : Prop := LocalHypothesesOutsideS → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ O : ℕ,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ v (h : (places k).split v), v ∉ (W0 T Tw n gc).S →
  ∃ (C : ℝ) (tv : RamanujanSelberg.G k (2 * n + 1)), (∀ w ∉ above v, cpt w tv = 1) ∧ (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
    (SplitAdditiveCharactersUnramified g.G (g.Qs v h) → C = 1 ∧ ∀ w, cpt w tv = 1) ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧
    ∀ i, ∃ Φ : ((places k).P →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (SplitAdditiveCharactersUnramified g.G (g.Qs v h) → c = 1) ∧ ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ 0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val = c) ∧
          (Φ 0 (cpt (g.Qs v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
            cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
            cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
      ∀ μ, IsSupportedOffS T Tw n gc μ →
      ClS T Tw n gc g i v h (fOf T Tw n gc i μ v) (Φ μ) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (fun s => Φ μ (cpt (g.Qs v h).w s).val) v B a y ∧
        B ≤ C * (lenAt μ v : ℝ) ^ O ∧ ((places k).q v : ℝ) ^ a ≤ C * (lenAt μ v : ℝ) ^ O ∧ ∀ r, y r ≤ C * lenAt μ v) ∧
      (SplitAdditiveCharactersUnramified g.G (g.Qs v h) → lenAt μ v = 1 → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ μ (cpt (g.Qs v h).w s).val = 1) ∧
      (lenAt μ v = 1 → Φ μ = Φ 0) ∧
      (∀ r ≤ n, CornerInv n g (fun s => Φ 0 (cpt (g.Qs v h).w s).val) v r (if SplitAdditiveCharactersUnramified g.G (g.Qs v h) then 0 else ⌈C⌉₊)) ∧
      ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
          Φ 0 (cpt (g.Qs v h).w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ 0 (cpt (g.Qs v h).w s).val) ∧
        ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
          (∀ j, ∀ p ∈ l j, p.1 ∈ above v) ∧
          (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) →
            ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
              ∏ p ∈ μ.support.filter (fun p => pl p = v), ((∑ b, a (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ)) ^ μ p) ∧
          ∀ s, g.InAdelicSymmetricSpace s → Φ μ (cpt (g.Qs v h).w s).val =
            ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ 0 (cpt (g.Qs v h).w (g.act s (x * t⁻¹))).val) t

def LocOInertAP : Prop := LocalHypothesesOutsideS → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ O : ℕ,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ v (h : ¬ (places k).split v),
  ∃ (C : ℝ) (tv : RamanujanSelberg.G k (2 * n + 1)), (∀ w ∉ above v, cpt w tv = 1) ∧ (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
    (Unr g.G (g.Qi v h) → C = 1 ∧ ∀ w, cpt w tv = 1) ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧
    ∀ i, ∃ Φ : ((places k).P →₀ ℕ) → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (Unr g.G (g.Qi v h) → c = 1) ∧ ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ 0 (cpt (g.Qi v h).w (g.act s t⁻¹)).val = c) ∧
          (Φ 0 (cpt (g.Qi v h).w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
            cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
            cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)) ∧
      ∀ μ, IsSupportedOffS T Tw n gc μ →
      ClI T Tw n gc g v h (fOf T Tw n gc i μ v) (Φ μ) ∧
      (∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (fun s => Φ μ (cpt (g.Qi v h).w s).val) v B a y ∧
        B ≤ C * (lenAt μ v : ℝ) ^ O ∧ ((places k).q v : ℝ) ^ a ≤ C * (lenAt μ v : ℝ) ^ O ∧ ∀ r, y r ≤ C * lenAt μ v) ∧
      (Unr g.G (g.Qi v h) → lenAt μ v = 1 → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ μ (cpt (g.Qi v h).w s).val = 1) ∧
      (lenAt μ v = 1 → Φ μ = Φ 0) ∧
      (∀ r ≤ n, CornerInv n g (fun s => Φ 0 (cpt (g.Qi v h).w s).val) v r (if Unr g.G (g.Qi v h) then 0 else ⌈C⌉₊)) ∧
      ∀ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ above v, cpt w t = cpt w tv) →
        (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
          Φ 0 (cpt (g.Qi v h).w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ 0 (cpt (g.Qi v h).w s).val) ∧
        ∃ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))),
          (∀ j, ∀ p ∈ l j, p.1 ∈ above v) ∧
          (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) →
            ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
              ∏ p ∈ μ.support.filter (fun p => pl p = v), ((∑ b, a (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ)) ^ μ p) ∧
          ∀ s, g.InAdelicSymmetricSpace s → Φ μ (cpt (g.Qi v h).w s).val =
            ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ 0 (cpt (g.Qi v h).w (g.act s (x * t⁻¹))).val) t
end locO

def AdelicConjugationCompatibleOfStandard : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → AdelicConjugationCompatible

def LocalFactorsAtSplitPlaces : Prop := In → Tree → LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc →
  ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → (ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ArtinGalois.EllipticWhittakerLocal.DeepTestFunctionWindowSize (F := F) (k := k)) → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n →
  ∃ O₀ : ℕ, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∃ Lf : LocFam Tw n g, LocalFamilyAtSplitPlaces T Tw n gc g O₀ Lf

def LocalFactorsOffSplitPlaces : Prop := In → Tree → SatakeG → LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → AsaiContinuation → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic →
  ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n →
  ∃ O₀ : ℕ, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∃ Lf : LocFam Tw n g, LocalFamilyOffSplitPlaces T Tw n gc g O₀ Lf

def IsGoodLocalFamily (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (O₁ O₂ : ℕ)
    (Lf : LocFam Tw n g) : Prop := LocalFamilyAtSplitPlaces T Tw n gc g O₁ Lf ∧ LocalFamilyOffSplitPlaces T Tw n gc g O₂ Lf

def GPureP : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n (O₁ O₂ : ℕ) (Tw : Tower2 k) (Lf : LocFam Tw n g),
  1 ≤ n → Tw.N = 2 * n + 1 → IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf → ∀ i μ, IsSupportedOffS T Tw n gc μ →
    ∃ f, (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧ (∀ᶠ v in Filter.cofinite, f v = 1) ∧
      ArtinGalois.AutomorphicHeckeAnalysis.L8.IsUniformPureDatum T Tw n gc g i f (Lf.Φf i μ) (Lf.Φs i μ) (Lf.Φi i μ)

def GSizeP : Prop := AdelicConjugationCompatible → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n (O₁ O₂ : ℕ), 1 ≤ n → ∃ O : ℝ,
  ∀ (Tw : Tower2 k) (Lf : LocFam Tw n g), Tw.N = 2 * n + 1 → IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf →
    ∃ C : ℝ, ∀ i μ, IsSupportedOffS T Tw n gc μ → ∃ Lv : ℕ, (Lv : ℝ) ≤ C * (Tw.X i.1 * len μ) ^ O ∧
      Size g (Lf.Φf i μ) (C * (Tw.X i.1 * len μ) ^ O) Lv fun r => C * len μ * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))

def ProductLevelOnCorner : Prop := AdelicConjugationCompatible → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n (O₁ O₂ : ℕ) (Tw : Tower2 k) (Lf : LocFam Tw n g),
  1 ≤ n → Tw.N = 2 * n + 1 → IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf →
  ∀ R : ℕ, ∃ C : ℝ, ∀ i, ∀ r ≤ R, r ≤ n → ∃ Lv : ℕ, 0 < Lv ∧ (Lv : ℝ) ≤ C * Tw.T i.1 ^ (Module.finrank ℚ k * r) ∧
    ∀ s (u : RamanujanSelberg.G k r), g.InAdelicSymmetricSpace s → (∀ i j, (u.val i j).1 = if i = j then 1 else 0) →
    (∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (Lv : v.adicCompletion k)) →
    Lf.Φf i 0 (g.act s (GlobalChoices.un (of fun a b => if h : a.val < r ∧ b.val < r then u.val ⟨a, h.1⟩ ⟨b, h.2⟩ else if a = b then 1 else 0))) =
      Lf.Φf i 0 s

def ProductOfLocalHeckeIdentities : Prop := AdelicConjugationCompatible → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n (O₁ O₂ : ℕ) (Tw : Tower2 k) (Lf : LocFam Tw n g),
  1 ≤ n → Tw.N = 2 * n + 1 → IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf →
  ∃ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ Tw.S, cpt w t = 1) ∧ (∀ a b, (t.val a b).1 = if a = b then 1 else 0) ∧ ∀ i,
    (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∉ Tw.S, ∀ x ∈ RamanujanSelberg.KO w _, Lf.Φf i 0 (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹)) = Lf.Φf i 0 s) ∧
    ∀ μ, IsSupportedOffS T Tw n gc μ → ∃ (J : ℕ) (c : Fin J → ℂ)
      (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))), (∀ j, ∀ p ∈ l j, p.1 ∉ Tw.S) ∧
      (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) → ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
        mono (fun p => (∑ b, a (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ)) μ) ∧
      ∀ s, g.InAdelicSymmetricSpace s → Lf.Φf i μ s =
        ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Lf.Φf i 0 (g.act s (x * t⁻¹))) t


def localWhittakerValue {Tw : Tower2 k} {n : ℕ} {g : GlobalChoices k} (Lf : LocFam Tw n g) (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) : ℂ :=
  if h : (places k).split v then (g.Qs v h).SplitWhittakerOfTestFunction (Lf.Φs i 0 v h) 1 1 else (g.Qi v h).InertWhittakerOfTestFunction (Lf.Φi i 0 v h) 1

def GFactP : Prop := AdelicConjugationCompatible → ConjugationOnAdelicComponents → ComplexPlaceCharacterProperties → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n (O₁ O₂ : ℕ) (Tw : Tower2 k)
  (Lf : LocFam Tw n g) (κ : ℕ) (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), 1 ≤ n → Tw.N = 2 * n + 1 → IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf →
  Arch Tw.l κ Φa → IsNormalisedArchimedeanProduct g Φa → ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ i, g.H (2 * n + 1) 0 (Φa * Lf.Φf i 0) ab 1 = c₀ * ∏ᶠ v, localWhittakerValue Lf i v

def GNormP : Prop := AdelicConjugationCompatible → ComplexPlaceCharacterProperties → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n (O₁ O₂ : ℕ) (Tw : Tower2 k)
  (Lf : LocFam Tw n g) (κ : ℕ) (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), 1 ≤ n → Tw.N = 2 * n + 1 → IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf →
  Arch Tw.l κ Φa → IsNormalisedArchimedeanProduct g Φa → ∃ c : ℂ, ∀ i, g.H (2 * n + 1) 0 ((c • Φa) * Lf.Φf i 0) ab 1 = 1

def SphericalTranslateSplitClaim : Prop := SphericalTranslateSplitOutsideS
def SphericalTranslateInertClaim : Prop := SphericalTranslateInertOutsideS
def XLocTestSdP : Prop := LocTestSdP
def TestFunctionUnramifiedTwistsClaim : Prop := TestFunctionUnramifiedTwists
def FamilyComponentsAtSplitPlacesClaim : Prop := FamilyComponentsAtSplitPlaces
def GlobalFactorisationClaim : Prop := GFactP
end ArtinGalois.AutomorphicHeckeAnalysis.Sx
