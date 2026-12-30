import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.Statements.CMFields.Halving
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
section defs
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
def jR (n : ℕ) (wI : RP F ≃ CP L) : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n := MonoidHom.prod 1 (MonoidHom.pi fun x =>
  (GeneralLinearGroup.map Complex.ofRealHom).comp ((Pi.evalMonoidHom _ (wI.symm x)).comp (MonoidHom.fst _ _)))
def θR (L : Type) [Field L] [NumberField L] (n : ℕ) : ArchimedeanGL₄ L n →* ArchimedeanGL₄ L n := MonoidHom.prod (MonoidHom.fst _ _)
  (MonoidHom.pi fun x => (GeneralLinearGroup.map (starRingEnd ℂ)).comp ((Pi.evalMonoidHom _ x).comp (MonoidHom.snd _ _)))
def IsRegularSemisimpleAtRealPlaces {n : ℕ} (g : ArchimedeanGL₄ F n) : Prop := ∀ w, (g.1 w).val.charpoly.Separable
abbrev CMLocalGLProduct (n : ℕ) (T : Finset (Pl F)) : Type := ∀ u : T, GLv (Fin n) u.1
structure CMBaseChangeDatum (σ : L ≃ₐ[F] L) (m n : ℕ) (T N : Finset (Pl F)) (wI : RP F ≃ CP L) where
  SL : Finset (Pl L)
  w : N → Pl L
  le : ∀ u : N, LocalCyclicExtension u.1 (w u) (m + 1)
  wT : T → Fin (m + 1) → Pl L
  ιT : ∀ u k, Fv F u.1 ≃+* Fv L (wT u k)
  eF : GA F (Fin n) ≃ₜ* (CMLocalGLProduct n T × ∀ u : N, GLv (Fin n) u.1) × (FiniteAdelicGLAwayFrom₂ n (T ∪ N) × ArchimedeanGL₄ F n)
  eL : GA L (Fin n) ≃ₜ* ((Fin (m + 1) → CMLocalGLProduct n T) × ∀ u : N, GLv (Fin n) (w u)) × (FiniteAdelicGLAwayFrom₂ n SL × ArchimedeanGL₄ L n)
  jS : FiniteAdelicGLAwayFrom₂ n (T ∪ N) →* FiniteAdelicGLAwayFrom₂ n SL
  θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL
  SL_iff : ∀ (u : Pl F) (x : Pl L) (ι : Fv F u →+* Fv L x), IsExt ι → (x ∈ SL ↔ u ∈ T ∪ N)
  le_ext : ∀ u, IsExt (le u).ι
  w_uniq : ∀ (u : N) (x : Pl L) (ι : Fv F u.1 →+* Fv L x), IsExt ι → x = w u
  ιT_ext : ∀ u k, IsExt (ιT u k).toRingHom ∧ (∀ a, ‖ιT u k a‖ = ‖a‖) ∧ SymplecticTransfer.qv (wT u k) = SymplecticTransfer.qv u.1
  wT_all : ∀ (u : T) (x : Pl L) (ι : Fv F u.1 →+* Fv L x), IsExt ι → ∃! k, x = wT u k
  F_inf : ∀ g, (eF g).2.2 = g.1
  F_T : ∀ g u, (eF g).1.1 u = cp u.1 g.2
  F_N : ∀ g u, (eF g).1.2 u = cp u.1 g.2
  F_S : ∀ g, ∀ u ∉ T ∪ N, cp u (eF g).2.1.1 = cp u g.2
  L_inf : ∀ x, (eL x).2.2 = x.1
  L_T : ∀ x u k, cp (wT u k) x.2 = GeneralLinearGroup.map (ιT u k).toRingHom ((eL x).1.1 k u)
  L_N : ∀ x u, (eL x).1.2 u = cp (w u) x.2
  L_S : ∀ x, ∀ y ∉ SL, cp y (eL x).2.1.1 = cp y x.2
  j_S : ∀ g (u : Pl F) (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → cp y (jS g).1 = GeneralLinearGroup.map ι (cp u g.1)
  θ_S : ∀ g : FiniteAdelicGLAwayFrom₂ n SL, ((1, (θS g).1) : GA L (Fin n)) = AutomorphicRepresentationsGL.cjE σ.toRingEquiv (1, g.1)
  cj : ∀ x, eL (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) = ((fun k => (eL x).1.1 (k + 1), fun u => (le u).θ n ((eL x).1.2 u)),
    (θS (eL x).2.1, θR L n x.1))
  rat : ∀ γ : GL (Fin n) F, eL (rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ)) =
    ((fun _ => (eF (rationalToAdelicGL₄ F _ γ)).1.1, fun u => (le u).j n ((eF (rationalToAdelicGL₄ F _ γ)).1.2 u)),
      (jS (eF (rationalToAdelicGL₄ F _ γ)).2.1, jR n wI (rationalToAdelicGL₄ F _ γ).1))
  cen : ∀ t, eL (scA (aI t)) = (1, (1, jR n wI (scA (aI t) : GA F (Fin n)).1))
def IsInfinitePlaceMatching (wI : RP F ≃ CP L) : Prop := ∀ p (a : F), AutomorphicRepresentationsGL.coE (wI p) (algebraMap F L a) = AutomorphicRepresentationsGL.reE p a
variable {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
abbrev cmPlacesAbove (b : CMBaseChangeDatum σ m n T N wI) : (Fin (m + 1) × T) ⊕ N → Pl L := Sum.elim (fun p => b.wT p.2 p.1) b.w
def fL (b : CMBaseChangeDatum σ m n T N wI) (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : T) (t : SimpleSupercuspidalType v.1 n) (κ : Fin (m + 1) → ℤ)
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) : ∀ i, GLv (Fin n) (cmPlacesAbove b i) → ℂ
  | .inl p => pf (b.ιT p.2 p.1) (fT U v t (κ p.1) p.2)
  | .inr u => φ u
def cmSplitFactorEmbedding (b : CMBaseChangeDatum σ m n T N wI) (k : Fin (m + 1)) : CMLocalGLProduct n T →* GA L (Fin n) := b.eL.symm.toMulEquiv.toMonoidHom.comp
  ((MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => CMLocalGLProduct n T) k)))
def j0 (b : CMBaseChangeDatum σ m n T N wI) : CMLocalGLProduct n T →* GA F (Fin n) := b.eF.symm.toMulEquiv.toMonoidHom.comp
  ((MonoidHom.inl _ _).comp (MonoidHom.inl _ _))
def kv (n : ℕ) (u : Pl F) : ℝ := (mv n u).real (SymplecticTransfer.IntegralGLSubgroup u (Fin n))
def kS {S : Finset (Pl F)} (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) : ℝ := μ.real {g | one S g = 1}
end defs
def ForallCMExtensions₃ (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (L ≃ₐ[F] L) → ℕ → ℕ → (RP F ≃ CP L) → Prop) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsTotallyComplex L] [Algebra F L]
  [IsGalois F L] (σ : L ≃ₐ[F] L) (m n : ℕ) (wI : RP F ≃ CP L), m = 1 → Module.finrank F L = m + 1 → orderOf σ = m + 1 →
  0 < n → IsInfinitePlaceMatching wI → P F L σ m n wI
def ExistsInfinitePlaceMatching : Prop := ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsTotallyComplex L]
  [Algebra F L], Module.finrank F L = 2 → ∃ wI : RP F ≃ CP L, IsInfinitePlaceMatching wI
def LF : Prop := ForallCMExtensions₃ fun F L _ _ _ _ _ σ m n wI => (∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) ∧
  (∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u') ∧
  (∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι') ∧
  (∀ᶠ u : Pl F in cofinite, Unram L u) ∧
  (∀ (x : Pl L) (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι → Unram L u →
    SymplecticTransfer.qv x = if Splits L u then SymplecticTransfer.qv u else SymplecticTransfer.qv u ^ (m + 1)) ∧
  ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (CMBaseChangeDatum σ m n T N wI)
def CMUnitFundamentalLemma : Prop := ForallCMExtensions₃ fun F L _ _ _ _ _ σ m n wI => ∀ (T N : Finset (Pl F)) (b : CMBaseChangeDatum σ m n T N wI), (∀ u ∉ T ∪ N, Unram L u) →
  TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _) ∧ ∀ (μ : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (μ' : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)), μ.IsHaarMeasure →
    μ'.IsHaarMeasure → 0 < kS μ ∧ 0 < kS μ' ∧
      OrbitalIntegralsMatch b.jS b.θS (m + 1) μ μ' (HasRegularRationalCharpoly _) (kS μ' / kS μ : ℝ) (one b.SL) (one (T ∪ N))
def CMDescentAtOne : Prop := ForallCMExtensions₃ fun F L _ _ _ _ _ _ m n wI => TwistedCentraliserProperties (jR n wI) (θR L n) (m + 1) IsRegularSemisimpleAtRealPlaces ∧
  ∃ U ∈ 𝓝 (1 : ArchimedeanGL₄ F n), ∀ f : ArchimedeanGL₄ F n → ℂ, SmI f → tsupport f ⊆ U →
    ∃ φ : ArchimedeanGL₄ L n → ℂ, SmI φ ∧ OrbitalIntegralsMatch (jR n wI) (θR L n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleAtRealPlaces 1 φ f
def CMGeometricComparison : Prop := ForallCMExtensions₃ fun F L _ _ _ _ _ σ m n wI => ∃ C₀ : ℂ, C₀ ≠ 0 ∧ ∀ (T N : Finset (Pl F)) (b : CMBaseChangeDatum σ m n T N wI),
  (∀ u ∉ T ∪ N, Unram L u) → ∀ (c : ℝ) (μF : Measure (GA F (Fin n))) (μL : Measure (GA L (Fin n))) (DF DL)
    (m₀ : Measure (CMLocalGLProduct n T)) (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u)))
    (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)), 0 < c → m₀.IsHaarMeasure → (∀ u, (mF u).IsHaarMeasure) →
    (∀ u, (mL u).IsHaarMeasure) → sF.IsHaarMeasure → sL.IsHaarMeasure →
    μF.map b.eF = (m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n)) →
    μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n)) →
    IsFundamentalDomain (Gam F n ((m + 1) * c)) DF μF → IsFundamentalDomain (Gam L n c) DL μL →
  ∀ (v : T) (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ)
    (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ) (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ),
    (∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k)) →
    (∀ y : Fin (m + 1) → CMLocalGLProduct n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod v)) →
    (∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u)) →
    SmI A → SmI B → OrbitalIntegralsMatch (jR n wI) (θR L n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleAtRealPlaces 1 A B →
    ∫ x in DL, AutomorphicKernel (Gam L n c) (fun y => (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) *
        (one b.SL (b.eL y).2.1 * A y.1)) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) x ∂μL =
      C₀ * (kS sL / kS sF : ℝ) * (∏ u, a u) * ∫ x in DF, AutomorphicKernel (Gam F n ((m + 1) * c))
        (fun y => cvF m₀ m φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * (one (T ∪ N) (b.eF y).2.1 * B y.1)) x x ∂μF
end UnitaryWhittaker.R
