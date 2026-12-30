import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.EisensteinLocus
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.RankOneClassFieldTheory
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

def Cx.TrOn {H : Type} (C : Cx D c H) (y : bT D c →+* Ql B.p) (h : H) (t : Ql B.p) : Prop :=
  ∃ (x : Fin (C.hdim y D.β) → Fin (rankAtPoint y fun n => C.rk n D.β) → Ql B.p)
    (M : Matrix (Fin (C.hdim y D.β)) (Fin (C.hdim y D.β)) (Ql B.p)), (∀ i, x i ∈ C.GeneralizedEigenvectorsAtPoint y D.β) ∧
    (∀ a : Fin (C.hdim y D.β) → Ql B.p, ∑ i, a i • x i ∈ C.Bc y D.β → a = 0) ∧
    (∀ j, C.hY y h D.β *ᵥ x j - ∑ i, M i j • x i ∈ C.Bc y D.β) ∧ M.trace = t
structure Cx.OperatorEigenvalueHypotheses {H : Type} (C : Cx D c H) : Prop where
  opL : ∀ (n : ℕ) (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), n ≠ 0 → IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f →
    ∀ i (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q i n) → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (Φ : (lf w).W) U,
      e.Over → ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = e.f (D.unif i n) → Blocks r Φ φ U →
      ∃ s : Bool → ℕ → Ql B.p,
        (∀ pl j, j ≤ (if pl then B.b + 1 else B.b) → ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.opL k w pl j D.β) *ᵥ x - s pl j • x ∈
          C.Bc (f.comp (prT D c n)) D.β) ∧
        let α (j : Fin D.N) : Ql B.p := if PlaceLiesAbove w (D.qt i n) then B.iC.symm ((U j).ρ Φ 0 0) else (B.iC.symm ((U j).ρ Φ 0 0))⁻¹
        let q : Ql B.p := (Ideal.absNorm w.asIdeal : ℕ)
        (∑ j ∈ Finset.range (B.b + 2), monomial j ((-1) ^ j * q ^ (((j * (j - 1) / 2 : ℕ) : ℤ) - (j * B.b : ℕ)) * s true j) =
          ∏ j with j.val < B.b + 1, (1 - Polynomial.C (α j) * X)) ∧
        ∑ j ∈ Finset.range (B.b + 1), monomial j ((-1) ^ j * q ^ (j * (j + 1) / 2) * (s false j / s true (B.b + 1))) =
          ∏ j with B.b + 1 ≤ j.val, (1 - Polynomial.C (α j) * X)
  iso : ∀ (χ : Arith D) (y : bT D c →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → LiesOverCharacter χ y → C.OccursInDegree D.β y →
    ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ ∀ w, ¬ D.LiesAbovePlaceSet₂ D.S0 w → ∃ a, S.HasIsobaricSatakeParameters w a ∧ (LimitHeckePolynomial₂ D c fun _ => w).map y = hp B a
  tr : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (B.p : 𝓞 D.K) ∉ w.asIdeal → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (θ : Fin D.N → (lf w).W → ℂ) (Φ : (lf w).W) (m : Fin D.N → ℤ),
    (∀ j u, LocalCorrespondence.LF.deg u = 0 → B.iC.symm (θ j u) ∈ Oof B c.Ep) → LocalCorrespondence.LF.deg Φ = -1 → StrictAnti m →
    ∃ (h : H) (κ : Ql B.p), κ ≠ 0 ∧ ∀ (n : ℕ) (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → IsForm n χ φ →
      EvF n χ φ f → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1), ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsSum U 0 V →
      (∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ j u) →
      C.TrOn (f.comp (prT D c n)) h (κ * (C.hdim (f.comp (prT D c n)) D.β : Ql B.p) *
        ∑ s : Equiv.Perm (Fin D.N) with (∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (s j) u = θ j u),
          ∏ j, B.iC.symm ((U (s j)).ρ Φ 0 0) ^ m j)
def CanHyp : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c), D.SatisfiesStandingConditions → Canon 𝔊 →
  ∃ (H : Type) (C : Cx D c H), 𝔊 = C.loci ∧ C.FamilyComplexHypotheses ∧ C.OperatorEigenvalueHypotheses
def CanonEx : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions → ∃ 𝔊 : Loci D c, Canon 𝔊
structure Up : Prop where
  spec : CanHyp
  ex : CanonEx
  f61 : MatrixComplexFactorLocusClosed
  occurringPointsClosed₂ : OccurringPointsClosed
  f62 : SimplePointLifting
  f63 : SimplePointEtaleOverBase
  f64 : SimplePointIdealCorollary
  f65 : FamilyRecognition
  f71 : FormsAreSimplePoints
  f72 : FiniteOrderPointLemma
  f73 : FiniteOrderSimplePointStructure
  f21 : FamilyThroughBasePointExists
  f22 : NonAbelianFiniteOrderPointTheorem
  f74 : UniqueHidaFamilyThroughForm
def InRat : Prop := ∀ (B : Base) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ), IsAlmostSphericalCuspForm φ →
  (∀ e, ∃ a : Multiset ℤ, a.Nodup ∧ HasEmbeddingParameter e φ (a.map fun x => (2 * x, 0))) → ∀ τ : ℂ ≃+* ℂ, ∃ φ' : RamanujanSelberg.G D.K D.N → ℂ, IsAlmostSphericalCuspForm φ' ∧
    ∀ w a, SatAt w φ a → ∃ a', SatAt w φ' a' ∧ ∀ j, τ (a.esymm j) = a'.esymm j
def InLev : Prop := ∀ (B : Base) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ), IsAlmostSphericalCuspForm φ → D.LevelSupportedAwayFromP → (∀ w, Toral w φ) →
  (HasLevelFixedVector D φ ↔ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1),
    ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → LocalCorrespondence.WD.IsSum U 0 V → ∀ (u : (lf w).W) j,
      (∃ x ∈ D.nn, Valued.v (((ar (lf w) u : (lf w).Kˣ) : (lf w).K) - 1) ≤ Valued.v (baseToCompletion w (x : D.F))) →
      LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = 1)
def InTor : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K), IsAlmostSphericalCuspForm φ → Toral w φ → IsToralAt w φ
structure AutomorphicInputs : Prop where
  bc : CyclicBaseChangeHypothesis
  iso : BaseChangeIsobaricSum
  loc : BaseChangeLocallyExact
  tw : InTw
  smo : StrongMultiplicityOneHypothesis
  hecke : InHecke2
  rat : InRat
  lev : InLev
  tor : InTor
  js : ArtinGalois.CuspidalCohomologyInputs.L1b
  l3a : L3a
  l3b : L3b
  llc : LocalCorrespondence.LLC

def CoefficientRingProperties : Prop := ∀ (B : Base) (c : Coef B),
  (∃ (_ : IsDomain c.O) (_ : IsDiscreteValuationRing c.O), IsAdicComplete (IsLocalRing.maximalIdeal c.O) c.O ∧
    Finite (IsLocalRing.ResidueField c.O) ∧ (∀ o : c.O, IsUnit o ↔ ‖(o : Ql B.p)‖ = 1) ∧
    (∃ (_ : IsDomain c.Br) (_ : IsDiscreteValuationRing c.Br), IsAdicComplete (IsLocalRing.maximalIdeal c.Br) c.Br ∧
      (IsLocalRing.maximalIdeal c.O).map (integersToCompletedUnramified c) = IsLocalRing.maximalIdeal c.Br ∧ ∀ o : c.Br, IsUnit o ↔ ‖o.1‖ = 1) ∧
    ∃ (_ : IsDomain c.WW) (_ : IsDiscreteValuationRing c.WW), IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW ∧
      (IsLocalRing.maximalIdeal c.O).map (oW c) = IsLocalRing.maximalIdeal c.WW ∧
      IsAlgClosed (IsLocalRing.ResidueField c.WW) ∧ ∀ o : c.WW, IsUnit o ↔ ‖o.1‖ = 1) ∧
  ∀ c' : Coef B, c.Ep ≤ c'.Ep → ArtinGalois.Fam.WW (Oof B c.Ep) ≤ ArtinGalois.Fam.WW (Oof B c'.Ep)
def WeightRingProperties : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B),
  (∃ m, Nonempty (WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))) ∧
  (∃ l : bS D c →+* WeightDiamondIwasawaAlgebra D c, Function.Surjective l ∧ ∀ s x, IsLimS D c s x ↔ l s = x) ∧
  (∀ χ : Arith D, (∃! f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, EvSr χ f) ∧ ∀ n, χ.Lev n → (∃! f : LevelWeightDiamondAlgebra D c n →+* Ql B.p, EvS χ n f) ∧
    ∀ (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p) (g : LevelWeightDiamondAlgebra D c n →+* Ql B.p), EvSr χ f → EvS χ n g → ∀ s, g s = f (liftLevelToIwasawa D c s)) ∧
  (∀ (μ : WeightGroup D →* (Ql B.p)ˣ) (δ : Dg D →* (Ql B.p)ˣ), IsOfFinOrder μ → IsOfFinOrder δ →
    ∃ χ : Arith D, χ.μ = μ ∧ χ.δ = δ ∧ (∀ τ, χ.m τ = 0) ∧ ∀ᶠ n in NatHyperfilter₂, χ.Lev n) ∧
  (∀ χ χ' : Arith D, χ.μ = χ'.μ → χ.δ = χ'.δ → χ = χ') ∧
  (∀ b : FiniteOrderDiamondBase D c, ∃! f, b.IsTo f) ∧
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule B.p G] (x : ℕ → ArtinSoluble.Iwasawa c.O G), ∃! y, IsIwasawaUltralimit B.p x y
def FinOrderCharsZariskiDense : Prop := ∀ (B : Base) (c : Coef B) (m : ℕ),
  (∀ h : ArtinSoluble.Iwasawa c.O (Multiplicative (Fin m → ℤ_[B.p])), h ≠ 0 → ∃ e : _ →+* Ql B.p,
    (∀ o : c.O, e (algebraMap c.O _ o) = o) ∧ (∀ g, IsOfFinOrder (e (ArtinSoluble.Iwasawa.of c.O g))) ∧ e h ≠ 0) ∧
  ∀ h : ArtinSoluble.Iwasawa c.WW (Multiplicative (Fin m → ℤ_[B.p])), h ≠ 0 → ∃ e : _ →+* PadicComplexUltrapower B.p,
    (∀ o : c.WW, e (algebraMap c.WW _ o) = o.1) ∧ (∀ g, IsOfFinOrder (e (ArtinSoluble.Iwasawa.of c.WW g))) ∧ e h ≠ 0

def FamilyThroughAnchorTheorems : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), Canon C.loci → C.FamilyComplexHypotheses →
  (∀ χ0 φ0, D.SatisfiesStandingConditions → D.IsGal → Anchor χ0 φ0 → ContainsEigenvalues c χ0 φ0 →
    (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) → ∃ 𝓕 : FamilyThroughAnchor C.loci φ0, 𝓕.χ0 = χ0) ∧
  ∀ φ0 (𝓕 : FamilyThroughAnchor C.loci φ0), IsFamilyThroughForm C 𝓕.χ0 φ0 𝓕.toCmp ∧ NormalisedFamilyProperties C 𝓕.toCmp ∧ 𝓕.toCmp.IsComp C.loci ∧ ContainsEigenvalues c 𝓕.χ0 φ0 ∧ C.Good (𝓕.x0.comp 𝓕.π) ∧
    Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ IsIntegrallyClosed 𝓕.TT ∧ IsLocalRing 𝓕.TT ∧
    (∀ (L : Type) [Field L] (y : 𝓕.A →+* L), C.Good (y.comp 𝓕.π) → ∃! x : 𝓕.TT →+* L, x.comp (algebraMap _ _) = y) ∧
    (∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0) ∧
    (∀ χ x a, 𝓕.Cl χ x → ‖x a‖ ≤ 1 ∧ (𝓕.IsInMaximalIdeal a ↔ ‖x a‖ < 1)) ∧
    (∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) ∧
    (∀ χ x Fs w, 𝓕.Appr χ x Fs → Off D w → ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter₂, SatAt (w n) (Fs n) (a n)) ∧
      PolynomialTendsto (fun n => hp B (a n)) ((𝓕.FamilyHeckePolynomial w).map x)) ∧
    ∀ χ x x', 𝓕.Cl χ x → 𝓕.Cl χ x' → (∀ w, Off D w → (𝓕.FamilyHeckePolynomial w).map x = (𝓕.FamilyHeckePolynomial w).map x') → x = x'
def ApiRec : Prop := AllF fun B D c 𝔊 _ 𝓕 =>
  (∀ (χ : Arith D) (y : bT D c →+* Ql B.p) Fs, IsOfFinOrder χ.μ → LimOf χ y Fs → 𝔊.occ (Ql B.p) y) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] (φ : bT D c →+* R) (σ : WeightDiamondIwasawaAlgebra D c →+* R),
    (∀ s x, IsLimS D c s x → φ (levelwiseAlgebraMap D c s) = σ x) →
    (∀ r : R, r ≠ 0 → ∃ (L : Type) (_ : Field L) (y : R →+* L), y r ≠ 0 ∧ 𝔊.occ L (y.comp φ)) →
    (∃ (L : Type) (_ : Field L) (y : R →+* L), 𝔊.good L (y.comp φ) ∧ RingHom.ker 𝓕.π ≤ RingHom.ker (y.comp φ)) →
    (∃ f : 𝓕.A →+* R, f.comp 𝓕.π = φ) ∧
    ∃ f : 𝓕.TT →+* integralClosure R (FractionRing R), f.comp 𝓕.πT = (algebraMap R _).comp φ

def BaseChangeTowerProperties : Prop := ∀ (B : Base) (K K' : Fld) [NumberField K] [NumberField K'] [IsTotallyComplex K] (n : ℕ), 0 < n →
  Reach K K' → ∀ (φ0 : RamanujanSelberg.G K n → ℂ) (φ0' : RamanujanSelberg.G K' n → ℂ), IsCuspidalBaseChange₃ φ0 φ0' →
  (∀ w' w f a, LiesOverWithResidueDegree w' w f → SatAt w φ0 a → SatAt w' φ0' (a.map (· ^ f))) ∧
  (∀ (h : K ≤ K') (e' : K' →+* ℂ) P, HasEmbeddingParameter (rs h e') φ0 P ↔ HasEmbeddingParameter e' φ0' P) ∧
  (∀ (h : K ≤ K') w' w, PlaceLiesAbove w' w → Toral w φ0 → Toral w' φ0' ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (e : LocalCorrespondence.Ext (lf w) (lf w')) V V',
    EOv h e → ArtinGalois.Aut.HasFiniteLocalParameter r w φ0 V → LocalCorrespondence.WD.IsRes e V V' → ArtinGalois.Aut.HasFiniteLocalParameter r w' φ0' V') ∧
  ∀ Z : Set (RamanujanSelberg.Pl K), Z.Finite → ∃ l : List (RamanujanSelberg.Pl K × MvPolynomial ℕ ℤ),
    (∀ e ∈ l, e.1 ∉ Z ∧ ∃ a, SatAt e.1 φ0 a ∧ MvPolynomial.aeval (fun i => (hp B a).coeff i) e.2 ≠ 0) ∧
    ∀ φ : RamanujanSelberg.G K n → ℂ, IsAlmostSphericalCuspForm φ → (∀ e ∈ l, ∃ a, SatAt e.1 φ a ∧ MvPolynomial.aeval (fun i => (hp B a).coeff i) e.2 ≠ 0) →
      ∃ φ' : RamanujanSelberg.G K' n → ℂ, IsCuspidalBaseChange₃ φ φ'
abbrev Datum.lv (D : Datum B) (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥) : Datum B := { D with nn := nn, hnn := hnn }
def ToralBaseChangeIsForm : Prop := ∀ (B : Base) (D D' : Datum B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D'.SatisfiesStandingConditions →
  ∃ nn hnn, nn ≤ D'.nn ∧ (D'.lv nn hnn).SatisfiesStandingConditions ∧ ∀ᶠ n in NatHyperfilter₂ ⊔ pure 0, ∀ (χ : Arith D) φ (φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
    IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
    ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G D'.K D'.N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
      (∀ g, (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2) ∧
      IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → D'.IsGal → IsInv φ → IsInv ψ)
def HeckeBaseChangeHom : Prop := ∀ (B : Base) (D D' : Datum B) (c : Coef B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' →
  ∃ τ : ∀ n, AbstractLevelHeckeAlgebra D' c n →+* AbstractLevelHeckeAlgebra D c n, ∃ τT : bT D' c →+* bT D c, (∀ t n, (τT t).at n = τ n (t.at n)) ∧
    (∀ s' x', IsLimS D' c s' x' → ∃ s, τT (levelwiseAlgebraMap D' c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s (L.sm c x')) ∧
    ∀ᶠ n in NatHyperfilter₂, (∀ (w' : PlaceOutsideLevel D' n) (w : PlaceOutsideLevel D n) e, LiesOverWithResidueDegree w'.1 w.1 e → PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial D' c n w').map (τ n))) ∧
      ∀ (χ : Arith D) (χ' : Arith D') φ φ' f, χ.Lev n →
        (∀ g, (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2) →
        (∀ (w' : PlaceOutsideLevel D' n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' → ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n))
def FamilyLevelIndependence : Prop := AllF fun _ D c _ φ0 𝓕 => ∀ nn hnn, nn ≤ D.nn → (D.lv nn hnn).SatisfiesStandingConditions → ∀ 𝔊' : Loci (D.lv nn hnn) c, Canon 𝔊' →
  (∃ 𝓕' : FamilyThroughAnchor 𝔊' φ0, ∀ g : WeightGroup D, 𝓕'.χ0.μ g = 𝓕.χ0.μ g) ∧
  ∀ 𝓕' : FamilyThroughAnchor 𝔊' φ0, (∀ g : WeightGroup D, 𝓕'.χ0.μ g = 𝓕.χ0.μ g) → ∀ t : bT D c, 𝓕'.π t = 0 ↔ 𝓕.π t = 0

def TraceRationalFunction : Prop := AllF fun B D _ 𝔊 _ 𝓕 => ∀ m, D.β = m + 1 → ∀ U, Scalar 𝔊 m U → ∃ u v : 𝓕.HeckeRingScalarExtension, v ≠ 0 ∧
  (IsDefinedOverCoefficientRing 𝔊 m U → u ∈ 𝓕.toW.range ∧ v ∈ 𝓕.toW.range) ∧
  ∀ χ x Fs X, 𝓕.Appr χ x Fs → 𝓕.Ext x X → ∃ s t : 𝓕.HeckeRingScalarExtension, X s ≠ 0 ∧ s * u = t * v ∧
    ∀ z : ℕ → ℂ_[B.p], (∀ᶠ n in NatHyperfilter₂, ActsBy 𝔊 m n (U n) χ (Fs n) (z n)) → ArtinSoluble.Ultra.HasLim z (X t / X s)

abbrev Datum.noR (D : Datum B) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) : Datum B :=
  { D with
    K := K1
    nK := ‹NumberField K1›
    hEK := le_sup_left.trans h
    hFK := le_sup_right.trans h
    r := 0
    q := fun i => i.elim0
    hq := fun x => x.1.elim0
    qS := fun i => i.elim0
    qt := fun i => i.elim0
    hqt := fun i => i.elim0
    q_splitsCompletely := fun i => i.elim0
    qnorm := fun i => i.elim0
    unif := fun i => i.elim0
    hunif := fun i => i.elim0
    lg := fun i => i.elim0
    hlg := fun i => i.elim0 }
namespace F0
variable (A : F0 D)
def Ari (η : A.Wax →* (Ql B.p)ˣ) : Prop := (Continuous fun g => (η g : Ql B.p)) ∧
  ∃ (j : WeightGroup D →* A.Wax) (χ : Arith D), A.IsWeightToAxisArtinMap j ∧ χ.μ = η.comp j
def Mid (K1 : Fld) : Prop := A.Rot K1 ∧ K1 ≤ A.TildeCompositumField
def IsCharFieldExtension (K2 : Fld) : Prop := ∀ g, g ∈ Gal K2 ↔ g ∈ Gal D.K ∧ A.ω g = 1
def Pol (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) : (Ql B.p)[X] :=
  (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.charpolyRev
def ExactAE (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ P f a, Lies P w → IsFrob D.K P f → RamanujanSelberg.Sat w φ a → hp B a = A.Pol η f⁻¹
def ContainsFrobeniusValues (η : A.Wax →* (Ql B.p)ˣ) (E : Subfield (Ql B.p)) : Prop := ∀ (P : Ideal Zb) f, P.IsMaximal → (B.p : Zb) ∉ P →
  IsFrob (D.kF ⊔ A.M) P f → (A.psiEta η f⁻¹).val 0 0 ∈ E
end F0
def DescentsExistUnique : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η → ∀ (K1 : Fld) [NumberField K1], A.Mid K1 →
  (∃ φ1, A.IsDescE η K1 φ1) ∧ (∀ φ φ', A.IsDescE η K1 φ → A.IsDescE η K1 φ' → ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') ∧
  (∀ (K2 : Fld) [NumberField K2] φ1 φ2, Reach K1 K2 → A.Mid K2 → A.IsDescE η K1 φ1 → A.IsDescE η K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2) ∧
  ∀ φ1 w P f a, A.IsDescE η K1 φ1 → (B.p : 𝓞 K1) ∉ w.asIdeal → Lies P w → IsFrob K1 P f → SatAt w φ1 a →
    B.iC.symm a.prod = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.det ∧
    hp B (a.map (· ^ (if A.ω f = 1 then 1 else 2))) = A.Pol η (f⁻¹ ^ (if A.ω f = 1 then 1 else 2))
def DescentsToralLevelZero : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) φ1, A.IsDescE η K1 φ1 → (D.noR K1 h.1.1).SatisfiesStandingConditions ∧
    (∀ w, Toral w φ1) ∧ (∀ w, ¬ (D.noR K1 h.1.1).LiesAbovePlaceSet₂ D.P w → UnrAt w φ1) ∧ (η = 1 → ∀ w, UnrAt w φ1) ∧
    ((D.noR K1 h.1.1).IsGal → IsInv (D := D.noR K1 h.1.1) φ1) ∧
    ∀ j (χ : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χ.μ = η.comp j → IsForm 0 χ φ1
def DescentRationality : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η φ E, D.SatisfiesStandingConditions → D.S0p → A.Ari η → A.IsDescE η D.K φ → A.ContainsFrobeniusValues η E →
  ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a → (hp B a).coeff i ∈ E
def CharFieldExtFamilyAxis : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), D.SatisfiesStandingConditions → D.S0p → A.ValIn c →
  ∀ (K2 : Fld) [NumberField K2] (h : D.kF ≤ K2) (φ2 : RamanujanSelberg.G (D.noR K2 h).K (D.noR K2 h).N → ℂ), A.IsCharFieldExtension K2 → A.IsDescE 1 K2 φ2 →
  (∃ χ : Arith (D.noR K2 h), χ.IsOrigin ∧ Anchor χ φ2 ∧ ContainsEigenvalues c χ φ2) ∧
  ∀ (𝔊 : Loci (D.noR K2 h) c) (𝓕 : FamilyThroughAnchor 𝔊 φ2) j (hj : A.IsWeightToAxisArtinMap j), ∃ α : 𝓕.TT →+* A.AxisIwasawaAlgebra c, Function.Injective α ∧
    (∀ s : WeightDiamondIwasawaAlgebra (D.noR K2 h) c, α (@algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕) s) =
      iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst (WeightGroup D) (Dg (D.noR K2 h)))) (hj.1.comp continuous_fst) s) ∧
    ∀ (w : RamanujanSelberg.Pl K2) P f, (B.p : 𝓞 K2) ∉ w.asIdeal → Lies P w → IsFrob K2 P f →
      (𝓕.FamilyHeckePolynomial fun _ => w).map α = (A.InducedAxisMatrix c f⁻¹).charpolyRev
def HeckePolysInterpolate : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), D.SatisfiesStandingConditions → D.S0p →
  ∃ (c : Coef B) (R : Type) (_ : CommRing R) (_ : IsDomain R) (ι : A.AxisIwasawaAlgebra c →+* R) (H : RamanujanSelberg.Pl D.K → R[X]),
    A.ValIn c ∧ Function.Injective ι ∧ ι.Finite ∧
    (∀ w P f, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P f → A.ω f = -1 →
      PowRoots D.N 2 (H w) ((A.InducedAxisMatrix c (f⁻¹ ^ 2)).charpolyRev.map ι) ∧
      (-1) ^ D.N * (H w).coeff D.N = ι (A.InducedAxisMatrix c f⁻¹).det) ∧
    ∀ η e (x : R →+* Ql B.p) φ, A.Ari η → A.EvI η e → x.comp ι = e → A.IsDescE η D.K φ →
      ∀ w a, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a → (H w).map x = hp B a
def InertHeckePolyShape : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), A.ValIn c →
  ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ∀ P f, Lies P w → IsFrob D.K P f → A.ω f = -1 →
    ∃ (c0 : A.AxisIwasawaAlgebra c) (cs : Fin B.b → A.AxisIwasawaAlgebra c), (A.InducedAxisMatrix c f⁻¹).charpolyRev = (1 - C c0 * X) * ∏ i, (1 - C (cs i) * X ^ 2) ∧
      ∀ i, ∃ η e E, A.Ari η ∧ A.EvI η e ∧ A.ContainsFrobeniusValues η E ∧ e (cs i) ≠ 0 ∧ (∀ z ∈ E, z ^ 2 ≠ e (cs i)) ∧ e (cs i) ∈ E ∧
        e (cs i) ≠ e c0 ^ 2 ∧ ∀ k, k ≠ i → e (cs i) ≠ e (cs k)
def DescentMatchAlmostAll : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η φ, D.SatisfiesStandingConditions → D.S0p → IsOfFinOrder η → A.IsDescE η D.K φ →
  A.ExactAE η φ
def DescentLocalParameters : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η φ, D.SatisfiesStandingConditions → D.S0p → IsOfFinOrder η → A.IsDescE η D.K φ → A.ExactAE η φ →
  A.IsPi η φ ∧ IsInv φ
def TwistedFormsAreAnchors : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η φ, D.SatisfiesStandingConditions → D.S0p → IsOfFinOrder η → A.IsPi η φ →
  A.IsDescE η D.K φ ∧ (∀ w P f a, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = A.Pol η f⁻¹) ∧
  ∀ j, A.IsWeightToAxisArtinMap j → ∃ χ : Arith D, χ.μ = η.comp j ∧ Anchor χ φ ∧ ∀ c, A.ValIn c → η = 1 → ContainsEigenvalues c χ φ
def InertPrimeNonzeroTrace : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), A.ValIn c → ∀ (L1 L2 : ℕ → Fld) (l : ℕ), l.Prime →
  IsLimField B.p L2 → (∀ᶠ n in NatHyperfilter₂, D.K ≤ L1 n ∧ ArtinGalois.Data.CycExt l (L1 n) (L2 n) ∧ A.Rot (L2 n)) → ∀ s : Bool,
  ∃ (w : ℕ → RamanujanSelberg.Pl D.K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat) (τ : A.AxisIwasawaAlgebra c), Off D w ∧
    (∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) ∧
    (∀ᶠ n in NatHyperfilter₂, (B.p : Zb) ∉ P n ∧ f n ∈ Gal (L1 n) ∧ f n ∉ Gal (L2 n) ∧ Ine (P n) ≤ Gal (L2 n)) ∧
    IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (f n)⁻¹).trace) τ ∧
    if s then ArtinSoluble.Iwasawa.aug _ _ τ ≠ 0 else τ ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical

def FamilyInductionBase : Prop := AllF fun _ D c _ φ0 𝓕 => ∀ A : F0 D, Seed A c φ0 → ∀ h, SubfieldDescentAt 𝓕 A D.K h le_rfl
def FamilyInductionStep : Prop := AllF fun _ D c _ φ0 𝓕 => ∀ A : F0 D, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
    ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K → SubfieldDescentAt 𝓕 A K2 (h1.trans h12) h2 → SubfieldDescentAt 𝓕 A K1 h1 (h12.trans h2)
end ArtinGalois.Fam
