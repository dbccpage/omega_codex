import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ}
abbrev LocalSectionFamilies (M : Mps ψ n) := ∀ v, ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ
def IsPureSchwartzTensor (Φ : (v : Pf F S0) → SchwartzBruhatSpace n v.1) : Prop := ∀ᶠ v in cofinite, (Φ v).1 = integralVectorIndicator n v.1
def GlobSec (M : Mps ψ n) (P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)) (b0 : ℝ) (sg : ℤ)
    (f : LocalSectionFamilies M) : Prop := (∀ v, HolSec (M v) (P v) b0 sg (f v) ∧ ∀ W ∈ P v, ∀ u, UniT u → ∀ a,
      W (u * a) = (ψ.loc v (supA u.val) : ℂ) * W a) ∧
  ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 sg (f v)
def wF (M : Mps ψ n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (f : LocalSectionFamilies M) (s : ℂ) (h : FiniteAdelicSymplecticGroup F S0 n) : ℂ :=
  ∏ᶠ v, wPhi (M v) (Φ v) (f v s) (spMap (finiteAdeleEval v) h)
def globalProductFunction (t : TestVec σ0) (M : Mps ψ n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (f : LocalSectionFamilies M) (s : ℂ)
    (g : GA F S0 n) : ℂ := semilocalProductFunction (t.wre ψ) (t.wS ψ) g.1 * wF M Φ f s g.2
def wInt (t : TestVec σ0) (M : Mps ψ n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (f : LocalSectionFamilies M) (sg : ℤ) (ς : ℝ)
    (h : ℝ → ℂ) (g : GA F S0 n) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, h τ * globalProductFunction t M Φ f (sg * ς + τ * Complex.I) g
def ιG (S0 : Finset (Pl F)) (γ : Sp n F) : GA F S0 n := (toLocalProductGroup γ, spMap (toFiniteAdelesAway F S0) γ)
def IsRepsN (Rp : Set (Sp n F)) : Prop := ∀ γ, ∃! r, r ∈ Rp ∧ ∃ x ∈ unipotentRadicalSp (wtB n) F, γ = x * r
def poincareSeries (Rp : Set (Sp n F)) (w : GA F S0 n → ℂ) (g : GA F S0 n) : ℂ := ∑' γ : Rp, w (ιG S0 γ.1 * g)
variable (ψ σ0) (m : SymplecticMeasureData F S0 n)
def TestWhittakerDecayContinuity : Prop := (n : ℝ) < κ → ∀ t : TestVec σ0, (∀ w, RealTorusDecayBound (t.wre ψ w) κ) ∧ (∀ v, LocalWhittakerBound (t.wS ψ v)) ∧
  Continuous (semilocalProductFunction (t.wre ψ) (t.wS ψ)) ∧ Integrable t.mR (haarAny (SAdicSymplecticGroup F S0 n)) ∧
  ∀ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∀ g, semilocalProductFunction (t.wre ψ) (t.wS ψ) (x.1 * g) = ψ.N (x.1, 1) * semilocalProductFunction (t.wre ψ) (t.wS ψ) g
def TestOperatorPreservesCusp : Prop := (n : ℝ) < κ → ∀ (t : TestVec σ0) σ, IsCusp m σ → ∀ φ ∈ σ, (∃ C, ∀ g, ‖φ g‖ ≤ C) →
  t.app φ ∈ σ ∧ (t.app φ ≠ 0 → (∀ w, Contains m σ (σ0.re w) (realPlaceEmbeddingSp w)) ∧ ∀ v, Contains m σ (σ0.fin v) (jS v))
def TestWhittakerNonvanishing : Prop := (n : ℝ) < κ → IsGenericAtExceptionalPlaces ψ m σ0 → ∃ t : TestVec σ0, semilocalProductFunction (t.wre ψ) (t.wS ψ) ≠ 0
def StDense : Prop := ∀ σ, IsCusp m σ → ∀ φ ∈ σ, ∀ Ω, IsCompact Ω → ∀ ε : ℝ, 0 < ε → ∃ φ' ∈ σ,
  (∃ C, ∀ g, ‖φ' g‖ ≤ C) ∧ IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ' = φ'} ∧
  eLpNorm (φ - φ') 2 (m.μ.restrict m.D) < ENNReal.ofReal ε ∧ ∀ g ∈ Ω, ‖φ g - φ' g‖ < ε
def KFiniteVectorsSmooth₂ (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop := ∀ (v : Pl F) (σ : URep (Sp n (Fv F v))) u,
  σ.IsKFiniteVector (Kv n v) u ↔ IsOpen {g | σ.ρ g u = u}
def StCount (S0 : Finset (Pl F)) (n : ℕ) : Prop := ∀ Ω : Set (GA F S0 n), IsCompact Ω → ∃ C r : ℝ, ∀ g x,
  {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω}.Finite ∧
  (Set.ncard {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω} : ℝ) ≤ C * (1 + htA g) ^ r
def LocalL1NormBound (M : Mps ψ n) (b0 : ℝ) : Prop := ∀ P sg f Φ ς, (sg = 1 ∨ sg = -1) → b0 + n + 1 < ς →
  GlobSec M P b0 sg f → IsPureSchwartzTensor Φ → ∃ B : Pf F S0 → ℝ, (∀ v, 0 ≤ B v) ∧ (∃ C, ∀ᶠ v in cofinite,
    B v ≤ 1 + C * qv v.1 ^ (-3 / 2 : ℝ)) ∧ ∀ v (s : ℂ), sg * s.re = ς →
    iwasawaLOneNorm n v.1 (wPhi (M v) (Φ v) (f v s)) ≤ ENNReal.ofReal (B v)
def PoincareSeriesUniformBound (M : Mps ψ n) (b0 : ℝ) : Prop := (n : ℝ) < κ → ∀ (t : TestVec σ0) P sg f Φ ς Rp,
  (sg = 1 ∨ sg = -1) → b0 + n + 1 < ς → GlobSec M P b0 sg f → IsPureSchwartzTensor Φ → IsRepsN Rp →
  (∀ g₀, ∃ U ∈ nhds g₀, ∃ K, (∀ τ : ℝ, ∀ g ∈ U, ∀ s : Finset Rp,
      ∑ γ ∈ s, ‖globalProductFunction t M Φ f (sg * ς + τ * Complex.I) (ιG S0 γ.1 * g)‖ ≤ K)) ∧
  ∀ h : ℝ → ℂ, Integrable h →
    (∃ S, TendstoLocallyUniformly (fun (s : Finset Rp) g => ∑ γ ∈ s, ‖wInt t M Φ f sg ς h (ιG S0 γ.1 * g)‖) S atTop) ∧
    poincareSeries Rp (wInt t M Φ f sg ς h) ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D
def StUnfold (M : Mps ψ n) (b0 : ℝ) : Prop := (n : ℝ) < κ → ∃ c : ℝ, 0 < c ∧
  ∀ (t : TestVec σ0) P sg f Φ ς Rp (h : ℝ → ℂ) (φ : GA F S0 n → ℂ), (sg = 1 ∨ sg = -1) → b0 + n + 1 < ς →
  GlobSec M P b0 sg f → IsPureSchwartzTensor Φ → IsRepsN Rp → Integrable h → Continuous φ → (∃ C, ∀ g, ‖φ g‖ ≤ C) →
  (∀ γ ∈ ΓG S0 n, ∀ g, φ (γ * g) = φ g) →
  ∀ (ι : Type) [Fintype ι] (a : ι → ℂ) (W : ι → ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ),
    (∀ i, (∀ v, FSmooth (W i v) ∧ ∃ C, ∀ g, ‖W i v g‖ ≤ C) ∧ (∀ᶠ v in cofinite, IsNormalizedSphericalSp (W i v)) ∧
      (∃ C, ∀ x : FiniteAdelicSymplecticGroup F S0 n, ‖∏ᶠ v, W i v (spMap (finiteAdeleEval v) x)‖ ≤ C) ∧
      ∀ v : Pf F S0, ∀ x ∈ unipotentRadicalSp (wtB n) (Fv F v.1), ∀ g, W i v (x * g) = (ψ.loc v (genericCharacterArg 2⁻¹ x) : ℂ)⁻¹ * W i v g) →
    (∀ x, Wφ ψ m (t.app φ) (1, x) = ∑ i, a i * ∏ᶠ v, W i v (spMap (finiteAdeleEval v) x)) →
    ∫ g in m.D, poincareSeries Rp (wInt t M Φ f sg ς h) g * φ g ∂m.μ = c * ∑ i, a i * ((2 * Real.pi : ℂ)⁻¹ *
      ∫ τ : ℝ, h τ * ∏' v, Zeta (M v) (W i v) (Φ v) (f v (sg * ς + τ * Complex.I)))
def StWBdd : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W, IsPureWhittakerTensorSp 𝒲 W →
  (∀ v, ∃ C, ∀ g, ‖W v g‖ ≤ C) ∧ ∃ C, ∀ x : FiniteAdelicSymplecticGroup F S0 n, ‖∏ᶠ v, W v (spMap (finiteAdeleEval v) x)‖ ≤ C
def StGam : Prop := ∀ (L Ld : LocalFactorsTheory.LocalLFactorData) (c : ℂ) (A ς b : ℝ), 0 < A → b ≤ ς → Ld.Reg b → L.a = Ld.a →
  (∀ j, 1 < L.q j) → let γ := fun τ : ℝ => LocalFactorsTheory.localGammaFactorProduct L Ld (fun s => c * (A : ℂ) ^ s) (-ς + τ * Complex.I + 1 / 2)
  Continuous γ ∧ ∃ C m : ℝ, ∀ τ, ‖γ τ‖ ≤ C * (1 + |τ|) ^ m
variable {ψ σ0 m} in
def SectionZetaStatement {ℒ : LT S0 n} {φ : Datum F S0 n b0} {M : Mps ψ n} (pk : LocalPack ψ m σ0 ℒ φ M) : Prop :=
  (n : ℝ) < κ → LBasic ψ m σ0 ℒ → Nice ψ m σ0 ℒ φ → ∀ (t : TestVec σ0) (fA fB : LocalSectionFamilies M) Φ (ς u : ℝ) Rp,
  b0 + n + 1 < ς → 0 < u → GlobSec M (φ.P ψ) b0 1 fA → GlobSec M (fun v => dualP (φ.P ψ v)) b0 (-1) fB →
  IsPureSchwartzTensor Φ → IsRepsN Rp → ∀ T' : Finset (Pf F S0),
  (∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, ∀ W ∈ 𝒲 v, ∀ Φ : SchwartzBruhatSpace n v.1,
      ∃ R : ℂ → ℂ, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) R ∧ (v ∉ T' → IsNormalizedSphericalSp W → Φ.1 = integralVectorIndicator n v.1 → R = 1) ∧
        (∀ s : ℂ, b0 + 1 < s.re → pk.ℓA v s * Zeta (M v) W Φ (fA v s) *
          iL ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) = R s) ∧
        ∀ s : ℂ, b0 + 1 < -s.re → pk.ℓB v s * Zeta (M v) W Φ (fB v s) *
          iLd ℒ (𝒲 v) (φ.fam v) (fun i => 1 / 2 - s - φ.z v i) =
          pk.c 𝒲 v * eps ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) * R s) →
  poincareSeries Rp (wInt t M Φ fA 1 ς fun τ => Complex.exp ((ς + τ * Complex.I) ^ 2) *
      (u : ℂ) ^ (ς + τ * Complex.I : ℂ) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) =
  poincareSeries Rp (wInt t M Φ fB (-1) ς fun τ => Complex.exp ((-ς + τ * Complex.I) ^ 2) *
      (u : ℂ) ^ (-ς + τ * Complex.I : ℂ) * LocalFactorsTheory.localGammaFactorProduct φ.LR φ.LRd φ.eR (-ς + τ * Complex.I + 1 / 2) *
      ∏' v, pk.ℓB v (-ς + τ * Complex.I))
open Classical in
structure GCover (M : Mps ψ n) where
  C : Cover F n
  x : ∀ v, C.G →* (M v).G
  projLocalComponent : ∀ v g, ((M v).pr (x v g)).val = (C.pr g).map (toV v.1)
  ae : ∀ g, ∀ᶠ v in cofinite, ∃ k, x v g = (M v).s k
  surj : ∀ γ ∈ Sp n F, ∃ g, C.pr g = γ
  projMapOne : C.pr 1 = 1
  localComponent_leviLift : ∀ v a, x v (C.mt a) = (M v).mt (GeneralLinearGroup.map (toV v.1) a)
  localComponent_unipotentLift : ∀ v b, b.IsSymm → ∃ b' : Sym n (Fv F v.1), b'.1 = b.map (toV v.1) ∧ x v (C.nt b) = (M v).nt b'
  γψ_eq : ∀ a : F, a ≠ 0 → (∀ᶠ v in cofinite, (M v).γψ (toV v.1 a) = 1) ∧
    C.γψ a = ∏ᶠ v, (M v).γψ (toV v.1 a)
  ε_eq : ∀ z, C.pr z = 1 → (∀ᶠ v in cofinite, x v z = 1) ∧ C.ε z = ∏ᶠ v, if x v z = 1 then (1 : ℂ) else -1
  γ0 : ℂ
  ω : Weil ψ.toPsi C γ0
  Φ : ω.𝒮 → ∀ v : Pf F S0, SchwartzBruhatSpace n v.1
  pure : ∀ s, IsPureSchwartzTensor (Φ s)
  ev_act : ∀ g s y, ω.ev (ω.act g s) y = ∏ᶠ v, ((M v).ω (x v g) (Φ s v)).1 fun i => toV v.1 (y i)
  l43 : ∀ (𝓕 : Frames F S0 n) (lift : 𝓕.Lag → C.G), (∀ L, C.pr (lift L) = 𝓕.g L) →
    WeilRepIndicatorProperties 𝓕 fun L r' N => ω.ev (ω.act (lift L) (ω.ind r' N))
def StWeil (M : Mps ψ n) : Prop := Nonempty (GCover ψ M) ∧
  ∃ f0 : SIntegerRing F S0, f0 ≠ 0 ∧ ∀ y : F, (∀ z ∈ SIntegerRing F S0, ψ.toPsi.f (y * z) = 1) → (f0 : F) * y ∈ SIntegerRing F S0
variable {ψ σ0 m} in
def StData {ℒ : LT S0 n} {φ : Datum F S0 n b0} {M : Mps ψ n} (pk : LocalPack ψ m σ0 ℒ φ M) : Prop :=
  (n : ℝ) < κ → LBasic ψ m σ0 ℒ → Nice ψ m σ0 ℒ φ → ∀ (t : TestVec σ0) ς, b0 + n + 1 < ς →
  ∀ Rep, IsReps Rep → ∀ 𝓕 : Frames F S0 n, ∀ ξ ∈ pk.𝔛, ∃ (𝒟 : Data'' 𝓕 b0 (b0 + n ^ 2) ς κ) (A : ℝ),
    0 < A ∧ ∀ r g u, 0 < u → 𝒟.toBase.c r g u = cr Rep (t.wre ψ) (t.wS ψ) (pk.k ς) (whittakerEulerProduct ξ) r g (u * A)
variable {ψ σ0 m} in
def StConv {ℒ : LT S0 n} {φ : Datum F S0 n b0} {M : Mps ψ n} (pk : LocalPack ψ m σ0 ℒ φ M) : Prop :=
  (n : ℝ) < κ → ∀ (t : TestVec σ0) ς, b0 + n + 1 < ς → ∀ Rep, IsReps Rep → ∀ ξ ∈ pk.𝔛, ∀ r, ∀ u > 0,
  ∃ S : SAdicSymplecticGroup F S0 n → ℝ, TendstoLocallyUniformly
    (fun (s : Finset (Rep r)) g => ∑ a ∈ s, ‖wR (t.wre ψ) (t.wS ψ) (siegelLeviBlockMatrix a.1) g *
      (finiteAbsAway S0 a.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) * pk.k ς (u * finiteAbsAway S0 a.1.val.det) *
      whittakerEulerProduct ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a.1)‖) S atTop
variable {ψ σ0 m} in
def StK {ℒ : LT S0 n} {φ : Datum F S0 n b0} {M : Mps ψ n} (pk : LocalPack ψ m σ0 ℒ φ M) : Prop :=
  ∀ ς, b0 + 1 < ς → ∃ u, 0 < u ∧ pk.k ς u ≠ 0
def AnalyticTierStatement : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (φ : Datum F S0 n b0) (M : Mps ψ n), InputsAB ψ m → LBasic ψ m σ0 ℒ → IsGenericAtExceptionalPlaces ψ m σ0 →
  Nice ψ m σ0 ℒ φ → Nonempty (LocalPack ψ m σ0 ℒ φ M) → Nonempty (BasicIdentityHypotheses ψ φ)
def AllG (Q : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (_ : GlobalAddCharacter F S0) (_ : SymplecticMeasureData F S0 n), Sigma0 F S0 n κ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ), 1 ≤ n → InputsAB ψ m → Q F S0 n κ ψ m σ0
def ForAllLocalData (Q : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (b0 : ℝ) (ℒ : LT S0 n) (φ : Datum F S0 n b0)
    (M : Mps ψ n), LocalPack ψ m σ0 ℒ φ M → Prop) : Prop :=
  AllG fun F _ _ _ S0 n κ ψ m σ0 => ∀ (b0 : ℝ) (ℒ : LT S0 n) (φ : Datum F S0 n b0) (M : Mps ψ n)
    (pk : LocalPack ψ m σ0 ℒ φ M), 0 ≤ b0 → Q F S0 n κ ψ m σ0 b0 ℒ φ M pk
def TSm : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), KFiniteVectorsSmooth₂ F n
def TestWhittakerDecayObligation : Prop := AllG fun F _ _ _ _ n _ ψ _ σ0 => KFiniteVectorsSmooth₂ F n → TestWhittakerDecayContinuity ψ σ0
def GammaObligation : Prop := StGam
def LocalDataObligation : Prop := ForAllLocalData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ pk => StK pk
def TCount : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ),
  StCount S0 n
def TDense : Prop := AllG fun _ _ _ _ S0 n _ _ m _ => StCount S0 n → StDense m
def TestOperatorCuspObligation : Prop := AllG fun F _ _ _ _ n _ ψ m σ0 => KFiniteVectorsSmooth₂ F n → TestWhittakerDecayContinuity ψ σ0 → TestOperatorPreservesCusp σ0 m
def TestNonvanishingObligation : Prop := AllG fun F _ _ _ S0 n _ ψ m σ0 => KFiniteVectorsSmooth₂ F n → StCount S0 n → StDense m → TestWhittakerDecayContinuity ψ σ0 →
  TestOperatorPreservesCusp σ0 m → TestWhittakerNonvanishing ψ σ0 m
def WhittakerBoundedObligation : Prop := AllG fun _ _ _ _ _ _ _ ψ m σ0 => StDense m → StWBdd ψ σ0 m
def LocalL1NormObligation : Prop := AllG fun _ _ _ _ _ n _ ψ _ _ => ∀ (M : Mps ψ n) b0, LocalL1NormBound ψ M b0
def UniformBoundObligation : Prop := AllG fun F _ _ _ S0 n _ ψ m σ0 => ∀ (M : Mps ψ n) b0, KFiniteVectorsSmooth₂ F n → StCount S0 n →
  TestWhittakerDecayContinuity ψ σ0 → LocalL1NormBound ψ M b0 → PoincareSeriesUniformBound ψ σ0 m M b0
def TUnfold : Prop := AllG fun _ _ _ _ _ n _ ψ m σ0 => ∀ (M : Mps ψ n) b0, TestWhittakerDecayContinuity ψ σ0 → LocalL1NormBound ψ M b0 →
  PoincareSeriesUniformBound ψ σ0 m M b0 → StUnfold ψ σ0 m M b0
def GlobalZetaUnfoldingObligation : Prop := ForAllLocalData fun _ _ _ _ _ _ _ ψ m σ0 b0 _ _ M pk => StGam → StDense m → TestOperatorPreservesCusp σ0 m →
  StWBdd ψ σ0 m → PoincareSeriesUniformBound ψ σ0 m M b0 → StUnfold ψ σ0 m M b0 → SectionZetaStatement pk
def WeilRepresentationObligation : Prop := AllG fun _ _ _ _ _ n _ ψ _ _ => ∀ M : Mps ψ n, StWeil ψ M
def GlobalDataObligation : Prop := ForAllLocalData fun _ _ _ _ _ _ _ ψ m σ0 b0 _ _ M pk => StGam → TestWhittakerDecayContinuity ψ σ0 → PoincareSeriesUniformBound ψ σ0 m M b0 →
  SectionZetaStatement pk → StWeil ψ M → StData pk
def ConvergenceObligation : Prop := ForAllLocalData fun _ _ _ _ _ _ _ ψ m σ0 b0 _ _ M pk => TestWhittakerDecayContinuity ψ σ0 → PoincareSeriesUniformBound ψ σ0 m M b0 → StConv pk
def Ready1a : Prop := ForAllLocalData fun _ _ _ _ _ _ _ ψ m σ0 _ _ _ _ pk =>
  TestWhittakerDecayContinuity ψ σ0 ∧ TestWhittakerNonvanishing ψ σ0 m ∧ StK pk ∧ StData pk ∧ StConv pk
def TAsm1a : Prop := PoincareCellPropertiesVariant → FramesExist → Ready1a → AnalyticTierStatement
theorem analyticTierStatement_of (sm : TSm) (a : TestWhittakerDecayObligation) (gam : GammaObligation) (k : LocalDataObligation) (cnt : TCount) (de : TDense) (b : TestOperatorCuspObligation)
    (c : TestNonvanishingObligation) (wb : WhittakerBoundedObligation) (l : LocalL1NormObligation) (p : UniformBoundObligation) (un : TUnfold) (e : GlobalZetaUnfoldingObligation) (we : WeilRepresentationObligation) (da : GlobalDataObligation)
    (co : ConvergenceObligation) (asm : TAsm1a) (h4 : PoincareCellPropertiesVariant) (hf : FramesExist) : AnalyticTierStatement := by
  refine asm h4 hf fun F _ _ _ S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb => ?_
  have sm := sm F n
  have cnt := cnt F S0 n
  have a := a F S0 n κ ψ m σ0 hn I sm
  have de := de F S0 n κ ψ m σ0 hn I cnt
  have b := b F S0 n κ ψ m σ0 hn I sm a
  have l := l F S0 n κ ψ m σ0 hn I M b0
  have p := p F S0 n κ ψ m σ0 hn I M b0 sm cnt a l
  have e := e F S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb gam de b (wb F S0 n κ ψ m σ0 hn I de) p
    (un F S0 n κ ψ m σ0 hn I M b0 a l p)
  exact ⟨a, c F S0 n κ ψ m σ0 hn I sm cnt de a b, k F S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb,
    da F S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb gam a p e (we F S0 n κ ψ m σ0 hn I M),
    co F S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb a p⟩
end SymplecticTransfer
