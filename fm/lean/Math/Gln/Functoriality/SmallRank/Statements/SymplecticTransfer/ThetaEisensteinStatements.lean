import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
  (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
def WhittakerSectionLift : Prop := ∀ v (𝔣 : Fam n v.1) Λ z, 𝔣.Jac (ψ.loc v) Λ →
  (∀ G, IsSec (M v) (𝔣.FamilyWhittakerModel (ψ.loc v) z) 0 G → ∃ f, FlatSec (M v) 𝔣 false f ∧ wh (M v) 𝔣 Λ false z (f z) = G) ∧
  ∀ 𝒲, IsWhittakerModel₂ (ψ.loc v) 𝒲 → ∀ P ≤ 𝔣.FamilyWhittakerModel (ψ.loc v) z, P ≠ ⊥ → IsRightInvariantSpace P → ∃ W ∈ 𝒲, ∃ Φ f c, FlatSec (M v) 𝔣 false f ∧
    (∀ x, wh (M v) 𝔣 Λ false z (f z) x ∈ P) ∧ c ≠ 0 ∧ ∀ s : ℂ, VectorSectionZeta (M v) 𝔣 Λ false W Φ f (fun i => z i + s) = c
def StLine : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v (𝔣 𝔤 : Fam n v.1) z z' Λ Λ' a b a' b',
  𝔣.FamilyWhittakerModel (ψ.loc v) z ⊓ 𝔤.FamilyWhittakerModel (ψ.loc v) z' ≠ ⊥ → 𝔣.Jac (ψ.loc v) Λ → 𝔤.Jac (ψ.loc v) Λ' →
  IsGamma (M v) 𝔣 (𝒲 v) Λ a b → IsGamma (M v) 𝔤 (𝒲 v) Λ' a' b' → ∀ s : ℂ,
    a (fun i => z i + s) * b' (fun i => z' i + s) = a' (fun i => z' i + s) * b (fun i => z i + s)
def StUnr : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v (𝔣 : Fam n v.1) χ Λ a b,
  𝔣.Good (ψ.loc v) → 𝔣.IsSat χ → (∃ W ∈ 𝒲 v, IsNormalizedSphericalSp W) → 𝔣.Jac (ψ.loc v) Λ → IsGamma (M v) 𝔣 (𝒲 v) Λ a b →
  ∀ z, iSym (𝔣.y χ z) 1 * a z * gD ℒ (𝒲 v) 𝔣 z =
    iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹ * b z * gN ℒ (𝒲 v) 𝔣 z
def LocalParameterPoints (S : Finset (Pf F S0)) (𝔤 : ∀ v : S, Fam n v.1.1) : Set (∀ v, (𝔤 v).Z) :=
  {y | ∃ ρ 𝒰, l.Cusp ρ ∧ IsCompL ψ l ρ 𝒰 ∧ (∀ v : S, 𝒰 v ≤ (𝔤 v).FamilyWhittakerModel (ψ.loc v) (y v)) ∧
    ∀ v ∉ S, ∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W}
def CuspidalParameterDensity : Prop := ∀ (S : Finset (Pf F S0)) (𝔤 : ∀ v : S, Fam n v.1.1), (∀ v ∉ S, OddUnram v.1 (ψ.loc v)) →
  (∀ v, (𝔤 v).IsSupercuspidalFamily₂) → (∃ u, (𝔤 u).β.r = 1) → ∀ P : MvPolynomial (Σ v : S, Fin (𝔤 v).β.r) ℂ,
  (∀ y ∈ LocalParameterPoints ψ l S 𝔤, ∀ s : ℂ, MvPolynomial.eval (fun j => (qv j.1.1.1 : ℂ) ^ (y j.1 j.2 + s)) P = 0) → P = 0
def StCov : Prop := (∀ g, prH C M (liftH C M g) = g) ∧ (∀ a, prH C M (mH C M a) = mA a) ∧
  (∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), prH C M (nH C M u) = u) ∧
  (∀ a, ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ g, AdelicIwasawaHeight (mA a * u * g) = abDet a * AdelicIwasawaHeight g) ∧ (∀ g, ∀ k ∈ AdelicMaximalCompactSp S0 n, AdelicIwasawaHeight (g * k) = AdelicIwasawaHeight g) ∧
  (∀ g : GA F S0 n, AdelicIwasawaHeight g = AdelicIwasawaHeight (g.1, 1) * ∏ᶠ v, LocalIwasawaHeight (spMap (finiteAdeleEval v) g.2)) ∧ Continuous (AdelicIwasawaHeight (S0 := S0) (n := n)) ∧
  (∀ z, prH C M z = 1 → ∃ e, IsKernelSign C M z e) ∧
  ∀ ρ du f s γ x, l.Cusp ρ → Sec C M ρ du f → (∃ a b, prH C M γ = ιG S0 (mS a * nS b)) →
    fl C M s f (γ * x) = ε γ * fl C M s f x
def StTheta : Prop := ∀ ΦR Φ, IsPureSchwartzTensor Φ → (∃ B r : ℝ, ∀ x, (∀ s : Finset (Fin n → F),
    ∑ y ∈ s, ‖ωH C M ΦR Φ x y‖ ≤ B * (1 + htA (prH C M x)) ^ r) ∧
    ‖ωH C M ΦR Φ x 0‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (1 / 2 : ℝ)) ∧
  (∀ y, GenFn C M fun x => ωH C M ΦR Φ x y) ∧ GenFn C M (theta C M ΦR Φ)
def SectionOccursIn (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (du : Bool) (FR : C.G → ℂ) : Prop :=
  ∃ f, Sec C M ρ du f ∧ ∃ x0, FR = fun y => Wh C M l f (y, x0)
abbrev LocalSectionTuple := ∀ v, (M v).G → GL (Fin n) (Fv F v.1) → ℂ
def LocSec (𝒰 : PMs S0 n) (du : Bool) (fv : LocalSectionTuple ψ M) : Prop :=
  (∀ v, IsSec (M v) (if du then dualP (𝒰 v) else 𝒰 v) 0 (fv v)) ∧
  ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) ∧ IsNormalizedSphericalGL (fv v 1) ∧ ∀ x k, fv v (x * (M v).s k) = fv v x
def IsPureSection (f : AdelicMetaplecticGroup C M → ℂ) (FR : C.G → ℂ) (fv : LocalSectionTuple ψ M) : Prop :=
  ∀ x, Wh C M l f x = FR x.1 * ∏ᶠ v, fv v (x.2.1.2 v) 1
def StGSec : Prop := ∀ ρ 𝒰 du, l.Cusp ρ → IsCompL ψ l ρ 𝒰 →
  (∀ FR fv, SectionOccursIn ψ M C l ρ du FR → LocSec ψ M 𝒰 du fv → ∃ f, Sec C M ρ du f ∧ IsPureSection ψ M C l f FR fv) ∧
  ∀ f, Sec C M ρ du f → ∃ (k : ℕ) (g : Fin k → AdelicMetaplecticGroup C M → ℂ), f = ∑ j, g j ∧ ∀ j, Sec C M ρ du (g j) ∧
    ∃ FR fv, SectionOccursIn ψ M C l ρ du FR ∧ LocSec ψ M 𝒰 du fv ∧ IsPureSection ψ M C l (g j) FR fv
def SemilocalUnipotent (S0 : Finset (Pl F)) (n : ℕ) : Subgroup (SAdicSymplecticGroup F S0 n) :=
  Subgroup.closure {g | ((g, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n)}
def βR (S0 : Finset (Pl F)) (n : ℕ) : SAdicSymplecticGroup F S0 n → NNReal := Classical.epsilon fun β => Continuous β ∧
  ∀ x, ∫⁻ a : SemilocalUnipotent S0 n, β (a.1 * x) ∂haarAny _ = 1
def semilocalThetaSectionProduct (ΦR : C.S) (FR : C.G → ℂ) (s : ℂ) (g : SAdicSymplecticGroup F S0 n) : ℂ :=
  (βR S0 n g : ℝ) * ωR C ΦR (C.lift g) (eA n F) * (AdelicIwasawaHeight (g, 1) : ℂ) ^ s * FR (C.lift g)
def SemilocalZetaIntegral (WR : SAdicSymplecticGroup F S0 n → ℂ) (ΦR : C.S) (FR : C.G → ℂ) (s : ℂ) : ℂ :=
  ∫ g, WR g * semilocalThetaSectionProduct ψ C ΦR FR s g ∂haarAny (SAdicSymplecticGroup F S0 n)
def StConvR : Prop := ∃ X : ℝ, ∀ ρ du ΦR FR, l.Cusp ρ → SectionOccursIn ψ M C l ρ du FR →
  (∀ s : ℂ, X < s.re → Integrable (semilocalThetaSectionProduct ψ C ΦR FR s) (haarAny _)) ∧ ∀ WR, Continuous WR → (∃ B, ∀ g, ‖WR g‖ ≤ B) →
    DifferentiableOn ℂ (SemilocalZetaIntegral ψ C WR ΦR FR) {s | X < s.re}
def ZetaIntegralNonvanishing : Prop := ∀ σ ρ, InT ψ m σ0 σ → l.Cusp ρ → ∀ X : ℝ, ∃ WR ΦR FR, ∃ s : ℂ, WhittakerOccursIn ψ m σ WR ∧
  SectionOccursIn ψ M C l ρ false FR ∧ X < s.re ∧ SemilocalZetaIntegral ψ C WR ΦR FR s ≠ 0
def pairII (φ : GA F S0 n → ℂ) (ΦR : C.S) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (E : AdelicMetaplecticGroup C M → ℂ) : ℂ :=
  ∫ g in m.D, φ g * theta C M ΦR Φ (liftH C M g) * E (liftH C M g) ∂m.μ
def GlobalZetaUnfolding : Prop := ∃ c : ℂ, c ≠ 0 ∧ ∀ σ 𝒲 ρ 𝒰 du Rp f FR fv φ WR W ΦR Φ, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 →
  l.Cusp ρ → IsCompL ψ l ρ 𝒰 → IsRepsP Rp → Sec C M ρ du f → SectionOccursIn ψ M C l ρ du FR → LocSec ψ M 𝒰 du fv →
  IsPureSection ψ M C l f FR fv → φ ∈ σ → IsSmoothKFiniteSp φ → WhittakerOccursIn ψ m σ WR → IsPureWhittakerTensorSp 𝒲 W →
  (∀ g h, Wφ ψ m φ (g, h) = WR g * ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)) → IsPureSchwartzTensor Φ → ∃ X : ℝ, ∀ s : ℂ, X < s.re →
    (∀ v, iwasawaLOneNorm n v.1 (fun g => W v g * wPhi (M v) (Φ v) (localFlatTwist (M v) s (fv v)) g) < ⊤) ∧
    Multipliable (fun v => Zeta (M v) (W v) (Φ v) (localFlatTwist (M v) s (fv v))) ∧
    pairII ψ m M C φ ΦR Φ (eis C M ε Rp (fl C M s f)) =
      c * SemilocalZetaIntegral ψ C WR ΦR FR s * ∏' v, Zeta (M v) (W v) (Φ v) (localFlatTwist (M v) s (fv v))
def SymmetricSquareZetaFormulas : Prop := ∀ ρ 𝒰, l.Cusp ρ → IsCompL ψ l ρ 𝒰 → ∀ (p : GenericLocalParameters ψ 𝒰) (S : Finset (Pf F S0)) WR ΦR FR,
  SectionOccursIn ψ M C l ρ false FR → ∃ sy Zs : ℂ → ℂ, (∃ X : ℝ, ∀ s : ℂ, X < s.re → sy s ≠ 0) ∧
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → UnrOff ψ p 𝒲 S → WhittakerOccursIn ψ m σ WR →
  ∀ (Λ : ∀ v, (p.fam v).Lam) (W : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1)
    (f : ∀ v, (p.fam v).Z → (M v).G → (p.fam v).Fn) (Dv : ∀ v, (p.fam v).Z → ℂ) (k : Pf F S0 → ℕ)
    (r : ∀ v, Fin (k v) → (p.fam v).Z → ℂ) (f' : ∀ v, Fin (k v) → (p.fam v).Z → (M v).G → (p.fam v).Fn),
  (∀ v ∈ S, (p.fam v).Jac (ψ.loc v) (Λ v) ∧ W v ∈ 𝒲 v ∧ FlatSec (M v) (p.fam v) false (f v) ∧
    (∀ x, wh (M v) (p.fam v) (Λ v) false (p.z v) (f v (p.z v)) x ∈ 𝒰 v) ∧
    IsIntertwiningExpansion (M v) (p.fam v) (Λ v) false (f v) (Dv v) (r v) (f' v)) →
  ∃ (D II : ℂ → ℂ) (X : ℝ) (Bad : Set ℂ), Differentiable ℂ D ∧ D ≠ 0 ∧ Differentiable ℂ II ∧ Bad.Countable ∧
    (∀ s : ℂ, X < s.re → II s = D s * SemilocalZetaIntegral ψ C WR ΦR FR s * sy s * PartialLFunction ψ ℒ p 𝒲 S (s + 1 / 2) *
      ∏ v ∈ S, VectorSectionZeta (M v) (p.fam v) (Λ v) false (W v) (Φ v) (f v) fun i => p.z v i + s) ∧
    ∀ s : ℂ, s.re < -X → s ∉ Bad → II s * ∏ v ∈ S, Dv v (fun i => p.z v i + s) =
      D s * Zs s * LSd ψ ℒ p 𝒲 S (1 / 2 - s) * ∏ v ∈ S, ∑ j, r v j (fun i => p.z v i + s) *
        VectorSectionZeta (M v) (p.fam v) (Λ v) true (W v) (Φ v) (f' v j) fun i => p.z v i + s
def GammaRatioProductOne : Prop := ∀ σ 𝒲 σ' 𝒲' ρ 𝒰, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → InT ψ m σ0 σ' → IsComp ψ m σ' 𝒲' →
  l.Cusp ρ → IsCompL ψ l ρ 𝒰 → ∀ (p : GenericLocalParameters ψ 𝒰) S, UnrOff ψ p 𝒲 S → UnrOff ψ p 𝒲' S →
  ∀ (Λ : ∀ v, (p.fam v).Lam) (a b a' b' : ∀ v, (p.fam v).Z → ℂ), (∀ v ∈ S, (p.fam v).Jac (ψ.loc v) (Λ v) ∧
    IsGamma (M v) (p.fam v) (𝒲 v) (Λ v) (a v) (b v) ∧ IsGamma (M v) (p.fam v) (𝒲' v) (Λ v) (a' v) (b' v)) →
  ∀ s : ℂ, let z : ∀ v, (p.fam v).Z := fun v i => p.z v i + s
    ∏ v ∈ S, a v (z v) * gD ℒ (𝒲 v) (p.fam v) (z v) * (b' v (z v) * gN ℒ (𝒲' v) (p.fam v) (z v)) =
    ∏ v ∈ S, a' v (z v) * gD ℒ (𝒲' v) (p.fam v) (z v) * (b v (z v) * gN ℒ (𝒲 v) (p.fam v) (z v))
def ForAllAdelicCovers (Q : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (_ : SymplecticMeasureData F S0 n) (_ : Sigma0 F S0 n κ) (_ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
    (_ : LeviMeasureData F S0 n), (AdelicMetaplecticGroup C M → ℂ) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
    (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ), 1 ≤ n → TransferHypotheses₂ ψ m σ0 ℒ M → InputsEis ψ m σ0 ℒ M C l ε →
    Q F S0 n κ ψ m σ0 ℒ M C l ε
def WhittakerLineUnramifiedObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ m σ0 ℒ M _ _ _ => LocAll ψ M →
  WhittakerSectionLift ψ M ∧ StLine ψ m σ0 M ∧ StUnr ψ m σ0 ℒ M
def ParameterDensityObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ _ _ _ M _ l _ => LocAll ψ M → CuspidalParameterDensity ψ l
def CoverThetaObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ _ _ _ M C l ε => StCov ψ M C l ε ∧ StTheta ψ M C
def GlobalSectionObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ _ _ _ M C l ε => LocAll ψ M → StCov ψ M C l ε → StGSec ψ M C l
def TConvR : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ _ _ _ M C l ε => StCov ψ M C l ε → StConvR ψ M C l
def NonvanishingObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ m σ0 _ M C l ε => StDense m → StCov ψ M C l ε →
  StConvR ψ M C l → ZetaIntegralNonvanishing ψ m σ0 M C l
def UnfoldingObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ m σ0 _ M C l ε => LocAll ψ M → StWBdd ψ σ0 m →
  (∀ b0, LocalL1NormBound ψ M b0) → StCov ψ M C l ε →
  StTheta ψ M C → StConvR ψ M C l → GlobalZetaUnfolding ψ m σ0 M C l ε
def IntertwiningObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ m σ0 ℒ M C l ε => LocAll ψ M → StCov ψ M C l ε → StTheta ψ M C →
  StGSec ψ M C l → StConvR ψ M C l → GlobalZetaUnfolding ψ m σ0 M C l ε → SymmetricSquareZetaFormulas ψ m σ0 ℒ M C l
def GammaRatioObligation : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ m σ0 ℒ M C l _ => LocAll ψ M → WhittakerSectionLift ψ M → StConvR ψ M C l →
  ZetaIntegralNonvanishing ψ m σ0 M C l → SymmetricSquareZetaFormulas ψ m σ0 ℒ M C l → GammaRatioProductOne ψ m σ0 ℒ M l
def TEq : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ m σ0 ℒ M _ l _ => LocAll ψ M → StLine ψ m σ0 M → StUnr ψ m σ0 ℒ M →
  CuspidalParameterDensity ψ l → GammaRatioProductOne ψ m σ0 ℒ M l → GammaRatioProportional ψ m σ0 ℒ M
def GammaProportionalityTier : Prop := ForAllAdelicCovers fun _ _ _ _ _ _ _ ψ m σ0 ℒ M _ _ _ => GammaRatioProportional ψ m σ0 ℒ M
theorem gammaProportionalityTier_of (s : SectionObligation) (mt : MatrixObligation) (z : LocalZetaObligation) (t24 : GammaFactorObligation) (cnt : TCount) (de : TDense) (wb : WhittakerBoundedObligation)
    (l35 : LocalL1NormObligation) (a : WhittakerLineUnramifiedObligation) (b : ParameterDensityObligation) (c : CoverThetaObligation) (d : GlobalSectionObligation) (e : TConvR) (f : NonvanishingObligation) (g : UnfoldingObligation) (h : IntertwiningObligation) (i : GammaRatioObligation)
    (j : TEq) : GammaProportionalityTier := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I
  have hl : LocAll ψ M := fun v => by
    have iw := (P.2.2.1.2.2.2.2.2 v).1
    have a := s F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw
    have b := mt F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a
    have c := z F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a b
    exact ⟨a, b, c, t24 F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) iw a c⟩
  have de := de F S0 n κ ψ m σ0 hn P.1 (cnt F S0 n)
  have wb := wb F S0 n κ ψ m σ0 hn P.1 de
  have a := a F S0 n κ ψ m σ0 ℒ M C l ε hn P I hl
  have c := c F S0 n κ ψ m σ0 ℒ M C l ε hn P I
  have e := e F S0 n κ ψ m σ0 ℒ M C l ε hn P I c.1
  exact j F S0 n κ ψ m σ0 ℒ M C l ε hn P I hl a.2.1 a.2.2 (b F S0 n κ ψ m σ0 ℒ M C l ε hn P I hl)
    (i F S0 n κ ψ m σ0 ℒ M C l ε hn P I hl a.1 e (f F S0 n κ ψ m σ0 ℒ M C l ε hn P I de c.1 e)
      (h F S0 n κ ψ m σ0 ℒ M C l ε hn P I hl c.1 c.2 (d F S0 n κ ψ m σ0 ℒ M C l ε hn P I hl c.1) e
        (g F S0 n κ ψ m σ0 ℒ M C l ε hn P I hl wb (l35 F S0 n κ ψ m σ0 hn P.1 M) c.1 c.2 e)))
def TheoremA3 : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n) (φ : Datum F S0 n b0) (C : SemilocalMetaplecticCovers ψ n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ),
  TransferHypotheses₂ ψ m σ0 ℒ M → InputsEis ψ m σ0 ℒ M C l ε → IsGenericAtExceptionalPlaces ψ m σ0 → Nice ψ m σ0 ℒ φ → ExistsMapsToInduced ψ φ
theorem theoremA3_of (hA : TheoremA) (h3 : GammaProportionalityTier) : TheoremA3 := by
  intro n d n0 b0 hn hb
  obtain ⟨κ0, h⟩ := hA n d n0 b0 hn hb
  exact ⟨κ0, fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ M φ C l ε P I hg hN =>
    h κ hκ F S0 hd h0 ψ m σ0 ℒ M φ P (h3 F S0 n κ ψ m σ0 ℒ M C l ε hn P I) hg hN⟩
end SymplecticTransfer
