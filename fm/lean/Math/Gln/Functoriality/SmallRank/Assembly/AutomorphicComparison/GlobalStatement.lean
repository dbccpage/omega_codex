import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
open NumberField IsDedekindDomain Matrix Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
abbrev localComponentRep {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)}
    {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {ρ : SymplecticTransfer.CuspFin F S0 ι} {v : SymplecticTransfer.Pf F S0}
    (c : SymplecticTransfer.LocComp ρ v) : Rp (GLv ι v.1) := ⟨c.Y, c.π⟩

structure CuspFormDictionary₃ {W : AutomorphicData} (R : LLC W) (K : TotallyRealSubfield) (S0 : Finset (TotallyRealFieldFinitePlace K)) where
  cusp : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι], SymplecticTransfer.CuspFin K.K S0 ι → ℝ → W.Cusp K
  rank : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (ρ : SymplecticTransfer.CuspFin K.K S0 ι) t,
    Nonempty ι → W.rank (cusp ρ t) = Fintype.card ι
  par : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (ρ : SymplecticTransfer.CuspFin K.K S0 ι) (t : ℝ) v
    (c : SymplecticTransfer.LocComp ρ v), Nonempty ι →
    W.par (cusp ρ t) (.inl v.1) = R.rec' ((localComponentRep c).tw (t * Complex.I))
  surj : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : W.Cusp K),
    Fintype.card ι = W.rank π → ∃ (ρ : SymplecticTransfer.CuspFin K.K S0 ι) (t : ℝ), cusp ρ t = π

structure Glob {W : AutomorphicData} (R : LLC W) (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K) where
  ψ : SymplecticTransfer.GlobalAddCharacter K.K {v₀}
  m : SymplecticTransfer.SymplecticMeasureData K.K {v₀} n
  σ0 : SymplecticTransfer.Sigma0 K.K {v₀} n 0
  ℒ : SymplecticTransfer.LT (F := K.K) {v₀} n
  M : SymplecticTransfer.Mps ψ n
  C : SymplecticTransfer.SemilocalMetaplecticCovers ψ n
  l : SymplecticTransfer.LeviMeasureData K.K {v₀} n
  ε : SymplecticTransfer.AdelicMetaplecticGroup C M → ℂ
  tau : Submodule ℂ (SymplecticTransfer.GA K.K {v₀} n → ℂ) → W.Cusp K
  T_eq : ∀ τ, τ ∈ W.T K n lam v₀ ↔ ∃ σ, SymplecticTransfer.InT ψ m σ0 σ ∧ tau σ = τ
  tau0 : ∀ σ σ', SymplecticTransfer.InT ψ m σ0 σ → SymplecticTransfer.InT ψ m σ0 σ' → W.par (tau σ) (.inl v₀) = W.par (tau σ') (.inl v₀)
  Lε : ∀ σ 𝒲, SymplecticTransfer.InT ψ m σ0 σ → SymplecticTransfer.IsComp ψ m σ 𝒲 → ∀ v β i (δ : SymplecticTransfer.SqInt v.1 (β.B i)) (s : ℂ),
    (ℒ v (𝒲 v) β i δ).P.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) =
      ParameterLFactorInv (tenP (W.par (tau σ) (.inl v.1)) (R.rec' (squareIntegrableRep δ))) s ∧
    (ℒ v (𝒲 v) β i δ).Pd.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) =
      ParameterLFactorInv (tenP (W.par (tau σ) (.inl v.1)) (dualP (R.rec' (squareIntegrableRep δ)))) s ∧
    (ℒ v (𝒲 v) β i δ).c * (SymplecticTransfer.qv v.1 : ℂ) ^ (-((ℒ v (𝒲 v) β i δ).k * s)) =
      parameterEpsilon (tenP (W.par (tau σ) (.inl v.1)) (R.rec' (squareIntegrableRep δ))) s
  ck : ∀ σ 𝒲, SymplecticTransfer.InT ψ m σ0 σ → SymplecticTransfer.IsComp ψ m σ 𝒲 → ∀ v, ∃ θ : ℝ, SymplecticTransfer.SubInd v.1 (𝒲 v) θ ∧
    (θ = 0 ∨ ∃ a ∈ W.par (tau σ) (.inl v.1), a.2 = θ)
  lead : ∀ w, LeadExp (σ0.re w) (lam w)
  gen : SymplecticTransfer.IsGenericAtExceptionalPlaces ψ m σ0

structure AutomorphicDictionary (W : AutomorphicData) where
  shape : LocalFactorShape W
  R : LLC W
  cusp : ∀ (K : TotallyRealSubfield) (v₀ : TotallyRealFieldFinitePlace K), CuspFormDictionary₃ R K {v₀}
  glob : ∀ (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K), (2 * n + 1).Prime → Dv v₀ 2 →
    (∀ w, Spread 1 (lam w)) → Glob R K n lam v₀

structure Glob.Inputs {W : AutomorphicData} {R : LLC W} {K n lam v₀} (G : Glob R K n lam v₀) : Prop where
  ab : SymplecticTransfer.InputsAB G.ψ G.m
  ext : SymplecticTransfer.InputsExt K.K {v₀} n
  loc : SymplecticTransfer.InputsLoc5 G.ψ G.m G.σ0 G.ℒ G.M
  lb : SymplecticTransfer.LBasic G.ψ G.m G.σ0 G.ℒ
  eis : SymplecticTransfer.InputsEis G.ψ G.m G.σ0 G.ℒ G.M G.C G.l G.ε
  sym : ∀ φ : SymplecticTransfer.Datum K.K {v₀} n (1 / 2), TemperedForms.IsTemperedDatum φ → TemperedForms.InSym G.ψ φ
  xi : XiLow n
def AutomorphicDictionary.Inputs {W : AutomorphicData} (D : AutomorphicDictionary W) : Prop :=
  ∀ K n lam v₀ h1 h2 h3, (D.glob K n lam v₀ h1 h2 h3).Inputs

def UniformTransferTheorem (W : AutomorphicData) : Prop := ∀ (n d : ℕ) (b : ℝ), (2 * n + 1).Prime → ∃ L : ℕ, ∀ (K : TotallyRealSubfield),
  Module.finrank ℚ K.K = d →
  ∀ (v₀ : TotallyRealFieldFinitePlace K) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (φ : W.Fam K), Dv v₀ 2 → (∀ v, Spread L (lam v)) →
    Datum n b φ → FamilyTwistsEntireWithFunctionalEq n lam v₀ φ → ∃ S : W.IsobaricSumRealShifts K, isobaricRank S = n ∧ ∀ v : TotallyRealFieldFinitePlace K, v ≠ v₀ →
      sup (isobaricParameter S (.inl v)) = sup (φ (.inl v)) ∧
      (Unr (φ (.inl v)) → isobaricParameter S (.inl v) = φ (.inl v)) ∧
      (Unlinked (isobaricParameter S (.inl v)) → isobaricParameter S (.inl v) = φ (.inl v))
def AutomorphicFamilyNonempty (W : AutomorphicData) : Prop := ∀ (n d : ℕ), (2 * n + 1).Prime → ∃ L : ℕ, ∀ (K : TotallyRealSubfield),
  Module.finrank ℚ K.K = d → ∀ (v₀ : TotallyRealFieldFinitePlace K) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ), Dv v₀ 2 →
    (∀ v, Spread L (lam v)) → (W.T K n lam v₀).Nonempty

def RealAt {W : AutomorphicData} (R : LLC W) {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ} (φ : (W.loc K (.inl v)).Par)
    (𝔣 : SymplecticTransfer.Fam n v) (z : Fin 𝔣.β.r → ℂ) : Prop := ∃ (a : Fin 𝔣.β.r → _) (x : Fin 𝔣.β.r → ℝ),
  (∀ i, R.rec' (squareIntegrableRep (𝔣.δ i)) = {(a i, 0)}) ∧ (∀ i, z i = x i) ∧ φ = ∑ i, {(a i, x i)}
def Realises {W : AutomorphicData} {R : LLC W} {K n lam v₀} (_G : Glob R K n lam v₀) {b : ℝ} (φ : W.Fam K)
    (Φ : SymplecticTransfer.Datum K.K {v₀} n b) : Prop :=
  (∀ v : SymplecticTransfer.Pf K.K {v₀}, RealAt R (φ (.inl v.1)) (Φ.fam v) (Φ.z v)) ∧
  ∀ τ ∈ W.T K n lam v₀, ∀ s,
    Φ.LR.inv s = ParameterLFactorInv (tensorFamily₂ (W.par τ) φ (.inl v₀)) s * ∏ w, ParameterLFactorInv (tensorFamily₂ (W.par τ) φ (.inr w)) s ∧
    Φ.LRd.inv s = ParameterLFactorInv (dualFamily₂ (tensorFamily₂ (W.par τ) φ) (.inl v₀)) s *
      ∏ w, ParameterLFactorInv (dualFamily₂ (tensorFamily₂ (W.par τ) φ) (.inr w)) s ∧
    Φ.eR s = parameterEpsilon (tensorFamily₂ (W.par τ) φ (.inl v₀)) s * ∏ w, parameterEpsilon (tensorFamily₂ (W.par τ) φ (.inr w)) s
def StReal : Prop := ∀ (W : AutomorphicData) (R : LLC W) K n lam v₀ (G : Glob R K n lam v₀) (b : ℝ) (φ : W.Fam K),
  LocalFacts W → AutFacts W → TwistFamilyLocalParameters W → LocalFactorShape W → (2 * n + 1).Prime → Dv v₀ 2 →
  (∀ w, Spread 1 (lam w)) → Datum n b φ → ∃ Φ : SymplecticTransfer.Datum K.K {v₀} n b, Realises G φ Φ
def StNice : Prop := ∀ (W : AutomorphicData) (R : LLC W) K n lam v₀ (G : Glob R K n lam v₀) (b : ℝ) (φ : W.Fam K)
  (Φ : SymplecticTransfer.Datum K.K {v₀} n b), LocalFacts W → AutFacts W → TwistFamilyLocalParameters W → LocalFactorShape W → (2 * n + 1).Prime →
  Dv v₀ 2 → (∀ w, Spread 1 (lam w)) → Datum n b φ → Realises G φ Φ → FamilyTwistsEntireWithFunctionalEq n lam v₀ φ →
  SymplecticTransfer.Nice G.ψ G.m G.σ0 G.ℒ Φ
def StNonVan : Prop := ∀ (W : AutomorphicData) (R : LLC W) K n lam v₀ (G : Glob R K n lam v₀) (b : ℝ) (φ : W.Fam K)
  (Φ : SymplecticTransfer.Datum K.K {v₀} n b) (s₀ : ℝ), LocalFacts W → AutFacts W → LocalFactorShape W →
  Datum n b φ → Realises G φ Φ → TemperedForms.NonVan G.ψ G.m G.σ0 G.ℒ Φ s₀ →
  ∃ τ ∈ W.T K n lam v₀, ∀ f : ℂ → ℂ, Differentiable ℂ f → IsLam (tensorFamily₂ (W.par τ) φ) 1 f →
    f (1 / 2 + s₀) * (ParameterLFactorInv (tensorFamily₂ (W.par τ) φ (.inl v₀)) (1 / 2 + s₀) *
      ∏ v : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (tensorFamily₂ (W.par τ) φ (.inr v)) (1 / 2 + s₀)) ≠ 0
def StSecond : Prop := ∀ (W : AutomorphicData) (R : LLC W) (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (n : ℕ)
  (ψ : AddChar (AdelicSymplecticBasics.Fv K.K v) Circle) (φ : (W.loc K (.inl v)).Par) (𝔣 : SymplecticTransfer.Fam n v) (z : Fin 𝔣.β.r → ℂ)
  (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (y : Fin β.r → ℂ) T,
  (W.loc K (.inl v)).Laws → RealAt R φ 𝔣 z → (Antitone fun i => (z i).re) → SymplecticTransfer.InJac 𝔣 ψ →
  (∀ i, (π i).Good) → SymplecticTransfer.NzMap (𝔣.FamilyWhittakerModel ψ z) {f | f ∈ ParabolicInducedSpace β π y} T →
    sup (∑ i, R.rec' ((π i).tw (y i))) = sup φ ∧
    (Unr φ → (𝔣.Unr → ∀ i, (π i).Sph) → ∑ i, R.rec' ((π i).tw (y i)) = φ) ∧
    (Unlinked (∑ i, R.rec' ((π i).tw (y i))) → ∑ i, R.rec' ((π i).tw (y i)) = φ)
def StConv : Prop := ∀ (W : AutomorphicData) (R : LLC W) (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (n : ℕ)
  (ψ : AddChar (AdelicSymplecticBasics.Fv K.K v) Circle) (φ : (W.loc K (.inl v)).Par) (𝔣 : SymplecticTransfer.Fam n v) (z : Fin 𝔣.β.r → ℂ)
  (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (y : Fin β.r → ℂ),
  (W.loc K (.inl v)).Laws → RealAt R φ 𝔣 z → SymplecticTransfer.InJac 𝔣 ψ → (∀ i, (π i).Good) → IsTemperedParameter₂ φ →
  ∑ i, R.rec' ((π i).tw (y i)) = φ → ∃ T : (GLv (Fin n) v → ℂ) →ₗ[ℂ] _,
    (∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, T W ∈ ParabolicInducedSpace β π y) ∧ (∀ h, ∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, T (SymplecticTransfer.rt h W) = SymplecticTransfer.rt h (T W)) ∧
    (∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, T W = 0 → W = 0) ∧ (∀ x ∈ ParabolicInducedSpace β π y, ∃ W ∈ 𝔣.FamilyWhittakerModel ψ z, T W = x) ∧
    𝔣.FamilyWhittakerModel ψ z ≠ ⊥ ∧ (𝔣.Unr → ∀ i, (π i).Sph)
def AutomorphicComparisonImplication : Prop := ∀ (W : AutomorphicData) (D : AutomorphicDictionary W), D.Inputs → LocalFacts W → AutFacts W → GalFacts W →
  TwistFamilyLocalParameters W → UniformTransferTheorem W ∧ ConverseTheoremPrimeRank W ∧ AutomorphicFamilyNonempty W ∧ PartialRankinSelbergProperty W
end AutomorphicComparison
