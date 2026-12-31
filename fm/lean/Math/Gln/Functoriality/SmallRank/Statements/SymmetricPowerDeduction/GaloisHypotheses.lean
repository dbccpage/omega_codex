import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.FieldAndLocalHypotheses
open NumberField IsDedekindDomain Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData

def HasPrimePowerEigenvalues {ι : PrimeWithPadicComplexIso} {n : ℕ} (g : Matrix (Fin n) (Fin n) ι.k) (M : Multiset ℤ) : Prop :=
  ∃ (A B : Matrix (Fin n) (Fin n) ι.k) (a : Fin n → ℤ), A * B = 1 ∧
    Finset.univ.val.map a = M ∧ g = A * Matrix.diagonal (fun i => (ι.l : ι.k) ^ a i) * B

structure GalFacts (W : AutomorphicData) : Prop where
  auxiliaryCompatibilityDatum : ∀ {K} (τ : W.Cusp K), Odd (W.rank τ) → IsRegularAlgebraicOddRank τ → SD τ → W.WCS (fun ι => W.gal ι τ) ∧
    (∀ v : TotallyRealFieldFinitePlace K, IsTemperedAt τ (.inl v)) ∧ ∀ ι, (W.gal ι τ).n = W.rank τ ∧ (W.gal ι τ).IsContinuousRep ∧
      (W.gal ι τ).Orth ∧ W.IsHT (W.gal ι τ) ∧
      (∀ v, (W.HT (W.gal ι τ) v).map (↑) = realPlaceExponents (W.par τ) v) ∧
      ∀ v, ¬ Dv v ι.l → W.WD (W.gal ι τ) v = W.par τ (.inl v)
  wd_iso : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep → r.Iso r' →
    (∀ v, ¬ Dv v ι.l → W.WD r v = W.WD r' v) ∧ (W.IsHT r → W.IsHT r' ∧ ∀ v, W.HT r v = W.HT r' v)
  wd_res : ∀ {ι F K} (h : F ≤ K) (r : MatrixGaloisRep ι F), r.IsContinuousRep →
    (∀ w, ¬ Dv w ι.l → W.WD (r.res h) w = restrictParameter h (.inl (finitePlaceBelow h w)) (.inl w) (W.WD r (finitePlaceBelow h w))) ∧
    (W.IsHT r → W.IsHT (r.res h) ∧ ∀ w, W.HT (r.res h) w = W.HT r (w.comap (incl h)))
  weilDeligne_tensor : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep →
    (∀ v, ¬ Dv v ι.l → W.WD (r.kroneckerTensorProduct r') v = tenP (W.WD r v) (W.WD r' v)) ∧
    (W.IsHT r → W.IsHT r' → W.IsHT (r.kroneckerTensorProduct r') ∧
      ∀ v, W.HT (r.kroneckerTensorProduct r') v = (W.HT r v).bind fun a => (W.HT r' v).map (a + ·))
  wd_twist : ∀ {ι K} (r : MatrixGaloisRep ι K) (χ : GG K →* ℂˣ) (L : TotallyRealSubfield), r.IsContinuousRep → TrivOn χ L →
    ∀ v, ¬ Dv v ι.l → W.WD (r.twist χ) v = tenP (W.WD r v) (W.par (W.art χ) (.inl v))
  wd_irr : ∀ {ι K} (r : MatrixGaloisRep ι K) (u : TotallyRealFieldFinitePlace K) a x, r.IsContinuousRep → ¬ Dv u ι.l → W.WD r u = {(a, x)} →
    (W.loc K (.inl u)).len a = 1 → r.Irred
  cheb : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep → r.Irred → r'.Irred →
    (∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (W.WD r v) ∧ W.WD r v = W.WD r' v) → r.Iso r'
  sen : ∀ {ι K} (r r' : MatrixGaloisRep ι K) (v : TotallyRealFieldInfinitePlace K), r.IsContinuousRep → r'.IsContinuousRep → W.IsHT r → W.IsHT r' →
    ∃ g g', HasPrimePowerEigenvalues g (W.HT r v) ∧ HasPrimePowerEigenvalues g' (W.HT r' v) ∧
      ∀ (U : Subgroup (GG K)), IsOpen (U : Set (GG K)) →
      ∀ p : MvPolynomial ((Fin r.n × Fin r.n) ⊕ (Fin r'.n × Fin r'.n)) ι.k,
        (∀ u ∈ U, p.eval (Sum.elim (fun x => r.ρ u x.1 x.2) fun x => r'.ρ u x.1 x.2) = 0) →
        p.eval (Sum.elim (fun x => g x.1 x.2) fun x => g' x.1 x.2) = 0
  weaklyCompatibleTensor : ∀ {K} (R R' : ∀ ι, MatrixGaloisRep ι K), W.WCS R → W.WCS R' → W.WCS fun ι => (R ι).kroneckerTensorProduct (R' ι)
  potaut : ∀ {F} (R : ∀ ι, MatrixGaloisRep ι F), W.WCS R → (∀ ι, Odd (R ι).n ∧ (R ι).IsContinuousRep ∧ (R ι).Orth ∧
      (∀ v, (W.HT (R ι) v).Nodup) ∧ (ι.l ≠ 2 → (R ι).Irred)) →
    ∃ (F₁ : TotallyRealSubfield) (h : Gal F F₁), ∀ ι, ι.l ≠ 2 → ((R ι).res h.1).Irred → Aut (W := W) ((R ι).res h.1)
  descent : ∀ {ι E F₁} (h : Gal E F₁) (r : MatrixGaloisRep ι E), Sol E F₁ → Odd r.n → r.IsContinuousRep → r.Orth →
    (r.res h.1).Irred → Aut (W := W) (r.res h.1) → Aut (W := W) r
  artinCharacter_rank : ∀ {K} (χ : GG K →* ℂˣ) (L : TotallyRealSubfield), TrivOn χ L → W.rank (W.art χ) = 1
  artin : ∀ {F F₁ : TotallyRealSubfield} (I : Type) [Fintype I] (n : I → ℤ) (E : I → TotallyRealSubfield) (h : ∀ i, F ≤ E i)
    (χ : ∀ i, GG (E i) →* ℂˣ), (∀ i, TrivOn (χ i) F₁) →
    (∀ g : GG F, ∑ i, (n i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = 1) →
    W.par (W.one F) + ∑ i, (-n i).toNat • InduceFamily (h i) (W.par (W.art (χ i)))
      = ∑ i, (n i).toNat • InduceFamily (h i) (W.par (W.art (χ i)))

def FamilyTwistsEntireWithFunctionalEq {W : AutomorphicData} {K : TotallyRealSubfield} (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K) (φ : W.Fam K) : Prop :=
  ∀ τ ∈ W.T K n lam v₀, Nice (tensorFamily₂ (W.par τ) φ)

def ConverseTheoremPrimeRank (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (b : ℝ), (2 * n + 1).Prime → ∃ L : ℕ,
  ∀ (v₀ : TotallyRealFieldFinitePlace K) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (φ : W.Fam K), Dv v₀ 2 → (∀ v, Spread L (lam v)) →
    Datum n b φ → FamilyTwistsEntireWithFunctionalEq n lam v₀ φ → ∃ S : W.IsobaricSumRealShifts K, isobaricRank S = n ∧ ∀ v : TotallyRealFieldFinitePlace K, v ≠ v₀ →
      sup (isobaricParameter S (.inl v)) = sup (φ (.inl v)) ∧
      (Unr (φ (.inl v)) → isobaricParameter S (.inl v) = φ (.inl v)) ∧
      (Unlinked (isobaricParameter S (.inl v)) → isobaricParameter S (.inl v) = φ (.inl v))

def SelfDualPrimeRankBaseChange (W : AutomorphicData) : Prop := ∀ {F K : TotallyRealSubfield} (h : F ≤ K) (τ : W.Cusp F) (B : Finset ℕ),
  (W.rank τ).Prime → Odd (W.rank τ) → IsRegularAlgebraicOddRank τ → SD τ → (∀ ι, ι.l ∉ B → (W.gal ι τ).Irred) →
  ∃ τ' : W.Cusp K, W.rank τ' = W.rank τ ∧ IsRegularAlgebraicOddRank τ' ∧ SD τ' ∧
    ∀ ι, ι.l ∉ B → (W.gal ι τ').Iso ((W.gal ι τ).res h)

def TwistFamilyLocalParameters (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K),
  (2 * n + 1).Prime → Dv v₀ 2 → (∀ v, Spread 1 (lam v)) → ∀ τ ∈ W.T K n lam v₀,
    W.rank τ = 2 * n + 1 ∧ SD τ ∧ HasTrivialCentralCharacter τ ∧ IsSupercuspidalAt₃ τ v₀ ∧ ∀ v, reP (W.par τ) v =
      (.inl (decide (Odd n), 0), 0) ::ₘ
        Finset.univ.val.map fun i => (.inr (⟨2 * (lam v i - 1) + 2, by omega⟩, 0), 0)

def IrreducibleOnOpenSubgroups (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (τ : W.Cusp K) (ι : PrimeWithPadicComplexIso), (W.rank τ).Prime →
  Odd (W.rank τ) → IsRegularAlgebraicOddRank τ → SD τ → (W.gal ι τ).Irred →
  ∀ U : Subgroup (GG K), IsOpen (U : Set (GG K)) →
    ∀ V : Submodule ι.k (Fin (W.gal ι τ).n → ι.k),
      (∀ g ∈ U, ∀ w ∈ V, ((W.gal ι τ).ρ g).mulVec w ∈ V) → V = ⊥ ∨ V = ⊤

def PartialRankinSelbergProperty (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ), (2 * n + 1).Prime → ∃ L : ℕ,
  ∀ (v₀ : TotallyRealFieldFinitePlace K) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (S : W.IsobaricSumRealShifts K) (s₀ : ℝ), Dv v₀ 2 →
    (∀ v, Spread L (lam v)) → Unitary S → isobaricRank S = n →
    (∀ v : TotallyRealFieldFinitePlace K, v ≠ v₀ → IsTemperedParameter₂ (isobaricParameter S (.inl v))) → FamilyTwistsEntireWithFunctionalEq n lam v₀ (isobaricParameter S) → 0 ≤ s₀ → s₀ < 1 / 2 →
    (s₀ = 0 → ∃ᶠ v : TotallyRealFieldFinitePlace K in cofinite, NoPair (sat (isobaricParameter S (.inl v)))) →
    ∃ τ ∈ W.T K n lam v₀, ∀ f : ℂ → ℂ, Differentiable ℂ f → IsLam (tensorFamily₂ (W.par τ) (isobaricParameter S)) 1 f →
      f (1 / 2 + s₀) * (ParameterLFactorInv (tensorFamily₂ (W.par τ) (isobaricParameter S) (.inl v₀)) (1 / 2 + s₀) *
        ∏ v : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (tensorFamily₂ (W.par τ) (isobaricParameter S) (.inr v)) (1 / 2 + s₀)) ≠ 0

structure Hyp (W : AutomorphicData) : Prop where
  ff : FieldFacts
  br : Brauer
  lf : LocalFacts W
  af : AutFacts W
  gf : GalFacts W
  A : ConverseTheoremPrimeRank W
  B : SelfDualPrimeRankBaseChange W
  l11 : TwistFamilyLocalParameters W
  l12 : IrreducibleOnOpenSubgroups W
  l58 : PartialRankinSelbergProperty W

end SymmetricPowerDeduction
