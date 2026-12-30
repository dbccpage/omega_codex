import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.MultiplicativeGroupExample.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenOperatorRankOne.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev rankOneBaseCp : W4Base p ℂ_[p] (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) := AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p

abbrev multFormalGroupData (hp3 : 3 ≤ p) : LeafData (rankOneBaseCp p) := rankOneLeafData (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3)

abbrev multFormalGroupFunctions (hp3 : 3 ≤ p) : leafFunctionData (rankOneBaseCp p) (multFormalGroupData p hp3) :=
  multiplicativeLeaf (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3) (multiplicativeFormalGroupLeaf p hp3)

abbrev padicIntSeries : Type := MvPowerSeries (Fin 1) ℤ_[p]

def isOneModPow (m : ℕ) (a : ℤ_[p]) : Prop := (p : ℤ_[p]) ^ m ∣ a - 1

def padicSeriesMaxIdeal : Ideal (padicIntSeries p) := Ideal.span {MvPowerSeries.C (p : ℤ_[p]), MvPowerSeries.X 0}

def binomialSubstPadicInt (a : ℤ_[p]) (f : padicIntSeries p) : padicIntSeries p :=
  MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1) f

def padicSeriesEval (x : ℂ_[p]) (f : padicIntSeries p) : ℂ_[p] :=
  ∑' k : ℕ, (rankOneBaseCp p).ι (MvPowerSeries.coeff (Finsupp.single 0 k) f) * x ^ k

def cocycleFibre {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (ζ : ℂ_[p]) (a : ℤ_[p]) :
    Matrix (Fin R) (Fin R) ℂ_[p] :=
  (U a).map (padicSeriesEval p (ζ - 1))

def cocycleDerivFibre {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (ζ : ℂ_[p]) (a : ℤ_[p]) :
    Matrix (Fin R) (Fin R) ℂ_[p] :=
  (U a).map fun f => padicSeriesEval p (ζ - 1) (MvPowerSeries.pderiv (R := ℤ_[p]) (0 : Fin 1) f)

def cocycleFirstJetAction {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (ζ : ℂ_[p]) (a : ℤ_[p]) :
    Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) ℂ_[p] :=
  Matrix.fromBlocks (cocycleFibre p U ζ a) 0 (cocycleDerivFibre p U ζ a) ((rankOneBaseCp p).ι a • cocycleFibre p U ζ a)

def isGammaModuleCocycle (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) : Prop :=
  1 ≤ m0 ∧ U 1 = 1 ∧
  (∀ a b, isOneModPow p m0 a → isOneModPow p m0 b → U (a * b) = U a * (U b).map (binomialSubstPadicInt p a)) ∧
  (∀ k : ℕ, ∃ N : ℕ, ∀ a, isOneModPow p m0 a → isOneModPow p N a →
    ∀ i j, U a i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j ∈ padicSeriesMaxIdeal p ^ k) ∧
  (∀ (n : ℕ) (ζ : ℂ_[p]), ζ ^ (p ^ n) = 1 → ∃ N : ℕ, m0 ≤ N ∧ n ≤ N ∧
    ∀ a, isOneModPow p N a →
      (cocycleFibre p U ζ a - 1) * (cocycleFibre p U ζ a - (rankOneBaseCp p).ι a • 1) = 0 ∧
      (cocycleFirstJetAction p U ζ a - 1) * (cocycleFirstJetAction p U ζ a - (rankOneBaseCp p).ι a • 1) *
        (cocycleFirstJetAction p U ζ a - (rankOneBaseCp p).ι a ^ 2 • 1) = 0)

def cocycleBaseChangeCp {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p]) :
    Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS :=
  (U a).map (MvPowerSeries.map (rankOneBaseCp p).ι)

abbrev cyclotomicCharPadicInt (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) : ℤ_[p] := (((rankOneBaseCp p).chi σ : ℤ_[p]ˣ) : ℤ_[p])

def isCocycleSenDeriv {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) : Prop :=
  ∀ i j (I : Fin 1 →₀ ℕ), Tendsto (fun a : ℤ_[p] => ((rankOneBaseCp p).ι (a - 1))⁻¹ *
      (rankOneBaseCp p).ι (MvPowerSeries.coeff I (U a i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j)))
    (𝓝[≠] 1) (𝓝 (MvPowerSeries.coeff I (T i j)))

def senModuleMatchesCocycle (hp3 : 3 ≤ p) {R : ℕ} (m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3)) : Prop :=
  ∃ hR : D.R = R, (∀ σ ∈ D.H, isOneModPow p m0 (cyclotomicCharPadicInt p σ)) ∧
    (∀ σ ∈ D.H, ∀ i j, D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) =
      cocycleBaseChangeCp p U (cyclotomicCharPadicInt p σ) i j) ∧
    isCocycleSenDeriv p U fun i j => D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j)

def senModuleOfCocycle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U →
    ∃ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), senModuleMatchesCocycle p hp3 m0 U D

def hodgeTateGammaModuleLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U →
    ∃ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), senModuleMatchesCocycle p hp3 m0 U D ∧
      ∃ C C' : Matrix (Fin D.R) (Fin D.R) (rankOneBaseCp p).PS,
      ∃ N : leafBundle (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3),
        leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

def binomialSubstBase (a : ℤ_[p]) (f : (rankOneBaseCp p).PS) : (rankOneBaseCp p).PS :=
  (MvPowerSeries.subst (fun _ : Fin 1 => (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 : MvPowerSeries (Fin 1) ℂ_[p]))
    (f : MvPowerSeries (Fin 1) ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p])

def cocycleVectorAction {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p])
    (v : Fin R → (rankOneBaseCp p).PS) : Fin R → (rankOneBaseCp p).PS :=
  (cocycleBaseChangeCp p U a).mulVec fun i => binomialSubstBase p a (v i)

def NearIdentityPowerExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U →
    ∃ a0 : ℤ_[p], a0 ≠ 1 ∧ isOneModPow p m0 a0 ∧ isOneModPow p 2 a0 ∧
      (∀ i j, U a0 i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j ∈ padicSeriesMaxIdeal p ^ 2) ∧
      ∃ c : ℕ, ∀ n : ℕ, ∀ v : Fin R → (rankOneBaseCp p).PS,
        (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)) →
        vectorGaussNorm (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) (cocycleVectorAction p U (a0 ^ p ^ (n + c)) v - v) ≤
          ((p : ℝ) ^ 2)⁻¹ * vectorGaussNorm (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) v

def cocycleDerivExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U →
    ∃ T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS,
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
      isCocycleSenDeriv p U T ∧ ∃ c : ℝ, ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ i j,
        (rankOneBaseCp p).snorm ((multFormalGroupFunctions p hp3).jt n (T i j)) ≤ (p : ℝ) ^ ((n : ℝ) + c)

def diffQuotNormConvergence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS,
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    isCocycleSenDeriv p U T → ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ a in 𝓝[≠] (1 : ℤ_[p]), ∀ i j,
      polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n)
        (MvPowerSeries.C ((rankOneBaseCp p).ι (a - 1))⁻¹ *
          (cocycleBaseChangeCp p U a - 1) i j - T i j) ≤ ε

def binomialSubstDerivLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (f : (rankOneBaseCp p).PS) (I : Fin 1 →₀ ℕ),
    Tendsto (fun a : ℤ_[p] => ((rankOneBaseCp p).ι (a - 1))⁻¹ * MvPowerSeries.coeff I
        (binomialSubstBase p a f - f))
      (𝓝[≠] 1) (𝓝 (MvPowerSeries.coeff I ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f)))

def cocycleDerivCommutes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS,
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    isCocycleSenDeriv p U T → ∀ σ, isOneModPow p m0 (cyclotomicCharPadicInt p σ) →
      cocycleBaseChangeCp p U (cyclotomicCharPadicInt p σ) * T.map ((multFormalGroupFunctions p hp3).act σ) =
        (cocycleBaseChangeCp p U (cyclotomicCharPadicInt p σ)).map (fun f => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) +
          T * cocycleBaseChangeCp p U (cyclotomicCharPadicInt p σ)

def torsionNormalFormExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS,
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) →
    isCocycleSenDeriv p U T → ∃ n1 : ℕ, (multFormalGroupData p hp3).n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p (rankOneBaseCp p).h) ℂ_[p], (∀ t ∈ (rankOneBaseCp p).T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map (rankOneBaseCp p).E + T.map (fun f => taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)

def invariantDerivNormLe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ), (multFormalGroupData p hp3).n0 ≤ n →
    ∀ x ∈ (rankOneBaseCp p).A n ⊤,
      (rankOneBaseCp p).snorm ((multFormalGroupFunctions p hp3).dA n x) ≤ (p : ℝ) * (rankOneBaseCp p).snorm x

def oneSubDivPow (k : ℕ) (a : ℤ_[p]) : ℤ_[p] :=
  haveI := Classical.propDecidable ((p : ℤ_[p]) ^ k ∣ 1 - a)
  if h : (p : ℤ_[p]) ^ k ∣ 1 - a then h.choose else 0

def kummerCocycle (k : ℕ) (a : ℤ_[p]) : Matrix (Fin 1) (Fin 1) (padicIntSeries p) :=
  fun _ _ => padicBinomialSeries₂ (RingHom.id ℤ_[p]) (oneSubDivPow p k a)

def kummerModuleProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ), 1 ≤ k →
    isGammaModuleCocycle p 1 k (kummerCocycle p k) ∧
    ∀ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3), senModuleMatchesCocycle p hp3 k (kummerCocycle p k) D →
    ∀ (C C' : Matrix (Fin D.R) (Fin D.R) (rankOneBaseCp p).PS)
      (N : leafBundle (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3)), leafBundleRealizesSenData D C C' N →
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∃ w ∈ idempotentBundleSections (N.B.e r) r, w ≠ 0 ∧
        N.B.na w = (MvPowerSeries.C (-((p : ℂ_[p]) ^ k)⁻¹) : (rankOneBaseCp p).PS) • w) ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ y ∈ leafClassLattice (rankOneBaseCp p), ∀ w ∈ idempotentBundleSections (N.B.e r) r,
        N.B.na w = (MvPowerSeries.C y : (rankOneBaseCp p).PS) • w → w = 0)

def kummerSenModuleExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ), 1 ≤ k →
    ∃ D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3),
    ∃ C C' : Matrix (Fin D.R) (Fin D.R) (rankOneBaseCp p).PS,
    ∃ N : leafBundle (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3),
      senModuleMatchesCocycle p hp3 k (kummerCocycle p k) D ∧ leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∃ w ∈ idempotentBundleSections (N.B.e r) r, w ≠ 0 ∧
        N.B.na w = (MvPowerSeries.C (-((p : ℂ_[p]) ^ k)⁻¹) : (rankOneBaseCp p).PS) • w) ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ y ∈ leafClassLattice (rankOneBaseCp p), ∀ w ∈ idempotentBundleSections (N.B.e r) r,
        N.B.na w = (MvPowerSeries.C y : (rankOneBaseCp p).PS) • w → w = 0)

end

end AbsoluteGrothendieck.SenOperatorRankOne.Stmt
