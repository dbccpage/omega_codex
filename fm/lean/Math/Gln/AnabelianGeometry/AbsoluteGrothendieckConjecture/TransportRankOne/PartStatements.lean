import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivarianceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.EigenspaceShifts.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Statement

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Data {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) : Prop :=
  Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
    Bare p M.d M.e M.R act c up U M.T
def del {X : Ctx p} (M : Mod X) : Fin M.R → M.B := fun r => M.ab (M.b r)

def TransportedAction : Prop := ∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (y : Sym M M1) act c up U act1 c1 up1 U1,
    Data p M act c up U → Data p M1 act1 c1 up1 U1 →
    (∀ v ∈ M.V, dZ p (del p M) (M.D v) = th p (M.ab v) - 1) ∧
    (∀ Ψ Ψ' : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h),
      (∀ v ∈ M.V, Ψ.mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) = Ψ'.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) →
      Ψ = Ψ') ∧
    ∃ (Φ : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h)) (Φ' : Matrix (Fin M.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h))
      (U' : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
      (T' : Matrix (Fin M.R) (Fin M.R) (padicComplexPowerSeries p M.h)) (H : Subgroup (padicInertiaSubgroup p)),
      Φ * Φ' = 1 ∧ Φ' * Φ = 1 ∧
      (∀ v ∈ M.V, M1.D (y.φ v) = Φ.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) ∧
      (∀ r, ∑ r1, Φ r1 r * (th p (del p M1 r1) - 1) = psh p (latticeMapMatrix₂ p y.q) (th p (del p M r) - 1)) ∧
      Bare p M.d M.e M.R act c up U' T' ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (del p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (del p M) m)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (del p M) m = 0 → auxiliaryActionDatum p act U' σ m = th p (M.ab (y.u σ)) • auxiliaryActionDatum p act U σ m) ∧
      ∀ t1 u1, isLogHodgeTateDecomposition p M1.d M1.e c1 up1 t1 u1 →
        (Φ.map (iA p)).map (senDerivation₂ p M1.d M1.e c1 t1) + M1.T * Φ.map (iA p) =
          Φ.map (iA p) * T'.map (twistedSubstitutionCp p y.σ (latticeMapMatrix₂ p y.q))

def HeisenbergInvariantCharacterCommutator : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∀ (k : ℕ) (i0 l0 : Fin M.h),
    l0 < i0 → ∃ (k' : ℕ) (M' : Mod X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F), k ≤ k' ∧ M'.IsFull ∧
      M.IsModPowerKernel k' M'.V ∧ (∀ a, ψ a ^ p ^ k = 1) ∧ (∀ i, v i ∈ M.V ∧ M.ab (v i) = - Pi.single i 1) ∧
      (∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) ∧
      (∀ i, ψ (M'.ab (v i ^ p ^ k')) = 1) ∧
      ∀ i l, l < i → ψ (M'.ab (v i * v l * (v i)⁻¹ * (v l)⁻¹)) = if i = i0 ∧ l = l0 then eps p k else 1

def EigenvalueShiftOperators {g h h' R : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (β0 : (Fin h' → ℤ_[p]) → G.CC) (q : ℕ)
    (T : Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (δ : Fin R → PowerSeries G.CC)
    (C C' : Fin h → Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (cm : Fin h → Fin h → G.CC) : Prop :=
  (∀ a, β0 a = ∑ i, G.zp (a i) * β0 (Pi.single i 1)) ∧ (∀ a, β0 a ∈ G.FF) ∧
  (∀ a, ∃ a', β0 a' = β ((q : ℤ_[p]) • a)) ∧
  (∀ i j n, PowerSeries.coeff n (T i j) ∈ G.FF) ∧ (∀ i n, PowerSeries.coeff n (δ i) ∈ G.FF) ∧
  T.map PowerSeries.constantCoeff * T.map PowerSeries.constantCoeff = T.map PowerSeries.constantCoeff ∧
  (∀ i, C i * C' i = 1 ∧ C' i * C i = 1 ∧ Matrix.vecMul δ (C i) = δ ∧
    (∀ r r', Hol β0 (C i r r') ∧ Hol β0 (C' i r r') ∧ ∀ n, PowerSeries.coeff n (C i r r') ∈ G.FF) ∧
    (∀ w, δ ⬝ᵥ w = 0 → ThetaConnection T ((C i).mulVec w) =
      (C i).mulVec (ThetaConnection T w - (PowerSeries.C (β (Pi.single i 1)) * PowerSeries.X) • w)) ∧
    ∃ m, C i ^ q = es (- (q : G.CC) * β (Pi.single i 1)) • (1 : Matrix (Fin R) (Fin R) _) - Matrix.vecMulVec m δ) ∧
  ∀ i l, l < i → ∃ m, C i * C l = (PowerSeries.C (cm i l) : PowerSeries G.CC) • (C l * C i) - Matrix.vecMulVec m δ

def EigensectionsInKernelDelta {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC) (x : CC) :
    Submodule CC (Fin R → PowerSeries CC) := Submodule.span CC {w | IsEig β T x w ∧ δ ⬝ᵥ w = 0}

def EigenvalueShiftOperatorsExist : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∀ (k : ℕ) (i0 l0 : Fin M.h),
    l0 < i0 → ∃ (k' h' R : ℕ) (β0 : (Fin h' → ℤ_[p]) → z.G.CC) (T : Matrix (Fin R) (Fin R) (PowerSeries z.G.CC))
      (δ : Fin R → PowerSeries z.G.CC) (C C' : Fin M.h → Matrix (Fin R) (Fin R) (PowerSeries z.G.CC)),
      k ≤ k' ∧ EigenvalueShiftOperators p z.G z.β β0 (p ^ k') T δ C C'
        (fun i l => if i = i0 ∧ l = l0 then z.G.io (eps p k) else 1) ∧
      ∀ x, z.Cl x → Module.finrank z.G.CC (EigensectionsInKernelDelta p β0 T δ x) = z.m x

def CupProductMultipleIsCoboundary : Prop := ∀ (g h h' R k m : ℕ) (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC)
    (β0 : (Fin h' → ℤ_[p]) → G.CC) (T : Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (δ : Fin R → PowerSeries G.CC)
    (C C' : Fin h → Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (ψ : Fin h → Fin h → ℤ_[p])
    (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (x : G.CC)
    (P : Fin h → isometricAutFixing L → ℤ_[p]),
    (∀ a, β a = ∑ i, G.zp (a i) * β (Pi.single i 1)) → Function.Injective β → (∀ a, β a ∈ G.FF) →
    EigenvalueShiftOperators p G β β0 (p ^ k) T δ C C' (fun i l => G.io (eps p k) ^ (PadicInt.toZModPow k (ψ i l)).val) →
    Module.finrank G.CC (EigensectionsInKernelDelta p β0 T δ x) = m → 0 < m → (∀ i, GaussFieldAbelConverse.Hom L (P i)) →
    (∀ σ : isometricAutFixing L, σ.1 x - x = β fun i => P i σ) →
    ∃ n : isometricAutFixing L → ZMod (p ^ k), factorsThroughFiniteQuotient L n ∧
      ∀ σ τ, n τ - n (σ * τ) + n σ = (m : ZMod (p ^ k)) * cupCochainModPow (G.ext hL) k ψ P σ τ

def Bd {h : ℕ} (f : padicComplexPowerSeries p h) : Prop := ∃ C : ℝ, ∀ I, ‖MvPowerSeries.coeff I f‖ ≤ C
def HasGrowthOrderLeOne {h : ℕ} (f : padicComplexPowerSeries p h) : Prop :=
  ConvergesOnOpenPolydisc₂ p f ∧ ∃ (n1 : ℕ) (c : ℝ), ∀ n, n1 ≤ n → polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p n) f ≤ (p : ℝ) ^ ((n : ℝ) + c)
def auxiliaryDerivationDatum {h : ℕ} (c : padicRationalSpace p h →+ ℂ_[p]) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  ∑ i, MvPowerSeries.C (c (Pi.single i 1)) * invariantDerivationPadicComplex p i f
def fib {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p]) (σ : padicInertiaSubgroup p)
    (v : Fin R → ℂ_[p]) : Fin R → ℂ_[p] :=
  ((U σ).map fun f => evZ p ζ (iA p f)).mulVec fun r => σ • v r
def HasWeightZeroValues {h R : ℕ} (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (m : Fin R → padicIntMvPowerSeries p h) : Prop :=
  ∀ ζ, IsPrimePowerTorsionPoint p ζ → (T.map (evZ p ζ)).mulVec (fun r => evZ p ζ (iA p (m r))) = 0

def PowerSeriesDivisionStep : Prop := 3 ≤ p → ∀ h : ℕ,
    (∀ f : padicComplexPowerSeries p h, Bd p f → ConvergesOnOpenPolydisc₂ p f ∧ (∀ i, Bd p (invariantDerivationPadicComplex p i f)) ∧ (∀ g, Bd p g → Bd p (f + g) ∧ Bd p (f * g)) ∧
      (∀ g, HasGrowthOrderLeOne p g → HasGrowthOrderLeOne p (f * g)) ∧ ((∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ f = 0) → f = 0)) ∧
    (∀ f g : padicComplexPowerSeries p h, HasGrowthOrderLeOne p f → HasGrowthOrderLeOne p g → HasGrowthOrderLeOne p (f + g)) ∧ (∀ i : Fin h, HasGrowthOrderLeOne p (logOneAddX₂ p i)) ∧
    (∀ f : padicComplexPowerSeries p h, HasGrowthOrderLeOne p f → (∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ f = 0) →
      ∃ b : Fin h → padicComplexPowerSeries p h, (∀ i, Bd p (b i)) ∧ f = ∑ i, logOneAddX₂ p i * b i) ∧
    ∀ b : Fin h → padicComplexPowerSeries p h, (∀ i, Bd p (b i)) → ∑ i, logOneAddX₂ p i * b i = 0 → b = 0

def SenMatrixOnTorsionFibre : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ ζ : Fin (d + 1 + e) → ℂ_[p], IsPrimePowerTorsionPoint p ζ →
    (∃ (H : Subgroup (padicInertiaSubgroup p)) (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ l, w l ≤ 1 ∧ (T.map (evZ p ζ)).mulVec (v l) = (w l : ℂ_[p]) • v l ∧
        ∀ σ ∈ H, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) ∧
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (m : ℕ) (E : Matrix (Fin R) (Fin m) ℂ_[p])
      (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
      Function.Injective E.mulVec → T.map (evZ p ζ) * E = 0 →
      (∀ σ ∈ H, ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc σ) r j) →
      (∀ v : Fin R → ℂ_[p], (∀ σ ∈ H, ∃ a, chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ v - v = E.mulVec a) →
        ∃ a, v = E.mulVec a) ∧
      ∀ Ω : Matrix (Fin m) (Fin m) ℂ_[p],
        (∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) ^ 2 • (cc σ * Ω.map fun a => σ • a) = Ω * cc σ) → Ω = 0

def GenericOrGeneratorStatement : Prop := ∀ (h : ℕ) (g : padicIntMvPowerSeries p h), g ≠ 0 → ∃ ζ : Fin h → ℂ_[p], IsPrimePowerTorsionPoint p ζ ∧ ∀ i : Fin h,
    ∀ᶠ n : ℕ in atTop, evZ p (Function.update ζ i (ζ i * eps p n)) (iA p g) ≠ 0

def UnramifiedNormWeightZero : Prop := ∀ (X : Ctx p) (M : Mod X) (y : X.F),
    ((∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∃ hy : y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨y, hy⟩ = 0) →
      y ∈ M.V ∧ M.ab y = 0 ∧ dZ p (del p M) (M.D y) = 0 ∧ HasWeightZeroValues p M.T (M.D y)) ∧
    (y ∈ M.V → M.ab y = 0 → M.D y = 0 → ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∀ l, IsHom p W l → l y = 0)

def Flat {d e R m : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (u : Fin e → padicComplexPowerSeries p (d + 1 + e)) (E : Matrix (Fin R) (Fin m) (padicIntMvPowerSeries p (d + 1 + e)))
    (La : Matrix (Fin m) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (g : padicIntMvPowerSeries p (d + 1 + e))
    (a : Fin (d + 1) → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (a' : Fin e → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (C : Fin (d + 1) → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  0 < m ∧ g ≠ 0 ∧ La * E = g • (1 : Matrix (Fin m) (Fin m) _) ∧ (∀ j r r', Bd p (C j r r')) ∧
  (E.map (iA p)).map (senDerivation₂ p d e c t) + T * E.map (iA p) = ∑ j, t j • a j + ∑ l, u l • a' l ∧
  (∀ j, iA p g • a j = E.map (iA p) * C j) ∧
  ∀ j k, iA p g • (C j).map (auxiliaryDerivationDatum p (c k)) - auxiliaryDerivationDatum p (c k) (iA p g) • C j -
    (iA p g • (C k).map (auxiliaryDerivationDatum p (c j)) - auxiliaryDerivationDatum p (c j) (iA p g) • C k) + (C k * C j - C j * C k) = 0

def TransportFlatness : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    ∀ m0, m0 ≠ 0 → dZ p δ m0 = 0 → HasWeightZeroValues p T m0 → ∀ t u, isLogHodgeTateDecomposition p d e c up t u →
    ∃ (m : ℕ) (E : Matrix (Fin R) (Fin m) (padicIntMvPowerSeries p (d + 1 + e))) (La : Matrix (Fin m) (Fin R) _) (g : _) (a : _)
      (a' : _) (C : _), (∀ j, dZ p δ (fun r => E r j) = 0) ∧ Flat p c T t u E La g a a' C

def CoefficientwiseDerivation₂ {CC : Type} [Field CC] (D : CC → CC) (f : PowerSeries CC) : PowerSeries CC :=
  PowerSeries.mk fun n => D (PowerSeries.coeff n f)

def DerivationStep : Prop := ∀ (g h : ℕ) (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (L : Subfield G.CC) (x0 : G.CC)
    (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin g → G.CC → G.CC), isLogDerivations (G.ext hL) D →
    (∀ a, β a = ∑ i, G.zp (a i) * β (Pi.single i 1)) → (∀ a, β a ∈ G.FF) →
    (∀ (f : padicComplexPowerSeries p h) (c : Fin g → (padicRationalSpace p h →+ ℂ_[p])), (∀ j, Continuous (c j)) → β = beta p G.io G.θ c →
      (∀ n, PowerSeries.coeff n (onS G.io β f) ∈ G.FF) ∧ ∀ k, CoefficientwiseDerivation₂ (D k) (onS G.io β f) =
        PowerSeries.C (G.θ k) * PowerSeries.X * onS G.io β (auxiliaryDerivationDatum p (c k) f)) ∧
    ∀ (x : G.CC) (f : PowerSeries G.CC), (∀ σ : isometricAutFixing L, Eqv β x (σ.1 x)) → Hol β f →
      (∀ n, PowerSeries.coeff n (es (-x) * f) ∈ L) → ∀ k, Hol β (es x * CoefficientwiseDerivation₂ (D k) (es (-x) * f)) ∧
      ∀ (ψ : AddChar (Fin h → ℤ_[p]) G.CC) (n : ℕ), Tors β ψ → (∀ a, ψ a ^ p ^ n = 1) →
        (∀ (σ : isometricAutFixing L) a, σ.1 x = x + β a → σ.1 (val β ψ f) = ψ a * val β ψ f) ∧ val β ψ f ^ p ^ n ∈ L ∧
        (val β ψ f = 0 → val β ψ (es x * CoefficientwiseDerivation₂ (D k) (es (-x) * f)) = 0) ∧
        D k (val β ψ f ^ p ^ n) * val β ψ f =
          (p : G.CC) ^ n * val β ψ f ^ p ^ n * val β ψ (es x * CoefficientwiseDerivation₂ (D k) (es (-x) * f))

def TransportAuxiliaryImplication : Prop := TorsionTranslationRingHom p → PowerSeriesDivisionStep p
def TorsionFibreReduction : Prop := GaussFieldAbelConverse.TateTwistH1VanishingCp → TorsionTranslationRingHom p → SenMatrixOnTorsionFibre p
def TransportGenerationReduction : Prop := GenusZeroDataExist p → TorsionTranslationRingHom p → GenericOrGeneratorStatement p
def UnramifiedNormReduction : Prop := GenusZeroDataExist p → TorsionTranslationRingHom p → SenMatrixOnTorsionFibre p → UnramifiedNormWeightZero p
def TransportFlatnessReduction : Prop := TorsionTranslationRingHom p → PowerSeriesDivisionStep p → SenMatrixOnTorsionFibre p → TransportFlatness p
def TransportDerivationReduction : Prop := FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → EtaBoundByIndex p → EtaExistsUnique p → GaussFieldAbelConverse.IntegralGeneratorDifferentBound → DerivationStep p
def S0_Of : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → EtaExistsUnique p → GaussFieldAbelConverse.EtaFormProperties → TorsionTranslationRingHom p →
  TransportedAction p → PowerSeriesDivisionStep p → GenericOrGeneratorStatement p → UnramifiedNormWeightZero p → TransportFlatness p → DerivationStep p → NoUniversalUnramifiedNorm p

def TransportedActionReduction : Prop := galoisDataGivesSenOperator → SenCommutesTwistedEquivariantMap p → TransportedAction p
def TR_Of : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → SecAuxiliaryStatement p → ClassesOfPoint p → EtaExistsUnique p → EtaEmbeddingNaturality p →
  TransportedAction p → TransportPreservesMultiplicity p
def Pair_Of : Prop := GenusZeroDataExist p → EmbeddingStatement p → ClassesOfPoint p → StepProperties p → GaussFieldAbelConverse.TateTwistH1VanishingCp → TransportPreservesMultiplicity p → TransportsAndPairsExist p
def Cof_Of : Prop := GenusZeroDataExist p → NoUniversalUnramifiedNorm p → CofinalityStatement p
def HeisenbergInvariantCharacterReduction : Prop := GenusZeroDataExist p → NoUniversalUnramifiedNorm p → HeisenbergInvariantCharacterCommutator p
def HeisenbergOperatorsReduction : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → ClassesEqOnTorsionTranslates p → TwistedActionsDiscIdentity p → KernelClassesInvariant p →
  TransportsAndPairsExist p → TransportedAction p → TorsionTranslationRingHom p → HeisenbergInvariantCharacterCommutator p → EigenvalueShiftOperatorsExist p
def CupProductCoboundaryReduction : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → EtaBoundByIndex p → GaussFieldAbelConverse.ExtensionStatement → CupProductMultipleIsCoboundary p
def R1_Of : Prop := GenusZeroDataExist p → EtaExistsUnique p → ClassesOfPoint p → GaussFieldAbelConverse.ExtensionStatement → GaussFieldAbelConverse.KummerStatement → GaussFieldAbelConverse.EtaFormProperties →
  EigenvalueShiftOperatorsExist p → CupProductMultipleIsCoboundary p → LevelEtaRankOne p

end
end AbsoluteGrothendieck.TransportRankOne
