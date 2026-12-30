import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement

namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LeafExists : Prop := ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G), W4Norm S → S.sDom → scholzeWeinsteinLeafExists S

def toV {h : ℕ} (a : Fin h → ℤ_[p]) : padicRationalSpace p h := fun i => (a i : ℚ_[p])
def beta {CC : Type} [Field CC] {h n : ℕ} (io : ℂ_[p] →+* CC) (t : Fin n → CC)
    (c : Fin n → (padicRationalSpace p h →+ ℂ_[p])) (a : Fin h → ℤ_[p]) : CC := ∑ j, t j * io (c j (toV p a))
def dZ {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (m : Fin R → padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h := ∑ r, m r * (th p (δ r) - 1)
def groupInversionSubst {h : ℕ} (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin h => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (-Pi.single i 1)) - 1) f
def shift {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h := fun I =>
  ∑' J : Fin h →₀ ℕ, MvPowerSeries.coeff J f *
    ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * (ζ i - 1) ^ (J i - I i) * ζ i ^ I i

def Split {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : Fin R → CC) (w : Fin R → Fin R → PowerSeries CC) : Prop :=
  (∀ i j, Hol β (T i j)) ∧
  (∃ C : Matrix (Fin R) (Fin R) (PowerSeries CC), (∀ i j, Hol β (C i j)) ∧
    (1 - T) * T = (PowerSeries.X : PowerSeries CC) • C) ∧
  (∀ i, IsEig β T (x i) (w i)) ∧
  ∃ A1 A2 : Matrix (Fin R) (Fin R) (PowerSeries CC), (∀ i j, Hol β (A1 i j) ∧ Hol β (A2 i j)) ∧
    T = (Matrix.of w).transpose * A1 ∧
    (PowerSeries.X : PowerSeries CC) • (1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) = (Matrix.of w).transpose * A2

open Classical in
def EigBasis {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : Fin R → CC) (w : Fin R → Fin R → PowerSeries CC) : Prop :=
  Split p β T x w ∧ (Matrix.of w).det ≠ 0 ∧
  (∀ r, 0 < r → ∀ v v' : Fin R → PowerSeries CC, (∀ i, IsHolomorphicOverRadius β r (v i)) → (∀ i, IsHolomorphicOverRadius β r (v' i)) →
    v - T.mulVec v = (PowerSeries.X : PowerSeries CC) • v' →
    ∃ f : Fin R → PowerSeries CC, (∀ i, IsHolomorphicOverRadius β r (f i)) ∧ v = ∑ i, f i • w i) ∧
  (∀ ψ : AddChar (Fin h → ℤ_[p]) CC, Tors β ψ → ∀ la : Fin R → CC, (∀ r, ∑ i, la i * val β ψ (w i r) = 0) →
    (∀ r, ∑ i, la i * val β ψ (CompatibilityTheory.PowerSeries.derivative CC (w i r) - PowerSeries.C (x i) * w i r) = 0) → la = 0) ∧
  ∀ y : CC, Eig β T y = Submodule.span CC {v | ∃ i, Eqv β (x i) y ∧ v = es (y - x i) • w i} ∧
    (∀ v, v ∈ Eig β T y ↔ IsEig β T y v) ∧ FiniteDimensional CC (Eig β T y) ∧
    Module.finrank CC (Eig β T y) = (Finset.univ.filter fun i => Eqv β (x i) y).card

def GenusZeroDataExist : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  (∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c0 : Fin n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → Good p ρ) ∧
  ∀ X : Ctx p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : Mod X, M.V = V ∧ M.IsFull) ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsMod X V d e R b ab D T) ∧
    ∀ M : Mod X, 2 ≤ M.R ∧ Nonempty (Pt M) ∧ (∀ A : Arith X, M.IsFull → ∃ z : Pt M, z.Alg A) ∧
      (∀ (M' : Mod X), M'.V ≤ M.V → M'.IsFull →
        ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) ∧
      ∀ z : Pt M, (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

def EmbeddingStatement : Prop := ∀ (g g' : ℕ) (G : GaussField₂ p g) (G' : GaussField₂ p g') (σ : padicAbsGaloisGroup p) (N : Matrix (Fin g') (Fin g) ℂ_[p])
    (N' : Matrix (Fin g) (Fin g') ℂ_[p]), (∀ l k, ‖N l k‖ ≤ 1) → (∀ k l, ‖N' k l‖ ≤ 1) → N' * N = 1 →
    (∃ φ : G.CC →+* G'.CC, (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (G.io a) = G'.io (σ • a)) ∧
      (∀ k, φ (G.θ k) = ∑ l, G'.θ l * G'.io (N l k)) ∧ (N * N' = 1 → Function.Surjective φ)) ∧
    ∀ (g0 : ℕ) (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin g) (ψ : G0.CC →+* G.CC) (φ0 : G0.CC →+* G'.CC),
      (∀ a, ‖ψ a‖ = ‖a‖) → (∀ a, ψ (G0.io a) = G.io a) → (∀ j, ψ (G0.θ j) = G.θ (ι j)) →
      (∀ a, ‖φ0 a‖ = ‖a‖) → (∀ a, φ0 (G0.io a) = G'.io (σ • a)) →
      (∀ j, φ0 (G0.θ j) = ∑ l, G'.θ l * G'.io (N l (ι j))) →
      ∃ φ : G.CC →+* G'.CC, (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (ψ a) = φ0 a) ∧
        (∀ k, φ (G.θ k) = ∑ l, G'.θ l * G'.io (N l k)) ∧ (N * N' = 1 → Function.Surjective φ)

def BaseStatement : Prop := 3 ≤ p → ∀ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up → ∀ (g : ℕ) (G : GaussField₂ p g) (ι : Fin (d + 1) ↪ Fin g),
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : MulSemiringAction Γ G.CC)
      (S : W4Base p G.CC Γ) (O : openImageBaseOver d e act c up S),
      O.io = G.io ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables ∧ S.F' = G.FF ∧
      (∀ j, S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) = G.θ (ι j) / G.θ (ι 0)) ∧
      (∀ (γ : Γ) k, γ • G.θ k = G.θ k) ∧
      ∀ (σ : RingAut G.CC) (u : padicInertiaSubgroup p), u ∈ O.res.range → G.IsIsometricAutomorphismOver σ u → ∃ γ : Γ, O.res γ = u ∧ ∀ a, γ • a = σ a

def EtaExistsUnique : Prop := ∀ (g h : ℕ) (G : GaussField₂ p g),
    (∀ (P : G.De → Fin h → ℤ_[p]) (ζ ζ' : Fin h → Fin g → G.CC), G.IsEtaFormOf P ζ → G.IsEtaFormOf P ζ' → ζ = ζ') ∧
    (∀ P : G.De → Fin h → ℤ_[p], G.IsContinuousHomOnOpenSubgroup P → G.IsEtaFormOf P (G.hy P) ∧
      (∀ P', G.HoldsOnOpenGaussSubgroup (fun σ => P' σ = P σ) → G.IsContinuousHomOnOpenSubgroup P' ∧ G.hy P' = G.hy P) ∧
      (∀ P', G.IsContinuousHomOnOpenSubgroup P' → G.IsContinuousHomOnOpenSubgroup (P + P') ∧ G.hy (P + P') = G.hy P + G.hy P') ∧
      (∀ (h' : ℕ) (π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h' → ℤ_[p])), G.IsContinuousHomOnOpenSubgroup (fun σ => π (P σ)) ∧
        ∀ i k, G.hy (fun σ => π (P σ)) i k = ∑ i', G.zp (π (Pi.single i' 1) i) * G.hy P i' k) ∧
      ∃ (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC) (_ : GaussFieldAbelConverse.GenOver G.FF L x F)
        (j : isometricAutFixing L → G.De), (∀ σ, (j σ).1 = σ.1) ∧ ∀ i, GaussFieldAbelConverse.Hom L fun σ => P (j σ) i) ∧
    ∀ (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x F),
      (∃ D, isLogDerivations (G.ext hL) D) ∧
      ∀ (j : isometricAutFixing L → G.De) (P : G.De → Fin h → ℤ_[p]), (∀ σ, (j σ).1 = σ.1) →
        (∀ i, GaussFieldAbelConverse.Hom L fun σ => P (j σ) i) → G.IsContinuousHomOnOpenSubgroup P ∧ ∀ D, isLogDerivations (G.ext hL) D → ∀ i k,
          G.hy P i k * G.θ k = GaussFieldAbelConverse.eta (G.ext hL) (fun n => G.io (eps p n)) D (fun σ => P (j σ) i) k

def EtaEmbeddingNaturality : Prop := ∀ (g g' h : ℕ) (G : GaussField₂ p g) (G' : GaussField₂ p g') (σ : padicAbsGaloisGroup p)
    (N : Matrix (Fin g') (Fin g) ℂ_[p]) (φ : G.CC →+* G'.CC), (∀ a, ‖φ a‖ = ‖a‖) →
    (∀ a, φ (G.io a) = G'.io (σ • a)) → (∀ k, φ (G.θ k) = ∑ l, G'.θ l * G'.io (N l k)) →
    (∃ π : G'.De → G.De, ∀ τ a, φ ((π τ).1 a) = τ.1 (φ a)) ∧
    ∀ π : G'.De → G.De, (∀ τ a, φ ((π τ).1 a) = τ.1 (φ a)) → ∀ P : G.De → Fin h → ℤ_[p], G.IsContinuousHomOnOpenSubgroup P →
      G'.IsContinuousHomOnOpenSubgroup (fun τ => P (π τ)) ∧ ∀ i l, G'.io (chi p σ) * G'.hy (fun τ => P (π τ)) i l =
        ∑ k, φ (G.hy P i k) * G'.io (N l k)

def FunAuxiliaryStatement : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : (Fin h → ℤ_[p]) → CC), (∀ a, ‖io a‖ = ‖a‖) →
    (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) →
    (∀ r, 0 < r → ∀ f g, IsHolomorphicOverRadius β r f → IsHolomorphicOverRadius β r g → IsHolomorphicOverRadius β r (f + g) ∧ IsHolomorphicOverRadius β r (f * g) ∧
      IsHolomorphicOverRadius β r (CompatibilityTheory.PowerSeries.derivative CC f) ∧ ∀ r', 0 < r' → r' ≤ r → IsHolomorphicOverRadius β r' f) ∧
    (∀ ψ : AddChar (Fin h → ℤ_[p]) CC, Tors β ψ → (∃ r0 : ℝ, ∀ r, r0 ≤ r → ∀ T g, Rep β r 0 T g →
        ∑ a ∈ T, ψ a * PowerSeries.constantCoeff (g a) = 0) ∧
      (∀ f, Hol β f → ValAt β ψ f (val β ψ f)) ∧
      (∀ f g, Hol β f → Hol β g → val β ψ (f + g) = val β ψ f + val β ψ g ∧
        val β ψ (f * g) = val β ψ f * val β ψ g) ∧
      (∀ c, val β ψ (PowerSeries.C c) = c) ∧ val β ψ PowerSeries.X = 0 ∧ ∀ a, val β ψ (es (β a)) = ψ a) ∧
    (∀ (r : ℝ) (n : ℕ) (y : Fin n → CC) (g : Fin n → PowerSeries CC), 0 < r → (∃ a : CC, ‖a‖ = r) →
      (∀ i, Conv r (g i)) → (∀ i j, i ≠ j → expConvergenceRadius p < r * ‖y i - y j‖) → ∑ i, es (y i) * g i = 0 → g = 0) ∧
    (∀ (r : ℝ) (y : CC), 0 < r → r * ‖y‖ < expConvergenceRadius p → Conv r (es y)) ∧
    (∀ f, Hol β f → val β 1 f = PowerSeries.constantCoeff f) ∧
    (∀ f, Hol β f → (∀ ψ, Tors β ψ → val β ψ f = 0) → ∃ g, Hol β g ∧ f = PowerSeries.X * g) ∧
    (∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (es y * f) → Eqv β 0 y) ∧
    (∀ (y : CC) (f g : PowerSeries CC), g ≠ 0 → CompatibilityTheory.PowerSeries.derivative CC f * g - f * CompatibilityTheory.PowerSeries.derivative CC g =
      PowerSeries.C y * (f * g) → ∃ c : CC, f = PowerSeries.C c * es y * g) ∧
    (∀ a, onZ io β (th p a) = es (β a)) ∧
    ∀ f : padicComplexPowerSeries p h, (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r) → Hol β (onS io β f) ∧
      ∀ (ψ : AddChar (Fin h → ℤ_[p]) CC) (ζ : Fin h → ℂ_[p]), Tors β ψ → (∀ i, ψ (Pi.single i 1) = io (ζ i)) →
        val β ψ (onS io β f) = io (MvPowerSeries.constantCoeff (shift p ζ f))

def IndependenceStatement : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : (Fin h → ℤ_[p]) → CC), (∀ a, ‖io a‖ = ‖a‖) →
    (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) →
    (∀ r0 : ℝ, ∃ r : ℝ, r0 ≤ r ∧ 0 < r ∧ (∃ t : CC, ‖t‖ = r) ∧ ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) ∧
    ∀ r : ℝ, 0 < r → (∃ t : CC, ‖t‖ = r) → (∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) → ∃ Ξ : Finset (Fin h → ℤ_[p]), 0 ∈ Ξ ∧
      (∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p) ∧ (∀ f, IsHolomorphicOverRadius β r f → ∃ g, Rep β r f Ξ g) ∧
      (∀ g, Rep β r 0 Ξ g → ∀ a ∈ Ξ, g a = 0) ∧
      ∀ f g, Rep β r f Ξ g → ((∃ f', IsHolomorphicOverRadius β r f' ∧ f = PowerSeries.X * f') ↔
        ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) = 0)

def RestrictionToSigmaRingHom : Prop := ∀ (d e : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (CC : Type) [NontriviallyNormedField CC] [CharZero CC]
    (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC),
    (∃ j : padicComplexPowerSeries p (d + 1 + e) →+* PowerSeries CC, (∀ f, j f = onS io (beta p io t c) f) ∧
      ∀ a, j (MvPowerSeries.C a) = PowerSeries.C (io a)) ∧
    (∀ f, onS io (beta p io t c) (groupInversionSubst p f) = PowerSeries.rescale (-1) (onS io (beta p io t c) f)) ∧
    ((∀ j, Continuous (c j)) → ∀ a, beta p io t c a =
      ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * beta p io t c (Pi.single i 1)) ∧
    ∀ act th0 u, openActionHodgeTateData p d e act c up → isLogHodgeTateDecomposition p d e c up th0 u →
      (∀ j, onS io (beta p io t c) (th0 j) = PowerSeries.C (t j) * PowerSeries.X) ∧
      (∀ l, onS io (beta p io t c) (u l) = 0) ∧
      ∀ f, onS io (beta p io t c) (senDerivation₂ p d e c th0 f) =
        PowerSeries.X * CompatibilityTheory.PowerSeries.derivative CC (onS io (beta p io t c) f)

def EigenvectorStatement : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (m : Fin R → padicIntMvPowerSeries p (d + 1 + e)) (k : ℕ)
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, auxiliaryActionDatum p act U σ m = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ ^ k) * th p (y σ)) • m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (i : Fin R),
      ThetaConnection (T.map (onS io (beta p io t c))) (fun r => onZ io (beta p io t c) (m r)) i =
        ((k : PowerSeries CC) + PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X) *
          onZ io (beta p io t c) (m i)

def ThetaEigenvalueOnJets : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : ℤ) (k : ℕ), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ r I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (semilinearVectorAction₂ p act U σ v r) =
      chi p (σ : padicAbsGaloisGroup p) ^ w * MvPowerSeries.coeff I (v r)) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ r I, multiIndexTotalDegree I ≤ k →
      MvPowerSeries.coeff I (senDerivation₂ p d e c t (v r) + T.mulVec v r) = (w : ℂ_[p]) * MvPowerSeries.coeff I (v r)

def SecAuxiliaryStatement : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T U' T', Bare p d e R act c up U T →
    Bare p d e R act c up U' T' → ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    (∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC),
      (∃ r, beta p io t c (δ r) ≠ 0) → ∀ w : Fin R → PowerSeries CC, dd (beta p io t c) δ w = 0 → ∀ i,
      ThetaConnection (T'.map (onS io (beta p io t c))) w i = ThetaConnection (T.map (onS io (beta p io t c))) w i +
        PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X * w i

def TwistedActionsDiscIdentity : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T U' T', Bare p d e R act c up U T →
    Bare p d e R act c up U' T' → ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    (∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∃ a0 : Fin e → ℂ_[p], ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      ∑ r, v r * (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r)) - 1) = 0 → δ ≠ 0 → ∀ i,
      T'.mulVec v i = T.mulVec v i +
        (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l) * v i

def SplittingProperty : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R : ℕ) (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : Fin R → CC) (w : Fin R → Fin R → PowerSeries CC),
    (∀ a, ‖io a‖ = ‖a‖) → (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) →
    Split p β T x w → EigBasis p β T x w

def FreeModuleSplittingOnSigma : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (g : ℕ) (G : GaussField₂ p g) (ι : Fin (d + 1) ↪ Fin g), ∃ x w,
      EigBasis p (beta p G.io (fun j => G.θ (ι j)) c) (T.map (onS G.io (beta p G.io (fun j => G.θ (ι j)) c))) x w

def SplittingOnTorsionTranslates : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (d0 g : ℕ) (G : GaussField₂ p g) (ι0 : Fin (d0 + 1) ↪ Fin g) (ι : Fin (d0 + 1) ↪ Fin (d + 1)),
    (∀ la : Fin (d + 1) → ℂ_[p], (∀ a, (∀ j, c (ι j) a = 0) → ∑ l, la l * c l a = 0) →
      ∀ l, l ∉ Set.range ι → la l = 0) →
    ∀ ζ : Fin (d + 1 + e) → ℂ_[p], (∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) → ∃ x w,
      EigBasis p (beta p G.io (fun j => G.θ (ι0 j)) fun j => c (ι j))
        (T.map fun f => onS G.io (beta p G.io (fun j => G.θ (ι0 j)) fun j => c (ι j)) (shift p ζ f)) x w

def BaseChangeStatement : Prop := ∀ (CC CC' : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] [NontriviallyNormedField CC'] [IsUltrametricDist CC'] [CompleteSpace CC']
    [CharZero CC'] [IsAlgClosed CC'] (io : ℂ_[p] →+* CC) (φ : CC →+* CC') (h R : ℕ) (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : Fin R → CC) (w : Fin R → Fin R → PowerSeries CC),
    (∀ a, ‖io a‖ = ‖a‖) → (∀ a, ‖φ a‖ = ‖a‖) → (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) →
    EigBasis p β T x w →
    EigBasis p (fun a => φ (β a)) (T.map (PowerSeries.map φ)) (fun i => φ (x i))
      (fun i r => PowerSeries.map φ (w i r)) ∧
    ∀ (δ : Fin R → Fin h → ℤ_[p]) (y : CC),
      KK (fun a => φ (β a)) (T.map (PowerSeries.map φ)) δ (φ y) =
        Submodule.span CC' ((fun v r => PowerSeries.map φ (v r)) '' (KK β T δ y : Set (Fin R → PowerSeries CC))) ∧
      Module.finrank CC' (KK (fun a => φ (β a)) (T.map (PowerSeries.map φ)) δ (φ y)) =
        Module.finrank CC (KK β T δ y)

open Classical in
def ClassesOfPoint : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M),
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β (fun r => M.ab (M.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β (fun r => M.ab (M.b r)) (w i) = 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) ∧
    (∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) ∧
    (∃ XX, z.Reps XX) ∧ (∀ XX, z.Reps XX → ∑ x ∈ XX, z.m x + 1 = M.R) ∧
    (∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab v)) - 1) ∧
    (∀ x, FiniteDimensional z.G.CC (z.K x) ∧
      (∀ w, w ∈ z.K x ↔ IsEig z.β z.T x w ∧ dd z.β (fun r => M.ab (M.b r)) w = 0) ∧
      Module.finrank z.G.CC (Eig z.β z.T x) = z.m x + (if Eqv z.β 0 x then 1 else 0) ∧
      (∀ x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x) ∧ ∀ δ : z.G.De, z.m (δ.1 x) = z.m x) ∧
    (∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u →
      ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
    ∀ x, z.Cl x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

def Lift {X : Ctx p} {M : Mod X} (z : Pt M) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → X.F)
    (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC) (w : Fin M.R → PowerSeries z.G.CC) : Prop :=
  ∀ r, w r = ∑ t, h t * onZ z.G.io z.β (M.D (s t) r)

def ClassDuality : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ), MarkSys p α β y →
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y → M.Perfect →
    s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)) →
    (∀ t, u t = expSeriesUnit (z.β (M.ab (s t)))) →
    ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 ∧ (∀ w, ∃ h, Lift p z s h w) ∧
    (∀ h, Lift p z s h 0 → ∃ f : PowerSeries z.G.CC, h = f • ProPSurfaceGroupDuality.rho u) ∧
    ∃ pr : z.G.CC → z.G.CC → (Fin M.R → PowerSeries z.G.CC) → (Fin M.R → PowerSeries z.G.CC) → z.G.CC,
      (∀ x x', ∀ w ∈ z.K x, ∀ w' ∈ z.K x', (∀ h h', Lift p z s h w → Lift p z s h' w' →
        ProPSurfaceGroupDuality.bf u h (fun t => PowerSeries.rescale (-1) (h' t)) =
          PowerSeries.C (pr x x' w w') * PowerSeries.X * es (x - x')) ∧
        (¬ Eqv z.β x x' → pr x x' w w' = 0)) ∧
      ∀ x, (∀ w ∈ z.K x, (∀ w' ∈ z.K x, pr x x w w' = 0) → w = 0) ∧
        (∀ w ∈ z.K x, ∀ w' ∈ z.K x, pr x x w w' = pr x x w' w) ∧
        ∀ w ∈ z.KY x, ∀ w' ∈ z.KY x, pr x x w w' = 0

def DualityThetaCompatibility : Prop := ∀ (X : Ctx p) (M : Mod X) act c up U, Pair p X.ρ M.V act M.ab →
    IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U → Bare p M.d M.e M.R act c up U M.T →
    ∀ t u0, isLogHodgeTateDecomposition p M.d M.e c up t u0 → ∀ (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V)
      (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (padicComplexPowerSeries p M.h)ˣ), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)) →
    (∀ j, (u j : padicComplexPowerSeries p M.h) = MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (M.ab (s j)))) →
    ∀ (v v' : Fin M.R → padicComplexPowerSeries p M.h) (h h' k k' : ProPSurfaceGroupDuality.Gen g n → padicComplexPowerSeries p M.h),
      ProPSurfaceGroupDuality.bd u ⬝ᵥ h = 0 → ProPSurfaceGroupDuality.bd u ⬝ᵥ h' = 0 →
      (∀ r, v r = ∑ j, h j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      (∀ r, v' r = ∑ j, h' j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      (∀ r, senDerivation₂ p M.d M.e c t (v r) + M.T.mulVec v r = ∑ j, k j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      (∀ r, senDerivation₂ p M.d M.e c t (v' r) + M.T.mulVec v' r =
        ∑ j, k' j * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (M.D (s j) r)) →
      senDerivation₂ p M.d M.e c t (ProPSurfaceGroupDuality.bf u h (groupInversionSubst p ∘ h')) + ProPSurfaceGroupDuality.bf u h (groupInversionSubst p ∘ h') =
        ProPSurfaceGroupDuality.bf u k (groupInversionSubst p ∘ h') + ProPSurfaceGroupDuality.bf u h (groupInversionSubst p ∘ k')

def GenusZeroSectionGivesBlock : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) ∧
    (z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
      (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
      ∃ x, z.Cl x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) ∧ ∀ σ : isometricAutFixing A.H,
        z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))

def EtaBoundByIndex : Prop :=
  (∀ (g : ℕ) (G : GaussField₂ p g) (W : Subgroup G.De), G.HoldsOnOpenGaussSubgroup (· ∈ W) → W.index ≠ 0 ∧
    ∃ (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC), GaussFieldAbelConverse.GenOver G.FF L x F ∧ F.natDegree = W.index ∧
      ∀ σ : G.De, (∀ a ∈ L, σ.1 a = a) ↔ σ ∈ W) ∧
  ∀ (g h : ℕ) (G : GaussField₂ p g) (W : Subgroup G.De) (P : G.De → Fin h → ℤ_[p]) (k : ℕ), G.HoldsOnOpenGaussSubgroup (· ∈ W) → G.IsContinuousHomOnOpenSubgroup P →
    (∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ) → (∀ σ ∈ W, ∀ i, (p : ℤ_[p]) ^ k ∣ P σ i) →
    ∀ i l, ‖G.hy P i l‖ ≤ (p : ℝ) ^ (9 * ((W.index : ℝ) - 1) - k)

open Classical in
def RankAdditivity : Prop := 3 ≤ p → ∀ (d e R R'' q : ℕ) act c up U T U'' T'', Bare p d e R act c up U T →
    Bare p d e R'' act c up U'' T'' → ∀ (H : Subgroup (padicInertiaSubgroup p))
      (Φ : Matrix (Fin R'') (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (m : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e))
      (y : Fin q → padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin q → Fin (d + 1) → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ v, Φ.mulVec (auxiliaryActionDatum p act U σ v) = auxiliaryActionDatum p act U'' σ (Φ.mulVec v)) → Function.Surjective Φ.mulVec →
    LinearIndependent (padicIntMvPowerSeries p (d + 1 + e)) m →
    (∀ v, Φ.mulVec v = 0 ↔ v ∈ Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) (Set.range m)) →
    (∀ i, ∀ σ ∈ H, auxiliaryActionDatum p act U σ (m i) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (y i σ)) • m i ∧
      ∀ j, c j (toV p (y i σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a i j - a i j) →
    ∀ (g : ℕ) (G : GaussField₂ p g) (ι : Fin (d + 1) ↪ Fin g) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC),
      β = beta p G.io (fun j => G.θ (ι j)) c → ∀ x : G.CC,
      Module.finrank G.CC (Eig β (T.map (onS G.io β)) x) = Module.finrank G.CC (Eig β (T''.map (onS G.io β)) x) +
        (Finset.univ.filter fun i => Eqv β (∑ j, G.θ (ι j) * G.io (a i j)) x).card

def ClassesEqOnTorsionTranslates : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (d0 : ℕ) (G : GaussField₂ p (d0 + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)),
    (∀ la : Fin (d + 1) → ℂ_[p], (∀ a, (∀ j, c (ι j) a = 0) → ∑ l, la l * c l a = 0) →
      ∀ l, l ∉ Set.range ι → la l = 0) →
    ∃ x, ∀ ζ : Fin (d + 1 + e) → ℂ_[p], (∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) → ∃ w,
      EigBasis p (beta p G.io G.θ fun j => c (ι j))
        (T.map fun f => onS G.io (beta p G.io G.θ fun j => c (ι j)) (shift p ζ f)) x w

def KernelClassesInvariant : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ y : z.G.CC,
    Module.finrank z.G.CC (KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a)))
      (fun r => M'.ab (M'.b r)) y) = z.m y

def StepsExist : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), z.Alg A → ∀ k : ℕ,
    ∃ (M' : Mod X) (z' : Pt M') (s : Step z z'), s.k = k ∧ M'.IsFull ∧ z'.Alg A ∧ (M.IsFull → s.Stab M.V)

def StepProperties : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (z' : Pt M') (s : Step z z'),
    (∃ μ0 : ℝ, 0 < μ0 ∧ z.Sep s.k μ0) ∧
    (∃ C : ℝ, ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, (s.scale N).Fine μ C) ∧
    (z.Level → ∀ᶠ N in atTop, (s.pt N).Level)

def Deep {X : Ctx p} (M : Mod X) : Prop :=
  M.IsFull ∧ M.Perfect ∧ ∃ (M0 : Mod X) (k : ℕ), M0.IsFull ∧ 1 ≤ k ∧ M0.IsModPowerKernel k M.V

def MultiplicityDrops : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), Deep p M → ∃ k0 : ℕ,
    ∀ (M' : Mod X) (z' : Pt M') (s : Step z z'), M'.IsFull → k0 ≤ s.k → s.Stab M.V → ∀ᶠ N in atTop,
      ∀ x', (s.pt N).Cl x' → (s.pt N).eta x' = 0 → ∃ x, z.Cl x ∧ z.eta x = 0 ∧ (s.pt N).m x' < z.m x

def FamilyContainsLevel : Prop := ∀ (X : Ctx p) (Q : (M : Mod X) → Pt M → Prop),
    (∀ M z, Q M z → Deep p M ∧ ∀ᶠ k in atTop, ∃ (M' : Mod X) (z' : Pt M') (s : Step z z'),
      s.k = k ∧ M'.IsFull ∧ s.Stab M.V ∧ ∀ᶠ N in atTop, Q M' (s.pt N)) →
    ∀ M z, Q M z → ∃ (M' : Mod X) (z' : Pt M'), Q M' z' ∧ z'.Level

def TransportPreservesMultiplicity : Prop := ∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (z : Pt M) (z1 : Pt M1) (t : Tr z z1)
    (x : z.G.CC), z1.m (t.map x) = z.m x ∧ (z.Cl x → ∀ i l,
      z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k))

def TransportsAndPairsExist : Prop :=
  (∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (z : Pt M) (z1 : Pt M1) (y : Sym M M1) N, y.Lat z z1 N →
    ∃ t : Tr z z1, t.y = y ∧ t.N = N) ∧
  ∀ (X : Ctx p) (M : Mod X),
    (∀ v : X.F, M.IsFull → (∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) → ∃ y : Sym M M, y.Conj v) ∧
    (∀ (A : Arith X) (v : X.F) (σ : A.G1), M.IsFull → (∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) →
      ∃ y : Sym M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹) ∧
    ∀ z : Pt M,
      (∀ v ∈ M.V, ∀ δ : z.G.De, ∃ t : Tr z z, t.y.Conj v ∧ t.N = 1 ∧ (∀ x, t.γ x = δ.1 x) ∧
        ∀ x, t.map x = δ.1 x + z.β (M.ab v)) ∧
      ∀ (M' M1 M1' : Mod X) (z' : Pt M') (z1 : Pt M1) (z1' : Pt M1') (s : Step z z') (s1 : Step z1 z1'),
        (∀ (t : Tr z z1) (y' : Sym M' M1') N', y'.σ = t.y.σ → (∀ v ∈ M'.V, y'.φ v = t.y.φ v) →
          y'.Lat z' z1' N' → s.Blk s1 N' → ∃ t' : Tr z' z1', t'.y = y' ∧ t'.N = N' ∧ s.Compat s1 t t') ∧
        (∀ (y' : Sym M' M1') N' (n : ℕ), y'.Lat z' z1' N' → s.Blk s1 N' → y'.Lat (s.pt n) (s1.pt n) N') ∧
        ∀ᶠ n in atTop, ∀ (t : Tr z z1) (t' : Tr (s.pt n) (s1.pt n)) (v : X.F), t'.y.Conj v →
          (s.scale n).Compat (s1.scale n) t t' → ∀ x' κ, (s.pt n).Cl x' → (s.scale n).Clu x' κ →
            (s1.scale n).Clu (t'.map x') (t.map κ)

def NoUniversalUnramifiedNorm : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∀ y : X.F,
    (∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∃ hy : y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨y, hy⟩ = 0) →
    ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∀ l, IsHom p W l → l y = 0

def CofinalityStatement : Prop := ∀ (X : Ctx p) (M : ℕ → Mod X) (k : ℕ → ℕ),
    (∀ j, (M j).IsFull ∧ (∃ z : Pt (M j), z.Level) ∧ 1 ≤ k j ∧ (M j).IsModPowerKernel (k j) (M (j + 1)).V) →
    ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∃ j, (M j).V ≤ W

def LevelEtaRankOne : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∀ x, z.Cl x →
    (∃ (r : z.G.CC) (y : Fin M.h → z.G.CC), r ≠ 0 ∧ ∀ i k, z.eta x i k = r * y i * z.G.frm (z.c k) y) ∧
    ∀ Q : z.G.De → Prop, z.G.HoldsOnOpenGaussSubgroup Q → ∃ σ τ, Q σ ∧ Q τ ∧ LinearIndependent ℤ_[p] ![z.P x σ, z.P x τ]

def Spec {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] {n : ℕ} (y : Fin n → Ω)
    (y' : Fin n → Ω') : Prop :=
  ∀ (k : ℕ) (f : MvPolynomial (Fin n) ℂ_[p]), f.IsHomogeneous k → MvPolynomial.aeval y f = 0 →
    MvPolynomial.aeval y' f = 0
def Rat {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (y : Fin n → Ω) : IntermediateField ℂ_[p] Ω :=
  IntermediateField.adjoin ℂ_[p] {r | ∃ j k, r = y j / y k}
def polynomialInSecondVariables {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (t : Fin n → Ω) :
    MvPolynomial (Fin n) Ω :=
  MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (t j)) MvPolynomial.X) Ch
def linProd {Ω : Type} [Field Ω] {n δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) : MvPolynomial (Fin n) Ω :=
  MvPolynomial.C c * ∏ i, ∑ j, MvPolynomial.C (y i j) * MvPolynomial.X j
def IsChow {X : Ctx p} {M : Mod X} (z : Pt M) (δ : ℕ)
    (Ch : MvPolynomial (Fin (M.d + 1) ⊕ Fin (M.d + 1)) ℂ_[p]) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ) ∧
  (∀ f : MvPolynomial (Fin (M.d + 1)) ℂ_[p], MvPolynomial.rename Sum.inl f ∣ Ch → IsUnit f) ∧
  ∃ (c : z.G.CC) (y : Fin δ → Fin (M.d + 1) → z.G.CC), c ≠ 0 ∧ (∀ i, z.IsVisible₂ (y i)) ∧
    (∀ y', z.IsVisible₂ y' → ∃! i, ∃ la : z.G.CC, y' = la • y i) ∧ polynomialInSecondVariables p Ch z.G.θ = linProd c y

def AbelRelationGenusZero : Prop := ∀ X : Ctx p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull →
    (∀ XX, z.Reps XX → (∃ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k ≠ 0) ∧
      ∃ (n : ℕ) (la : Fin n → ℂ_[p]) (μ : Fin n → M.B), ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (la c * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)) ∧
    (z.Level → (∃ y, z.IsVisible₂ y) ∧ ∀ y, z.IsVisible₂ y → Algebra.trdeg ℂ_[p] (Rat p y) = 1 ∧
      (∀ y' : Fin (M.d + 1) → z.G.CC, y' ≠ 0 → Spec p y y' → ∑ j, z.G.θ j * y' j = 0 → z.IsVisible₂ y' ∧ Spec p y' y) ∧
      ∀ XX, z.Reps XX → ∀ u : Rat p y, (u : z.G.CC) ∉ z.G.C' → ∃ f : Fin (M.d + 1) → Rat p y,
        ∀ (φ : Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), y' ≠ 0 →
        (∀ (j k : Fin (M.d + 1)) (r : Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∑ j, z.G.θ j * y' j = 0 → ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (f j) * D k (φ u))

def ChowFormGenusZero : Prop := ∀ X : Ctx p, X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull →
    z.Level → ∃ δ Ch, δ < M.R ∧ IsChow p z δ Ch ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch) ∧
      (∀ δ' Ch', IsChow p z δ' Ch' → δ' = δ ∧ ∃ c : ℂ_[p], Ch' = MvPolynomial.C c * Ch) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin (M.d + 1) → Ω),
        (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, z.IsVisible₂ y ∧ ∀ y' : Fin (M.d + 1) → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
        (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin (M.d + 1) → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
          ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 →
            ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, z.IsVisible₂ y0 ∧ Spec p y0 y'))

def OldEtaComponentsExtensionBound : Prop := ∀ N : ℕ, ∃ c : ℝ, ∀ (g g' h h' k : ℕ) (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g ↪ Fin g')
    (φ : G.CC →+* G'.CC) (π : G'.De → G.De) (W : Subgroup G.De) (W' W'' : Subgroup G'.De)
    (P : G.De → Fin h → ℤ_[p]) (P' : G'.De → Fin h' → ℤ_[p]), (∀ a, ‖φ a‖ = ‖a‖) → (∀ a, φ (G.io a) = G'.io a) →
    (∀ j, φ (G.θ j) = G'.θ (ι j)) → (∀ τ a, φ ((π τ).1 a) = τ.1 (φ a)) →
    G.HoldsOnOpenGaussSubgroup (· ∈ W) → W.index ≤ N → G.IsContinuousHomOnOpenSubgroup P → (∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ) →
    (∀ τ, τ ∈ W'' ↔ π τ ∈ W ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ P (π τ) i) → W' ≤ W'' → G'.HoldsOnOpenGaussSubgroup (· ∈ W') →
    W'.relIndex W'' ≤ N → G'.IsContinuousHomOnOpenSubgroup P' → (∀ σ ∈ W', ∀ τ ∈ W', P' (σ * τ) = P' σ + P' τ) →
    ∀ i j, ‖G'.hy P' i (ι j)‖ ≤ (p : ℝ) ^ ((k : ℝ) + c)

def OldEtaComponentsGrowthBound : Prop := ∀ (X : Ctx p) (M : Mod X), ∃ c : ℝ, ∀ (z : Pt M) (M' : Mod X) (z' : Pt M') (s : Step z z'),
    ∀ᶠ N in atTop, ∀ x', (s.pt N).Cl x' → ∀ i j, ‖(s.pt N).eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + c)

end
end AbsoluteGrothendieck.L0
