import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section

section Series
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

def es (y : CC) : PowerSeries CC := PowerSeries.rescale y (PowerSeries.exp CC)
theorem expSeries_add₅ (y y' : CC) : es (y + y') = es y * es y' := (PowerSeries.exp_mul_exp_eq_exp_add y y').symm
theorem expSeries_zero₅ : es (0 : CC) = 1 := by simp [es, PowerSeries.rescale_zero]
def expSeriesUnit (y : CC) : (PowerSeries CC)ˣ :=
  ⟨es y, es (-y), by rw [← expSeries_add₅, add_neg_cancel, expSeries_zero₅], by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]⟩
def Conv (r : ℝ) (g : PowerSeries CC) : Prop :=
  Tendsto (fun n : ℕ => ‖PowerSeries.coeff n g‖ * r ^ n) atTop (𝓝 0)
variable {p : ℕ} [Fact p.Prime]
def Rep (β : (Fin h → ℤ_[p]) → CC) (r : ℝ) (f : PowerSeries CC) (T : Finset (Fin h → ℤ_[p]))
    (g : (Fin h → ℤ_[p]) → PowerSeries CC) : Prop :=
  f = ∑ a ∈ T, es (β a) * g a ∧ ∀ a ∈ T, Conv r (g a)
def IsHolomorphicOverRadius (β : (Fin h → ℤ_[p]) → CC) (r : ℝ) (f : PowerSeries CC) : Prop := ∃ T g, Rep β r f T g
def Hol (β : (Fin h → ℤ_[p]) → CC) (f : PowerSeries CC) : Prop := ∀ r : ℝ, 0 < r → IsHolomorphicOverRadius β r f
def Tors (β : (Fin h → ℤ_[p]) → CC) (ψ : AddChar (Fin h → ℤ_[p]) CC) : Prop :=
  (∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) ∧ ∀ a, β a = 0 → ψ a = 1
def ValAt (β : (Fin h → ℤ_[p]) → CC) (ψ : AddChar (Fin h → ℤ_[p]) CC) (f : PowerSeries CC) (c : CC) : Prop :=
  ∃ r0 : ℝ, ∀ r, r0 ≤ r → ∀ T g, Rep β r f T g → c = ∑ a ∈ T, ψ a * PowerSeries.constantCoeff (g a)
def val (β : (Fin h → ℤ_[p]) → CC) (ψ : AddChar (Fin h → ℤ_[p]) CC) (f : PowerSeries CC) : CC :=
  Classical.epsilon (ValAt β ψ f)
def onS (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) : PowerSeries CC :=
  MvPowerSeries.subst (fun i : Fin h => es (β (Pi.single i 1)) - 1) (MvPowerSeries.map io f)
def onZ (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicIntMvPowerSeries p h) : PowerSeries CC :=
  onS io β (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f)
def ThetaConnection (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (w : Fin R → PowerSeries CC) : Fin R → PowerSeries CC :=
  fun i => PowerSeries.X * CompatibilityTheory.PowerSeries.derivative CC (w i) + T.mulVec w i
def IsEig (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : CC)
    (w : Fin R → PowerSeries CC) : Prop :=
  (∀ i, Hol β (w i)) ∧ ∀ i, ThetaConnection T w i = (1 + PowerSeries.C x * PowerSeries.X) * w i
def Eig (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : CC) :
    Submodule CC (Fin R → PowerSeries CC) := Submodule.span CC {w | IsEig β T x w}
def dd (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) (w : Fin R → PowerSeries CC) : PowerSeries CC :=
  ∑ r, w r * (es (β (δ r)) - 1)
def KK (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (x : CC) : Submodule CC (Fin R → PowerSeries CC) := Submodule.span CC {w | IsEig β T x w ∧ dd β δ w = 0}
def Eqv (β : (Fin h → ℤ_[p]) → CC) (x x' : CC) : Prop := ∃ a, x' = x + β a
def form (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : ℂ_[p] := ∑ i, GaussFieldAbelConverse.zc p (a i) * c i
end Series

variable (p : ℕ) [Fact p.Prime]

def eps : ℕ → ℂ_[p] := Classical.epsilon (isCompatibleRootsOfUnity p)
def chi (σ : padicAbsGaloisGroup p) : ℂ_[p] := GaussFieldAbelConverse.zc p ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])

structure GaussField₂ (g : ℕ) where
  CC : Type
  [iNF : NontriviallyNormedField CC]
  [iUD : IsUltrametricDist CC]
  [iCS : CompleteSpace CC]
  [iCZ : CharZero CC]
  [iAC : IsAlgClosed CC]
  norm_p : ‖(p : CC)‖ = (p : ℝ)⁻¹
  io : ℂ_[p] →+* CC
  io_norm : ∀ a, ‖io a‖ = ‖a‖
  zp_cont : Continuous (io.comp (GaussFieldAbelConverse.zc p))
  C' : Subfield CC
  memIffMemRangeEmbedding : ∀ c : CC, c ∈ C' ↔ ∃ a, io a = c
  C'_closed : IsClosed (C' : Set CC)
  C'_alg : IsAlgClosed C'
  θ : Fin g → CC
  gauss : ∀ P : MvPolynomial (Fin g) C', ‖MvPolynomial.eval₂ C'.subtype θ P‖ = mvPolynomialGaussNorm P
  FF : Subfield CC
  FF_eq : (FF : Set CC) = closure (Subfield.closure ((C' : Set CC) ∪ Set.range θ) : Set CC)
  dense : closure {s : CC | isAlgebraicOverSubfield FF s} = Set.univ
  rt : Fin g → ℕ → CC
  κ : Fin g → isometricAutFixing FF → ℤ_[p]
  kum : ∀ k, isCompatiblePowRoots p (θ k) (rt k) ∧ isKummerMap FF (fun n => io (eps p n)) (rt k) (κ k)

attribute [instance] GaussField₂.iNF GaussField₂.iUD GaussField₂.iCS GaussField₂.iCZ GaussField₂.iAC

variable {p}
namespace GaussField₂
variable {g : ℕ} (G : GaussField₂ p g)
instance : Algebra ℂ_[p] G.CC := G.io.toAlgebra
def zp : ℤ_[p] →+* G.CC := G.io.comp (GaussFieldAbelConverse.zc p)
abbrev De : Type := isometricAutFixing G.FF
def ext {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F) :
    gaussFieldSetting p G.CC where
  norm_p := G.norm_p
  zp := G.zp
  zp_cont := G.zp_cont
  g := g
  C' := G.C'
  C'_closed := G.C'_closed
  C'_algClosed := G.C'_alg
  y := G.θ
  gauss := G.gauss
  FF0 := G.FF
  FF0_eq := G.FF_eq
  x := x
  F := F
  F_monic := hL.1
  F_coeff := hL.2.1
  F_root := hL.2.2.1
  F_min := hL.2.2.2.1
  FF := L
  FF_eq := hL.2.2.2.2
  dense := by
    refine Set.eq_univ_of_univ_subset (G.dense ▸ closure_mono ?_)
    rintro s ⟨q, h0, h1, h2⟩
    exact ⟨q, h0, fun n => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl (h1 n)), h2⟩
def HoldsOnOpenGaussSubgroup (Q : G.De → Prop) : Prop :=
  ∃ T : Finset G.CC, finsetAlgebraicOver G.FF T ∧ ∀ σ : G.De, (∀ s ∈ T, σ.1 s = s) → Q σ
def IsContinuousHomOnOpenSubgroup {h : ℕ} (P : G.De → Fin h → ℤ_[p]) : Prop :=
  ∃ T : Finset G.CC, finsetAlgebraicOver G.FF T ∧
    (∀ σ τ : G.De, (∀ s ∈ T, σ.1 s = s) → (∀ s ∈ T, τ.1 s = s) → P (σ * τ) = P σ + P τ) ∧
    ∀ k : ℕ, G.HoldsOnOpenGaussSubgroup fun σ => ∀ i, (p : ℤ_[p]) ^ k ∣ P σ i
def IsEtaFormOf {h : ℕ} (P : G.De → Fin h → ℤ_[p]) (ζ : Fin h → Fin g → G.CC) : Prop :=
  ∃ u : Fin h → G.CC, G.HoldsOnOpenGaussSubgroup fun σ => (∀ i k, σ.1 (ζ i k) = ζ i k) ∧
    ∀ i, G.zp (P σ i) - ∑ k, ζ i k * G.θ k * G.zp (G.κ k σ) = σ.1 (u i) - u i
def hy {h : ℕ} (P : G.De → Fin h → ℤ_[p]) : Fin h → Fin g → G.CC := Classical.epsilon (G.IsEtaFormOf P)
def IsIsometricAutomorphismOver (σ : RingAut G.CC) (u : padicAbsGaloisGroup p) : Prop :=
  (∀ a, ‖σ a‖ = ‖a‖) ∧ (∀ a, σ (G.io a) = G.io (u • a)) ∧ ∀ k, σ (G.θ k) = G.θ k
def frm {h : ℕ} (c : Fin h → ℂ_[p]) (y : Fin h → G.CC) : G.CC := ∑ i, G.io (c i) * y i
def PP {h : ℕ} (β : (Fin h → ℤ_[p]) → G.CC) (x : G.CC) (σ : G.De) : Fin h → ℤ_[p] :=
  Classical.epsilon fun a => β a = σ.1 x - x
end GaussField₂
variable (p)

def Good {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) : Prop :=
  ∀ V W : Subgroup F, IsOpen (V : Set F) → ∀ (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q →
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab → actionPreservesSubgroup p ρ act.G W →
    ∃ (D : F → Fin (R + m) → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)),
      IsFoxDerivationMatrix p ρ V W act ab b q D U ∧ galoisOpenActionCocycleData p h (R + m) act act.G U

structure Ctx where
  H0 : Subgroup (padicInertiaSubgroup p)
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : H0 →* MulAut F
  g : ℕ
  n : ℕ
  α : Fin g → F
  β : Fin g → F
  x : Fin n → F
  hyp : MarkedGaloisHypotheses p H0 F ρ α β x
  w01 : OnlyWeightsZeroOne p ρ
  good : Good p ρ

attribute [instance] Ctx.iG Ctx.iT Ctx.iTG Ctx.iC Ctx.iH Ctx.iD

def Bare (d e R : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  openActionHodgeTateData p d e act c up ∧ ∃ (H0 H1 : Subgroup (padicInertiaSubgroup p)) (n1 : ℕ) (c' : ℝ),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U ∧ isSenOperatorOnSeries p d e act c up H0 H1 U T n1 c'

variable {p}

def HasHodgeTateHomology {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ1 : G1 →* MulAut F) : Prop :=
  ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
    {ψ : V → ℂ_[p] | isContinuousHomToCp p V ψ ∧ ∃ (k : ℤ) (H : Subgroup (padicAbsGaloisGroup p)), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : ρ1 σ (u : F) ∈ V,
        ψ ⟨ρ1 σ (u : F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ u}

structure Arith (X : Ctx p) where
  G1 : Subgroup (padicAbsGaloisGroup p)
  G1_open : IsOpen (G1 : Set (padicAbsGaloisGroup p))
  ρ1 : G1 →* MulAut X.F
  cont : Continuous fun q : G1 × X.F => ρ1 q.1 q.2
  mem : ∀ τ : padicInertiaSubgroup p, τ ∈ X.H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1
  res : ∀ (τ : X.H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = X.ρ τ
  marked : ∀ c : Fin X.n, ∃ e : Multiplicative ℤ_[p] →* X.F, Continuous e ∧ e (Multiplicative.ofAdd 1) = X.x c ∧
    ∀ σ : G1, ∃ t : X.F, ρ1 σ (X.x c) =
      t * e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹
  ht : HasHodgeTateHomology ρ1

def IsMod (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (ab : X.F → Fin (d + 1 + e) → ℤ_[p])
    (D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  IsOpen (V : Set X.F) ∧ IsFreeProPBasis p V R b ∧
  ∃ (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    Pair p X.ρ V act ab ∧ IsFoxDerivationMatrix (R := R) (m := 0) p X.ρ V V act ab b Fin.elim0 D U ∧ Bare p d e R act c up U T

structure Mod (X : Ctx p) where
  V : Subgroup X.F
  d : ℕ
  e : ℕ
  R : ℕ
  b : Fin R → V
  ab : X.F → Fin (d + 1 + e) → ℤ_[p]
  D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)
  T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))
  ex : IsMod X V d e R b ab D T

namespace Mod
variable {X : Ctx p} (M : Mod X)
abbrev h : ℕ := M.d + 1 + M.e
abbrev B : Type := Fin M.h → ℤ_[p]
def IsFull : Prop := Full p X.ρ M.V M.ab
def IsModPowerKernel (k : ℕ) (W : Subgroup X.F) : Prop := ∀ v, v ∈ W ↔ v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i
def Perfect : Prop := ∀ v ∈ M.V, v ∈ Cusp X.x → M.ab v = 0 → v = 1
def FormHasWeight (k : ℤ) (c : Fin M.h → ℂ_[p]) : Prop := (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V k
end Mod

structure Pt {X : Ctx p} (M : Mod X) where
  c : Fin (M.d + 1) → Fin M.h → ℂ_[p]
  c_wt : ∀ j, M.FormHasWeight 1 (c j)
  c_ind : LinearIndependent ℂ_[p] c
  G : GaussField₂ p (M.d + 1)

namespace Pt
variable {X : Ctx p} {M : Mod X} (z : Pt M)
def β (a : M.B) : z.G.CC := ∑ j, z.G.θ j * z.G.io (form (z.c j) a)
def T : Matrix (Fin M.R) (Fin M.R) (PowerSeries z.G.CC) := M.T.map (onS z.G.io z.β)
def K (x : z.G.CC) : Submodule z.G.CC (Fin M.R → PowerSeries z.G.CC) := KK z.β z.T (fun r => M.ab (M.b r)) x
def m (x : z.G.CC) : ℕ := Module.finrank z.G.CC (z.K x)
def Cl (x : z.G.CC) : Prop := 0 < z.m x
def Reps (XX : Finset z.G.CC) : Prop :=
  (∀ x ∈ XX, z.Cl x) ∧ (∀ x ∈ XX, ∀ x' ∈ XX, Eqv z.β x x' → x = x') ∧ ∀ x, z.Cl x → ∃ x0 ∈ XX, Eqv z.β x0 x
def P (x : z.G.CC) : z.G.De → M.B := z.G.PP z.β x
def eta (x : z.G.CC) : Fin M.h → Fin (M.d + 1) → z.G.CC := z.G.hy (z.P x)
def E (x : z.G.CC) (j k : Fin (M.d + 1)) : z.G.CC := z.G.frm (z.c j) fun i => z.eta x i k
def Level : Prop := ∀ x, z.Cl x → z.eta x ≠ 0
def Grp (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ U ≤ X.H0 ∧ actionPreservesSubgroup p X.ρ U M.V ∧
    ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ U → ∀ v ∈ M.V, ∀ j, form (z.c j) (M.ab (X.ρ u v)) =
      chi p ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)
def Alg (A : Arith X) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
    A.ρ1 u v ∈ M.V ∧ ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)
def KY (x : z.G.CC) : Submodule z.G.CC (Fin M.R → PowerSeries z.G.CC) :=
  Submodule.span z.G.CC {w | w ∈ z.K x ∧ ∀ r, PowerSeries.constantCoeff (w r) = 0}
def TorsionVanishingSections (k : ℕ) (x : z.G.CC) : Submodule z.G.CC (Fin M.R → PowerSeries z.G.CC) :=
  Submodule.span z.G.CC {w | w ∈ z.K x ∧ ∀ ψ : AddChar M.B z.G.CC, (∀ a, ψ a ^ p ^ k = 1) →
    ∀ r, val z.β ψ (w r) = 0}
def Sep (k : ℕ) (μ : ℝ) : Prop := ∀ κ κ', z.Cl κ → z.Cl κ' → ‖κ - κ'‖ ≤ μ →
  ∃ a : M.B, κ' = κ + z.β ((p : ℤ_[p]) ^ k • a)
def HasBlockPointAt (x : z.G.CC) (y : Fin (M.d + 1) → z.G.CC) : Prop :=
  z.eta x ≠ 0 ∧ ∀ k, ∃ la : z.G.CC, ∀ j, z.E x j k = la * y j
open Classical in
def etaAt (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC) (i : Fin M.h) (k : Fin (M.d + 1)) : z.G.CC :=
  ∑ x ∈ XX.filter (fun x => z.HasBlockPointAt x y), (z.m x : z.G.CC) * z.eta x i k
def IsVisible₂ (y : Fin (M.d + 1) → z.G.CC) : Prop := y ≠ 0 ∧ ∃ XX, z.Reps XX ∧ z.etaAt XX y ≠ 0

open Classical in
def scale (J : Set (Fin (M.d + 1))) (N : ℕ) : Pt M where
  c := fun l => (if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) • z.c l
  c_wt := by
    intro l
    obtain ⟨H, h1, h2, h3, h4⟩ := z.c_wt l
    have hf : ∀ (t : ℂ_[p]) (a : M.B), form (t • z.c l) a = t * form (z.c l) a := by
      intro t a
      simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨H, h1, h2, ?_, ?_⟩
    · simp only [hf]
      exact (ContinuousPadicComplexHoms p M.V).smul_mem _ (show _ ∈ ContinuousPadicComplexHoms p M.V from h3)
    · intro σ hσ u hu
      have h5 := h4 σ hσ u hu
      have h6 : (σ : padicInertiaSubgroup p) • (if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) =
          (if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) := by
        split_ifs
        · exact smul_one ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
        · exact (smul_pow' ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) _ _).trans (congrArg (· ^ N)
            (map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) p))
      have h7 : ∀ a b : ℂ_[p], (σ : padicInertiaSubgroup p) • (a * b) = (σ : padicInertiaSubgroup p) • a * (σ : padicInertiaSubgroup p) • b :=
        fun a b => smul_mul' ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) a b
      simp only [hf] at h5 ⊢
      rw [h5, h7, h6]
      ring
  c_ind := by
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h := z.c_ind.units_smul fun l => if l ∈ J then (1 : ℂ_[p]ˣ) else Units.mk0 (p : ℂ_[p]) hp ^ N
    convert h using 2 with l
    by_cases hl : l ∈ J <;> simp [hl, Units.smul_def]
  G := z.G
end Pt

structure Step {X : Ctx p} {M M' : Mod X} (z : Pt M) (z' : Pt M') where
  k : ℕ
  hV : M.IsModPowerKernel k M'.V
  π : M'.B →ₗ[ℤ_[p]] M.B
  hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)
  ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)
  hc : ∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a)
  φ : z.G.CC →+* z'.G.CC
  φ_norm : ∀ a, ‖φ a‖ = ‖a‖
  mapCompEmbedding : ∀ a, φ (z.G.io a) = z'.G.io a
  φ_θ : ∀ j, φ (z.G.θ j) = z'.G.θ (ι j)

namespace Step
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')
abbrev pt (N : ℕ) : Pt M' := z'.scale (Set.range s.ι) N
def scale (N : ℕ) : Step z (s.pt N) where
  k := s.k
  hV := s.hV
  π := s.π
  hπ := s.hπ
  ι := s.ι
  hc := fun j a => by
    have h : (s.pt N).c (s.ι j) = z'.c (s.ι j) := by simp [Pt.scale]
    rw [h]
    exact s.hc j a
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ
def πC (y : Fin M'.h → z'.G.CC) (i : Fin M.h) : z'.G.CC := ∑ i', z'.G.zp (s.π (Pi.single i' 1) i) * y i'
def Near (x' : z'.G.CC) (κ : z.G.CC) : Prop := z.Cl κ ∧ ∀ κ', z.Cl κ' → ‖x' - s.φ κ‖ ≤ ‖x' - s.φ κ'‖
def Clu (x' : z'.G.CC) (κ : z.G.CC) : Prop :=
  ∃ (κ0 : z.G.CC) (a : M.B), s.Near x' κ0 ∧ κ = κ0 + z.β ((p : ℤ_[p]) ^ s.k • a)
def Par (x' : z'.G.CC) (x : z.G.CC) : Prop := ∃ κ0, s.Near x' κ0 ∧ Eqv z.β κ0 x
open Classical in
def Fine (μ C : ℝ) : Prop :=
  0 < μ ∧ z.Sep s.k μ ∧ (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) ∧
  (∀ x', z'.Cl x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) ∧
  (∀ XX', z'.Reps XX' → ∀ κ, z.Cl κ →
    ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), z'.m x' = z.m κ ∧
    ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), Module.finrank z'.G.CC (z'.KY x') ≤
      Module.finrank z.G.CC (z.TorsionVanishingSections s.k κ)) ∧
  ∀ x' x, z'.Cl x' → s.Par x' x →
    (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j)‖ ≤ μ) ∧
    (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C
def Blk {X1 : Ctx p} {M1 M1' : Mod X1} {z1 : Pt M1} {z1' : Pt M1'} (s1 : Step z1 z1')
    (N : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) : Prop :=
  ∀ l j, (l ∈ Set.range s1.ι ↔ j ∉ Set.range s.ι) → N l j = 0
end Step

structure Sym {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) where
  φ : X.F → X1.F
  bij : Set.BijOn φ M.V M1.V
  mul : ∀ v ∈ M.V, ∀ w ∈ M.V, φ (v * w) = φ v * φ w
  cont : ContinuousOn φ M.V
  σ : padicAbsGaloisGroup p
  u : padicInertiaSubgroup p → X.F
  tw : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧ ContinuousOn u H ∧
    ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (φ v) = φ (u τ * X.ρ τ v * (u τ)⁻¹)
  q : M.B ≃ₗ[ℤ_[p]] M1.B
  hq : ∀ v ∈ M.V, M1.ab (φ v) = q (M.ab v)

namespace Sym
variable {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1)
def Lat (z : Pt M) (z1 : Pt M1) (N : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) ℂ_[p]) : Prop :=
  (∀ l j, ‖N l j‖ ≤ 1) ∧
  (∃ N' : Matrix (Fin (M.d + 1)) (Fin (M1.d + 1)) ℂ_[p], (∀ j l, ‖N' j l‖ ≤ 1) ∧ N * N' = 1 ∧ N' * N = 1) ∧
  ∀ l a, form (z1.c l) (y.q a) = chi p y.σ * ∑ j, N l j * y.σ • form (z.c j) a
def Conj {M M1 : Mod X} (y : Sym M M1) (v : X.F) : Prop := y.σ = 1 ∧ ∀ w ∈ M.V, y.φ w = v * w * v⁻¹
end Sym

structure Tr {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (z : Pt M) (z1 : Pt M1) where
  y : Sym M M1
  N : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  lat : y.Lat z z1 N
  γ : z.G.CC ≃+* z1.G.CC
  γ_norm : ∀ a, ‖γ a‖ = ‖a‖
  mapEmbeddingEqSmul : ∀ a, γ (z.G.io a) = z1.G.io (y.σ • a)
  γ_θ : ∀ j, γ (z.G.θ j) = ∑ l, z1.G.θ l * z1.G.io (N l j)
  a : Fin (M.d + 1) → ℂ_[p]
  ha : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ ∈ H, ∀ j,
    form (z.c j) (M.ab (y.u τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a j - a j

def Tr.map {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1) (x : z.G.CC) :
    z1.G.CC := z1.G.io (chi p t.y.σ) * t.γ (x + ∑ j, z.G.θ j * z.G.io (t.a j))

namespace Step
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')
def Compat {X1 : Ctx p} {M1 M1' : Mod X1} {z1 : Pt M1} {z1' : Pt M1'} (s1 : Step z1 z1') (t : Tr z z1)
    (t' : Tr z' z1') : Prop :=
  t'.y.σ = t.y.σ ∧ (∀ v ∈ M'.V, t'.y.φ v = t.y.φ v) ∧ s.Blk s1 t'.N ∧ (∀ x, t'.γ (s.φ x) = s1.φ (t.γ x)) ∧
    ∀ j, t'.a (s.ι j) = t.a j
def Stab (W : Subgroup X.F) : Prop :=
  ∀ v ∈ W, ∃ (y : Sym M' M') (N : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]),
    y.Conj v ∧ y.Lat z' z' N ∧ s.Blk s N
end Step

end
end AbsoluteGrothendieck.L0
