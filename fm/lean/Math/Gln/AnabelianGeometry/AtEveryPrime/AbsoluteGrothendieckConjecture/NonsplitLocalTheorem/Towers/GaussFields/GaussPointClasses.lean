import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation

section

namespace AbsoluteGrothendieck.CrossedProductExtension.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable (p)
variable {p}

namespace PtAtEveryPrime
open AbsoluteGrothendieck.CrossedProductExtension.L0.Pt
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

def AlgAtEveryPrime (A : ArithAtEveryPrime X) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
    A.ρ1 u v ∈ M.V ∧ ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

end PtAtEveryPrime

end

end AbsoluteGrothendieck.CrossedProductExtension.L0

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GaussPointExistence₃AtEveryPrime : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  (∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c0 : Fin n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → Good p ρ) ∧
  ∀ X : CtxAtEveryPrime p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : ModAtEveryPrime X, M.V = V ∧ M.IsFull) ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsModAtEveryPrime X V d e R b ab D T) ∧
    ∀ M : ModAtEveryPrime X, 2 ≤ M.R ∧ Nonempty (PtAtEveryPrime M) ∧ (∀ A : ArithAtEveryPrime X, M.IsFull → ∃ z : PtAtEveryPrime M, (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) ∧
      (∀ (M' : ModAtEveryPrime X), M'.V ≤ M.V → M'.IsFull →
        ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) ∧
      ∀ z : PtAtEveryPrime M, (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

def StepsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → ∀ k : ℕ,
    ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = k ∧ M'.IsFull ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z') A ∧ (M.IsFull → s.Stab M.V)

def TransportsAndPairsExistAtEveryPrime : Prop :=
  (∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (y : SymAtEveryPrime M M1) N, y.Lat z z1 N →
    ∃ t : TrAtEveryPrime z z1, t.y = y ∧ t.N = N) ∧
  ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X),
    (∀ v : X.F, M.IsFull → (∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) → ∃ y : SymAtEveryPrime M M, y.Conj v) ∧
    (∀ (A : ArithAtEveryPrime X) (v : X.F) (σ : A.G1), M.IsFull → (∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) →
      ∃ y : SymAtEveryPrime M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹) ∧
    ∀ z : PtAtEveryPrime M,
      (∀ v ∈ M.V, ∀ δ : z.G.De, ∃ t : TrAtEveryPrime z z, t.y.Conj v ∧ t.N = 1 ∧ (∀ x, t.γ x = δ.1 x) ∧
        ∀ x, t.map x = δ.1 x + z.β (M.ab v)) ∧
      ∀ (M' M1 M1' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (z1 : PtAtEveryPrime M1) (z1' : PtAtEveryPrime M1') (s : StepAtEveryPrime z z') (s1 : StepAtEveryPrime z1 z1'),
        (∀ (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1') N', y'.σ = t.y.σ → (∀ v ∈ M'.V, y'.φ v = t.y.φ v) →
          y'.Lat z' z1' N' → s.Blk s1 N' → ∃ t' : TrAtEveryPrime z' z1', t'.y = y' ∧ t'.N = N' ∧ s.Compat s1 t t') ∧
        (∀ (y' : SymAtEveryPrime M' M1') N' (n : ℕ), y'.Lat z' z1' N' → s.Blk s1 N' → y'.Lat (s.pt n) (s1.pt n) N') ∧
        ∀ᶠ n in atTop, ∀ (t : TrAtEveryPrime z z1) (t' : TrAtEveryPrime (s.pt n) (s1.pt n)) (v : X.F), t'.y.Conj v →
          (s.scale n).Compat (s1.scale n) t t' → ∀ x' κ, (s.pt n).Cl x' → (s.scale n).Clu x' κ →
            (s1.scale n).Clu (t'.map x') (t.map κ)

end

end AbsoluteGrothendieck.CrossedProductExtension.L0

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Alg_Cut_atEveryPrime : Prop := Dim_Cut_atEveryPrime p → (∀ g : ℕ, Nonempty (GaussField₂ p g)) → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X),
    M.IsFull → ∃ z : PtAtEveryPrime M, (L0.PtAtEveryPrime.AlgAtEveryPrime z) A

theorem ex_of_atEveryPrime (hL : LinkStatementAtEveryPrime p) (h1 : CleanPairModule₂AtEveryPrime p) (h2 : Full_Cut_atEveryPrime p) (h3 : Rk_Cut_atEveryPrime p) (h4 : Dim_Cut_atEveryPrime p)
    (h5 : Ad_Cut_atEveryPrime p) (h6 : Pi_Cut_atEveryPrime p) (h7 : Alg_Cut_atEveryPrime p) (he : isCompatibleRootsOfUnity p (eps p))
    (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : GaussPointExistence₃AtEveryPrime p := by
  refine ⟨he, hG, hL, fun X => ⟨h2 X, h1 X, fun M => ⟨h3 X M, ?_, h7 h4 hG X M, h6 h4 X M, h5 h4 X M⟩⟩⟩
  obtain ⟨c, hc1, hc2, -⟩ := h4 X M
  exact ⟨⟨c, hc1, hc2, (hG _).some⟩⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W71.Ex

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W72
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def StepEx_Top_atEveryPrime : Prop := GaussPointExistence₃AtEveryPrime p → EmbeddingStatement p → TransportsAndPairsExistAtEveryPrime p → StepsExistAtEveryPrime p

end

end AbsoluteGrothendieck.CrossedProductExtension.W72

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}

def CapAtEveryPrime {X Y : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime Y) (U : Subgroup X.F) (y0 : X.F) (π : X.F → Y.F) : Prop :=
  IsOpen (U : Set X.F) ∧ y0 ∈ U ∧ ContinuousOn π U ∧ (∀ u ∈ U, ∀ u' ∈ U, π (u * u') = π u * π u') ∧
  (∀ γ : Y.F, ∃ u ∈ U, π u = γ) ∧
  (∀ u ∈ U, π u = 1 ↔ u ∈ (Subgroup.closure {z | ∃ f ∈ U, z = f * y0 * f⁻¹}).topologicalClosure) ∧
  (∀ γ : Y.F, γ ∈ Cusp Y.x ↔ ∃ u ∈ U, u ∈ Cusp X.x ∧ π u = γ) ∧ Y.H0 ≤ X.H0 ∧ A'.G1 ≤ A.G1 ∧
  ∀ (σ : A.G1) (σ' : A'.G1), (σ : padicAbsGaloisGroup p) = σ' → ∀ u ∈ U, A.ρ1 σ u ∈ U ∧ π (A.ρ1 σ u) = A'.ρ1 σ' (π u)
variable (p)

def QuotientByCuspInertiaAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → (∃ y0, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) ∧
      ∀ y0 : X.F, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U →
      ∃ (Y : CtxAtEveryPrime p) (A' : ArithAtEveryPrime Y) (π : X.F → Y.F), CapAtEveryPrime A A' U y0 π ∧ 3 ≤ Y.n ∧
        ∃ c1 : Fin Y.n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c1)

def BasicStatementAtEveryPrime : Prop := ∀ (X Y : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime Y) (U : Subgroup X.F) (c : Fin X.n)
    (t y0 : X.F) (π : X.F → Y.F), Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U → CapAtEveryPrime A A' U y0 π →
    ∀ (V' : Subgroup Y.F) (V : Subgroup X.F) (R : ℕ) (b' : Fin R → V'), IsOpen (V' : Set Y.F) →
      (∀ v, v ∈ V ↔ v ∈ U ∧ π v ∈ V') → IsFreeProPBasis p V' R b' →
      ∃ (q : ℕ) (f : Fin (q + 1) → X.F) (b : Fin (R + (q + 1)) → V), IsOpen (V : Set X.F) ∧
        IsFreeProPBasis p V (R + (q + 1)) b ∧ (∀ i, π (b (Fin.castAdd (q + 1) i)) = b' i) ∧
        (∀ k, (b (Fin.natAdd R k) : X.F) = f k * y0 * (f k)⁻¹) ∧ f 0 = 1 ∧ (∀ k, f k ∈ U) ∧
        ∀ u ∈ U, ∃! k, u * (f k)⁻¹ ∈ V

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}

structure Pre0AtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) where
  KK : Type
  [iF : Field KK]
  [iR : Algebra (RatFunc (Qb p)) KK]
  [iK : Algebra (Qb p) KK]
  [iT : IsScalarTower (Qb p) (RatFunc (Qb p)) KK]
  E : Subgroup (GroupCrossedProductAtEveryPrime A)
  act : E →* RingAut KK
  faith : Function.Injective act
  semi : ∀ (e : E) (s : Qb p),
    act e (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK ((((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) s)
  cont : ∀ z : KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : E, (e : GroupCrossedProductAtEveryPrime A).left ∈ N → (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → act e z = z
  img : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ ∈ U, ∃ e : E, (e : GroupCrossedProductAtEveryPrime A).left ∈ N ∧ (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = σ
  D_closed : IsClosed {d : X.F | CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ E}
  fixX : ∀ e : E, (e : GroupCrossedProductAtEveryPrime A).right = 1 → ∀ r : RatFunc (Qb p),
    act e (algebraMap (RatFunc (Qb p)) KK r) = algebraMap (RatFunc (Qb p)) KK r
  fin : ∃ B : Finset KK, ∀ z : KK, (∀ e : E, (e : GroupCrossedProductAtEveryPrime A).right = 1 → act e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set KK)
attribute [instance] Pre0AtEveryPrime.iF Pre0AtEveryPrime.iR Pre0AtEveryPrime.iK Pre0AtEveryPrime.iT

structure PreAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) extends Pre0AtEveryPrime A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : GroupCrossedProductAtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : GroupCrossedProductAtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1
  cusp : ∀ O : Place (Qb p) KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : E, (e : GroupCrossedProductAtEveryPrime A).right = 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → (e : GroupCrossedProductAtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹)

def WeightOneHoms₄AtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}

namespace Pre0AtEveryPrime
open AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.Pre0
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

def D : Subgroup X.F := T.E.comap CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl

open Classical in
def a (d : X.F) (z : T.KK) : T.KK := if h : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E then T.act ⟨_, h⟩ z else z

def x : T.KK := algebraMap (RatFunc (Qb p)) T.KK RatFunc.X

def M (V : Subgroup X.F) : IntermediateField (RatFunc (Qb p)) T.KK where
  carrier := {z | ∀ d ∈ T.D ⊓ V, T.a d z = z}
  mul_mem' := fun ha hb d hd => by
    have h : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  add_mem' := fun ha hb d hd => by
    have h : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_add, h1, h2]
  algebraMap_mem' := fun r d hd => by
    have h : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
    simp only [a, dif_pos h]
    exact T.fixX ⟨_, h⟩ rfl r
  inv_mem' := fun z ha d hd => by
    have h : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    simp only [a, dif_pos h] at h1 ⊢
    rw [map_inv₀, h1]

def SendsPlaceTo (d : X.F) (O O' : Place (Qb p) T.KK) : Prop := d ∈ T.D ∧ ∀ z, z ∈ O.1 ↔ T.a d z ∈ O'.1

def Par (V : Subgroup X.F) (O : Place (Qb p) T.KK) (t : T.KK) : Prop :=
  t ∈ T.M V ∧ t ≠ 0 ∧ O.1.valuation t < 1 ∧
    ∀ z ∈ T.M V, O.1.valuation z < 1 → O.1.valuation z ≤ O.1.valuation t

def Gen (V : Subgroup X.F) (O : Place (Qb p) T.KK) (ν : X.F) : Prop :=
  (∀ d, d ∈ Cyc ν ↔ d ∈ V ∧ T.SendsPlaceTo d O O) ∧ ∀ (t s : T.KK) (k : ℕ), T.Par V O t →
    O.1.valuation s ^ p ^ k = O.1.valuation t →
    O.1.valuation (T.a ν s / s - algebraMap (Qb p) T.KK (algClosureRootOfUnity p k)) < 1

def IsDifferentialFormOf₂ (V : Subgroup X.F) (w : X.F → ℂ_[p]) (g : T.KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) ∧
    (∀ v ∈ V, w v = form c (P v)) ∧ LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]

def Frm (V : Subgroup X.F) : Set T.KK := {g | ∃ w ∈ WeightOneHoms₄AtEveryPrime A V, T.IsDifferentialFormOf₂ V w g}

def KY (V : Subgroup X.F) : IntermediateField (Qb p) T.KK :=
  IntermediateField.adjoin (Qb p) {z | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, z = g / g'}

def Tower : Prop := ∀ z : T.KK, ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ T.KY V

def Br : Prop := ∃ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 ∧ T.SendsPlaceTo d O O

def SameImageCurve (T' : Pre0AtEveryPrime A) (V : Subgroup X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (g : Fin m → T.KK) (g' : Fin m → T'.KK),
    (∀ j, w j ∈ WeightOneHoms₄AtEveryPrime A V ∧ T.IsDifferentialFormOf₂ V (w j) (g j) ∧ T'.IsDifferentialFormOf₂ V (w j) (g' j)) →
    ∀ (k : ℕ) (f : MvPolynomial (Fin m) (Qb p)), f.IsHomogeneous k →
      (MvPolynomial.aeval g f = 0 ↔ MvPolynomial.aeval g' f = 0)

def RepresentsBranchPointsOverCusp₂ (V : Subgroup X.F) (y : X.F) (B : Finset (Place (Qb p) T.KK)) (h : Place (Qb p) T.KK → ℤ_[p]) : Prop :=
  (∀ O ∈ B, ∃ ν, ∃ v ∈ V, T.Gen V O ν ∧ ν ≠ 1 ∧ IsPadicPower₃ p (v * y * v⁻¹) (h O) ν) ∧
  (∀ O ∈ B, ∀ O' ∈ B, ∀ d ∈ V, T.SendsPlaceTo d O O' → O = O') ∧
  ∀ O ν, ∀ v ∈ V, T.Gen V O ν → ν ≠ 1 → ν ∈ Cyc (v * y * v⁻¹) → ∃ O0 ∈ B, ∃ d ∈ V, T.SendsPlaceTo d O0 O

def Lam (V : Subgroup X.F) (la : ℤ_[p]) : Prop :=
  ∀ (c : Fin X.n) (t : X.F) B h, T.RepresentsBranchPointsOverCusp₂ V (t * X.x c * t⁻¹) B h →
    ∑ O ∈ B, h O = (V.relIndex (Cyc (t * X.x c * t⁻¹)) : ℤ_[p]) * la

end Pre0AtEveryPrime
variable (p)

def GaloisTheoryStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    FiniteDimensional (RatFunc (Qb p)) (T.M V) ∧ IsGalois (T.M V) T.KK ∧
    (∀ γ : T.KK ≃ₐ[T.M V] T.KK, ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z) ∧
    (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V →
      Module.finrank (RatFunc (Qb p)) (T.M V') =
        (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V)) ∧
    (∀ z : T.KK, ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V') ∧
    (∀ O : Place (Qb p) T.KK, (∃ t, T.Par V O t) ∧ ∃! ν, T.Gen V O ν) ∧
    (∀ O O' : Place (Qb p) T.KK, (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.SendsPlaceTo d O O') ∧
    ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) → isAlgebraicOverSubfield G.FF (io T.x) →
      ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)

def DifferentialOfCharacterAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ WeightOneHoms₄AtEveryPrime A V, (∃! g, T.IsDifferentialFormOf₂ V w g) ∧ ∀ g, T.IsDifferentialFormOf₂ V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ WeightOneHoms₄AtEveryPrime A V' ∧ T.IsDifferentialFormOf₂ V' w g) ∧
      (∀ w' ∈ WeightOneHoms₄AtEveryPrime A V, ∀ g', T.IsDifferentialFormOf₂ V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHoms₄AtEveryPrime A V ∧
        T.IsDifferentialFormOf₂ V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v' = (e : GroupCrossedProductAtEveryPrime A) * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * (e : GroupCrossedProductAtEveryPrime A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : GroupCrossedProductAtEveryPrime A).right * (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ WeightOneHoms₄AtEveryPrime A V' ∧ T.IsDifferentialFormOf₂ V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)

def GaussPointLambdaExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∀ (c : Fin X.n) (t : X.F), ∃ B h, T.RepresentsBranchPointsOverCusp₂ V (t * X.x c * t⁻¹) B h) ∧ (∃! la, T.Lam V la) ∧
    ∀ la, T.Lam V la →
      (∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → V' ≤ V → T.Lam V' la' →
        (V'.relIndex V : ℤ_[p]) * la' = ((T.D ⊓ V').relIndex (T.D ⊓ V) : ℤ_[p]) * la) ∧
      (la ≠ 0 → IsOpen (T.D : Set X.F) ∧
        ∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → T.Lam V' la' → la' ≠ 0)

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Pnt_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A),
    (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F)
      (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin n → G.CC → G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧ io T.x ∉ G.C' ∧
      io T.x ∈ L ∧ isLogDerivations (G.ext hL) D ∧
      G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)) ∧
    ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) → io T.x ∉ G.C' →
      (∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK), LinearIndependent (Qb p) g →
        ∑ i, G.io (a i) * io (g i) = 0 → a = 0) ∧
      ∀ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
        (D : Fin n → G.CC → G.CC), io T.x ∈ L → isLogDerivations (G.ext hL) D → (∃ k, D k (io T.x) ≠ 0) ∧
        (∀ B : Finset T.KK, ∃ (L' : Subfield G.CC) (x1 : G.CC) (F' : Polynomial G.CC)
          (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') (D' : Fin n → G.CC → G.CC), L ≤ L' ∧ (∀ z ∈ B, io z ∈ L') ∧
          isLogDerivations (G.ext hL') D' ∧ ∀ k, ∀ s ∈ L, D' k s = D k s) ∧
        (∀ (L' : Subfield G.CC) (x1 : G.CC) (F' : Polynomial G.CC) (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F')
          (D' : Fin n → G.CC → G.CC), isLogDerivations (G.ext hL') D' → ∀ k, ∀ s ∈ L, s ∈ L' → D' k s = D k s) ∧
        ∀ (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 → ∀ z, io z ∈ L → ∀ k, D k (io z) = io (Dx z) * D k (io T.x)

def HomomorphismFormsExist₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)), -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      (∀ z : T.M V, (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) → z ∈ Submodule.span (Qb p) (Set.range g)) ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      ∀ l : X.F → ℤ_[p], IsHom p V l → ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν)

def Cus_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∀ (c c' : Fin X.n) (t t' d : X.F), d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) → d ∈ Cyc (t' * X.x c' * t'⁻¹) →
      c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c)) ∧
    ∃ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F),
      (∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s) ∧
      ∀ y : Fin N → X.F, (∀ i, y i = (t i * X.x (c i) * (t i)⁻¹) ^ V.relIndex (Cyc (t i * X.x (c i) * (t i)⁻¹))) →
        (∀ i, Cyc (y i) = Cyc (t i * X.x (c i) * (t i)⁻¹) ⊓ V) ∧
        (∀ l, IsHom p V l → ∑ i, l (y i) = 0) ∧
        ∀ r : Fin N → ℤ_[p], ∑ i, r i = 0 → (∃ l, IsHom p V l ∧ ∀ i, l (y i) = r i) ∧
          ∃ w ∈ WeightOneHoms₄AtEveryPrime A V, ∀ i, w (y i) = GaussFieldAbelConverse.zc p (r i)

def ConjugationStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (f : GroupCrossedProductAtEveryPrime A), ∃ (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK),
    (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s)) ∧
    φ T.x = T'.x ∧ (∀ e : GroupCrossedProductAtEveryPrime A, f * e * f⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
    (∀ (e : T.E) (e' : T'.E), (e' : GroupCrossedProductAtEveryPrime A) = f * e * f⁻¹ → ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
    (∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v' = f * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * f⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p f.right * ((f.right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHoms₄AtEveryPrime A V' ↔ w ∈ WeightOneHoms₄AtEveryPrime A V) ∧ ∀ g, T'.IsDifferentialFormOf₂ V' w' (φ g) ↔ T.IsDifferentialFormOf₂ V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.Br → T'.Br)

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def cjAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (e : GroupCrossedProductAtEveryPrime A) (v : X.F) : X.F := e.left * A.ρ1 e.right v * e.left⁻¹

abbrev glAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (e : GroupCrossedProductAtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

end

end AbsoluteGrothendieck.CrossedProductExtension.W77

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def IsEmbeddingOverAlgClosure₄AtEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)

def IsPtAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverAlgClosure₄AtEveryPrime T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)

end
variable (p)

def PerfectnessStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (_ : ArithAtEveryPrime X) (M : ModAtEveryPrime X), 2 ≤ X.n → M.IsFull → M.Perfect

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W80
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology AbsoluteGrothendieck.CrossedProductExtension.W72

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def StepZeroStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B), M'.V = M.V →
    (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    (∃ (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = 0 ∧ s.π = π) ∧
    ∀ A : ArithAtEveryPrime X, (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M'.V, M'.ab v = 0 → M'.ab (A.ρ1 u v) = 0) →
      ∃ (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = 0 ∧ s.π = π ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z') A

def BStep0AtEveryPrime : Prop := GaussPointExistence₃AtEveryPrime p → EmbeddingStatement p → StepZeroStatementAtEveryPrime p

end

end AbsoluteGrothendieck.CrossedProductExtension.W80

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  ex : GaussPointExistence₃AtEveryPrime p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPointAtEveryPrime p
  stepEx : StepsExistAtEveryPrime p
  step : StepPropertiesAtEveryPrime p
  nc : FamilyContainsLevelAtEveryPrime p
  tr : TransportPreservesMultiplicityAtEveryPrime p
  pair : TransportsAndPairsExistAtEveryPrime p
  cof : CofinalityStatementAtEveryPrime p
  r1 : LevelEtaRankOneAtEveryPrime p
  ab : AbelRelationGenusZeroAtEveryPrime p
  chow : ChowFormGenusZeroAtEveryPrime p
  hi : OldEtaComponentsGrowthBoundAtEveryPrime p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCuspsAtEveryPrime p
  hii : DeterminantFactorization.WeightOneFixedVectorAtEveryPrime p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  pnt : Pnt_Cut_atEveryPrime p
  cuspCondition₂ : Cus_Cut_atEveryPrime p
  perf : TowerFormsPoints.PerfectnessStatementAtEveryPrime p
  rank : TowerFormsPoints.RankFormulaAtEveryPrime p
  tw : TwistedActionFiniteOrbitEqZeroAtEveryPrime p
  finL : FiniteSetInFiniteExtension p
variable {p}

def StabilisersInCuspGroups₄AtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : GroupCrossedProductAtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹)
variable (p)

def CuspConditionAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0AtEveryPrime A, StabilisersInCuspGroups₄AtEveryPrime T

end

end AbsoluteGrothendieck.CrossedProductExtension.W77

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  ex : GaussPointExistence₃AtEveryPrime p
  hy : EtaExistsUnique p
  fn : FunAuxiliaryStatement p
  cl : ClassesOfPointAtEveryPrime p
  pt : GenusZeroSectionGivesBlockAtEveryPrime p
  add : RankAdditivityAtEveryPrime p
  stepEx : StepsExistAtEveryPrime p
  step : StepPropertiesAtEveryPrime p
  nc : FamilyContainsLevelAtEveryPrime p
  r1 : LevelEtaRankOneAtEveryPrime p
  ab : AbelRelationGenusZeroAtEveryPrime p
  ax : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariantsAtEveryPrime
  res : GaussFieldAbelConverse.RestrictionStatement
  ker : GaussFieldAbelConverse.DerivationKernelConstants
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  gal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  lam : GaussPointLambdaExistsAtEveryPrime p
  cap : QuotientByCuspInertiaAtEveryPrime p
  bas : BasicStatementAtEveryPrime p
  h1 : GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime
  o1 : SenSplittingMarkedGroup.galoisDataGivesSenOperatorAtEveryPrime
  pnt : Pnt_Cut_atEveryPrime p
  cuspCondition₂ : Cus_Cut_atEveryPrime p
  conj : ConjugationStatementAtEveryPrime p
variable {p}

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def OmZAtEveryPrime (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) : Prop :=
  ∀ j, T.IsDifferentialFormOf₂ M.V (fun v => form (z.c j) (M.ab v)) (g j)

def GensAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ V ∧ (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b

def TwoAtEveryPrime (T : Pre0AtEveryPrime A) (N : Subgroup X.F) : Prop :=
  ∃ g ∈ T.Frm N, ∃ g' ∈ T.Frm N, LinearIndependent (Qb p) ![g, g']

end
variable (p)

def AlgebraicFormsSpanAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), (L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
    (∀ j, (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHoms₄AtEveryPrime A M.V) ∧ ∀ w ∈ WeightOneHoms₄AtEveryPrime A M.V,
      (M.IsFull ∨ ∀ v ∈ M.V, M.ab v = 0 → w v = 0) → ∃ a : Fin (M.d + 1) → Qb p,
        ∀ v ∈ M.V, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v)

def GeneratorsOpenStabiliserAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (B0 : Finset T.KK),
    IsOpen (V : Set X.F) → (∀ b ∈ B0, b ∈ T.M V) → ∃ B U, B0 ⊆ B ∧ GensAtEveryPrime T V B U

def HyperplanePointGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime z.G io → ∑ j, z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
      ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
        ∃ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ M.V ∧ (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
          (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProductAtEveryPrime A).left)

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)
variable {p}

def IsClassOfPoint₃AtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  z.Cl x ∧ IsPtAtEveryPrime T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
    ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
      ∃ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ M.V ∧ (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
        (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProductAtEveryPrime A).left)
variable (p)

def TowerHasBranchPointAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → ∃ T : PreAtEveryPrime A, T.Tower ∧ T.Br

end

end AbsoluteGrothendieck.CrossedProductExtension.L1

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspClassesMultiplicityOneAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) →
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧ ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N0 →
    ∃ (y : X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (q : ℕ) (f : Fin (q + 1) → X.F)
      (α : Fin (q + 1) → Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), M.V ≤ U ∧ y ∈ M.V ∧
      Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z) A ∧
      (∀ u ∈ U, u * y * u⁻¹ ∈ M.V ∧ M.ab (u * y * u⁻¹) = 0) ∧
      (∀ w ∈ WeightOneHoms₄AtEveryPrime A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
      f 0 = 1 ∧ (∀ i, f i ∈ U) ∧ (∀ u ∈ U, ∃! i, u * (f i)⁻¹ ∈ M.V) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ i, z.m (∑ j, z.G.θ j * z.G.io (α i j)) = 1 ∧
        ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V,
          v * X.ρ σ (f i * y * (f i)⁻¹) * v⁻¹ ∈ Cyc (f i * y * (f i)⁻¹) → ∀ j, form (z.c j) (M.ab v) =
            α i j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α i j) ∧
      (∀ i i', Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) (∑ j, z.G.θ j * z.G.io (α i' j)) → i = i') ∧
      ∀ x, z.Cl x → z.eta x = 0 → ∃ i, Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) x

def HyperplaneClassEigensectionValuesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC) (x : z.G.CC)
    (q : z.G.De → X.F), (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U →
    ∑ j, z.G.θ j * io (g j) = 0 → IsClassOfPoint₃AtEveryPrime T.toPre0AtEveryPrime z B U io x q → ∀ k, ∃ w ∈ z.K x, ∀ i, yBAtEveryPrime z w i = - z.eta x i k

end

end AbsoluteGrothendieck.CrossedProductExtension.L1

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
export _root_.AbsoluteGrothendieck.W77 (scAtEveryPrime scSAtEveryPrime cHAtEveryPrime)
export _root_.AbsoluteGrothendieck.CrossedProductExtension.W77 (cjAtEveryPrime glAtEveryPrime)

structure ScAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) where
  M : ℕ → ModAtEveryPrime X
  z : ∀ l, PtAtEveryPrime (M l)
  s : ∀ l, StepAtEveryPrime (z l) (z (l + 1))
  full : ∀ l, (M l).IsFull
  kpos : ∀ l, 1 ≤ (s l).k
  alg : ∀ l, (L0.PtAtEveryPrime.AlgAtEveryPrime (z l)) A
  lev0 : (z 0).Level
  E0 : Subgroup (GroupCrossedProductAtEveryPrime A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  mem0 : ∀ e : GroupCrossedProductAtEveryPrime A, e ∈ E0 ↔ e.left ∈ (M 0).V ∧ glAtEveryPrime e ∈ U0
  N : ∀ l, GroupCrossedProductAtEveryPrime A → Matrix (Fin ((M l).d + 1)) (Fin ((M l).d + 1)) ℂ_[p]
  N_int : ∀ l, ∀ e ∈ E0, ∀ i j, ‖N l e i j‖ ≤ 1
  N_eq : ∀ l, ∀ e ∈ E0, ∀ v ∈ (M l).V, cjAtEveryPrime e v ∈ (M l).V ∧ ∀ i, form ((z l).c i) ((M l).ab (cjAtEveryPrime e v)) =
    chi p (glAtEveryPrime e) * ∑ j, N l e i j * glAtEveryPrime e • form ((z l).c j) ((M l).ab v)
  N_zero : ∀ e ∈ E0, N 0 e = 1
  N_blk : ∀ l, ∀ e ∈ E0, (s l).Blk (s l) (N (l + 1) e)
  n3 : ∀ l, L1.N3AtEveryPrime X (M l).V

namespace ScAtEveryPrime
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Sc
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (S : ScAtEveryPrime A)

abbrev V (l : ℕ) : Subgroup X.F := (S.M l).V

abbrev J (l : ℕ) : Type := Fin ((S.M l).d + 1)

abbrev C (l : ℕ) : Type := (S.z l).G.CC

abbrev k (l : ℕ) : ℕ := (S.s l).k

def ι0 : ∀ l, S.J 0 → S.J l
  | 0 => id
  | l + 1 => fun j => (S.s l).ι (ι0 l j)

def φ0 : ∀ l, S.C 0 →+* S.C l
  | 0 => RingHom.id _
  | l + 1 => (S.s l).φ.comp (φ0 l)

def nv (l : ℕ) (e : GroupCrossedProductAtEveryPrime A) (y : S.J l → S.C 0) : S.J l → S.C 0 := ((S.N l e).map (S.z 0).G.io) *ᵥ y

abbrev nF (l : ℕ) (v : X.F) (y : S.J l → S.C 0) : S.J l → S.C 0 := S.nv l (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v) y

def Big (κ : (M0 : ModAtEveryPrime X) → PtAtEveryPrime M0 → ModAtEveryPrime X → ℕ) : Prop := ∀ l, κ (S.M 0) (S.z 0) (S.M l) ≤ S.k l

end ScAtEveryPrime

structure ApAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) extends ScAtEveryPrime A where
  e : ℕ → ∀ l, Fin ((M l).d + 1) → ℕ
  e0 : ∀ t j, e t 0 j = 0
  eι : ∀ t l j, e t (l + 1) ((s l).ι j) = e t l j
  big : ∀ t l j, j ∉ Set.range (s l).ι → t ≤ e t (l + 1) j
  same : ∀ t l j j', j ∉ Set.range (s l).ι → j' ∉ Set.range (s l).ι → e t (l + 1) j = e t (l + 1) j'

namespace ApAtEveryPrime
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Ap
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : ApAtEveryPrime A)

abbrev zt (t l : ℕ) : PtAtEveryPrime (Φ.M l) := scAtEveryPrime (Φ.z l) (Φ.e t l)

abbrev st (t l : ℕ) : StepAtEveryPrime (Φ.zt t l) (Φ.zt t (l + 1)) := scSAtEveryPrime (Φ.s l) (Φ.e t l) (Φ.e t (l + 1)) (Φ.eι t l)

end ApAtEveryPrime

open Classical in
structure FamAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) extends ApAtEveryPrime A where
  lev : ∀ t l, (toApAtEveryPrime.zt t l).Level
  fine : ∀ t l : ℕ, ∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ (toApAtEveryPrime.st t l).Fine μ C
  hi : ∀ t l x', (toApAtEveryPrime.zt t (l + 1)).Cl x' → ∀ i j,
    ‖(toApAtEveryPrime.zt t (l + 1)).eta x' i ((s l).ι j)‖ ≤ (p : ℝ) ^ (((s l).k : ℝ) + cHAtEveryPrime (M l))
  pair : ∀ t l (T : TrAtEveryPrime (toApAtEveryPrime.zt t l) (toApAtEveryPrime.zt t l)) (T' : TrAtEveryPrime (toApAtEveryPrime.zt t (l + 1)) (toApAtEveryPrime.zt t (l + 1))) (v : X.F),
    T'.y.Conj v → (toApAtEveryPrime.st t l).Compat (toApAtEveryPrime.st t l) T T' → ∀ x' κ, (toApAtEveryPrime.zt t (l + 1)).Cl x' →
      (toApAtEveryPrime.st t l).Clu x' κ → (toApAtEveryPrime.st t l).Clu (T'.map x') (T.map κ)
  n : ℕ → ℕ
  rep : ∀ l, Fin (n l) → ℕ → (z l).G.CC
  reps : ∀ l, ∀ᶠ t in NonprincipalUltrafilter, Function.Injective (fun x => rep l x t) ∧
    (toApAtEveryPrime.zt t l).Reps (Finset.univ.image fun x => rep l x t)
  rep0 : ∀ x t, rep 0 x t = rep 0 x 0
  m : ∀ l, Fin (n l) → ℕ
  hm : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, (toApAtEveryPrime.zt t l).m (rep l x t) = m l x
  par : ∀ l, Fin (n (l + 1)) → Fin (n l)
  clu : ∀ l, Fin (n (l + 1)) → (M l).B
  limitVector_eventually : ∀ l x', ∀ᶠ t in NonprincipalUltrafilter,
    (toApAtEveryPrime.st t l).Clu (rep (l + 1) x' t) (rep l (par l x') t + show (z l).G.CC from (toApAtEveryPrime.zt t l).β (clu l x'))

namespace FamAtEveryPrime
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Fam
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

abbrev I (l : ℕ) : Type := Fin (Φ.n l)

def x0 (x : Φ.I 0) : Φ.C 0 := Φ.rep 0 x 0

def ancestorZero : ∀ l, Φ.I l → Φ.I 0
  | 0 => id
  | l + 1 => fun x => ancestorZero l (Φ.par l x)

inductive IsAncestor₇ {m : ℕ} (x : Φ.I m) : ∀ l, Φ.I l → Prop
  | refl : IsAncestor₇ x m x
  | step (l : ℕ) (x' : Φ.I (l + 1)) : IsAncestor₇ x (l + 1) x' → IsAncestor₇ x l (Φ.par l x')

def et (l : ℕ) (x : Φ.I l) (t : ℕ) (i : Fin (Φ.M l).h) (b : Φ.J 0) : Φ.C l :=
  (Φ.zt t l).eta (Φ.rep l x t) i (Φ.ι0 l b)

def Y (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) (b : Φ.J 0) : Φ.C l :=
  (Φ.z l).G.frm ((Φ.z l).c j) fun i => Φ.et l x t i b

def LevelZeroCoordinates (x : Φ.I 0) (a b : Φ.J 0) : Φ.C 0 := (Φ.z 0).E (Φ.x0 x) a b

def PointTendsTo₇ (l : ℕ) (x : Φ.I l) (y : Φ.J l → Φ.C 0) : Prop :=
  ∀ b j j', Tendsto (fun t => Φ.Y l x t j b * Φ.φ0 l (y j') - Φ.Y l x t j' b * Φ.φ0 l (y j)) NonprincipalUltrafilter (𝓝 0)

def IsVisiblePoint₄ (l : ℕ) (x : Φ.I l) (a : Φ.J 0) : Prop :=
  ∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).IsVisible₂ fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)

def VisiblePointLimits₃ (a : Φ.J 0) (l : ℕ) : Set (Φ.J l → Φ.C 0) := {y | y (Φ.ι0 l a) = 1 ∧ ∃ x, Φ.IsVisiblePoint₄ l x a ∧ Φ.PointTendsTo₇ l x y}

def Chain (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ l, y l ∈ Φ.VisiblePointLimits₃ a l ∧ ∀ j, y (l + 1) ((Φ.s l).ι j) = y l j

def CongruentAtLevel₄ (l : ℕ) (b b' : (Φ.M l).B) : Prop := ∀ i, (p : ℤ_[p]) ^ Φ.k l ∣ b i - b' i

def IsPair (i : ℕ) (v : X.F) (δ : ℕ → (Φ.z i).G.De) (T : ∀ l, Φ.I l → Φ.I l) : Prop :=
  (∀ l, i ≤ l → Function.Bijective (T l) ∧ (∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) ∧
    ∀ (x : Φ.I l) (y y' : Φ.J l → Φ.C 0), Φ.PointTendsTo₇ l x y →
      (∀ᶠ t in NonprincipalUltrafilter, ∀ j, (δ t).1 (Φ.φ0 i (y j)) = Φ.φ0 i (y' j)) → Φ.PointTendsTo₇ l (T l x) (Φ.nF l v y')) ∧
  ∀ (x : Φ.I i) (b : (Φ.M i).B), (∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t i).β (Φ.rep i x t) ((δ t).1 (Φ.rep i x t)) ∧
      Φ.CongruentAtLevel₄ i ((Φ.zt t i).P (Φ.rep i x t) (δ t)) b) →
    T i x = x ∧ ∀ x', Φ.par i x' = x → Φ.CongruentAtLevel₄ i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + b + (Φ.M i).ab v)

def IsEmbeddingOverPadicAlgClosure₄ {K : Type} [Field K] [Algebra (Qb p) K] (τ : K →+* Φ.C 0) : Prop :=
  ∀ s : Qb p, τ (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] s)

def GeneratedByMatrixFamily (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) : Prop :=
  IntermediateField.adjoin (Qb p) {u : T.KK | ∃ l j, u = f l j} = ⊤ ∧ T.E ≤ Φ.E0 ∧
  (∀ l j, f (l + 1) ((Φ.s l).ι j) = f l j) ∧ (∃ j, T.x = f 0 j) ∧
  (∀ τ : T.KK →+* Φ.C 0, Φ.IsEmbeddingOverPadicAlgClosure₄ τ → ∀ (e : T.E) (l : ℕ),
    Φ.nv l e (fun j => τ (T.act e (f l j))) = fun j => τ (f l j)) ∧
  ∀ v ∈ Φ.V 0, ∀ τ τ' : T.KK →+* Φ.C 0, Φ.IsEmbeddingOverPadicAlgClosure₄ τ → Φ.IsEmbeddingOverPadicAlgClosure₄ τ' →
    (∀ l, Φ.nF l v (fun j => τ' (f l j)) = fun j => τ (f l j)) → v ∈ T.D ∧ ∀ u, τ' u = τ (T.a v u)

def MapsGeneratorsToChain₇ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) : Prop :=
  Φ.IsEmbeddingOverPadicAlgClosure₄ τ ∧ τ T.x ∉ (Φ.z 0).G.C' ∧ Φ.Chain a fun l j => τ (f l j)

def Cov (T : Pre0AtEveryPrime A) (τ : T.KK →+* Φ.C 0) (σ : (Φ.z 0).G.De) (d : X.F) : Prop :=
  d ∈ T.D ∧ ∀ u, σ.1 (τ u) = τ (T.a d u)

def IsDecompositionLift₃ (T : Pre0AtEveryPrime A) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  ∀ σ, (∃ d, Φ.Cov T τ σ d) → Φ.Cov T τ σ (q σ)

end FamAtEveryPrime

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  ex : GaussPointExistence₃AtEveryPrime p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPointAtEveryPrime p
  stepEx : StepsExistAtEveryPrime p
  step : StepPropertiesAtEveryPrime p
  nc : FamilyContainsLevelAtEveryPrime p
  tr : TransportPreservesMultiplicityAtEveryPrime p
  pair : TransportsAndPairsExistAtEveryPrime p
  cof : CofinalityStatementAtEveryPrime p
  r1 : LevelEtaRankOneAtEveryPrime p
  ab : L1.AbelRelationAnyGenusAtEveryPrime p
  chow : L1.ChowFormAnyGenusAtEveryPrime p
  n3 : SmallSubgroupCleanQuotientRankGeThreeAtEveryPrime p
  hi : OldEtaComponentsGrowthBoundAtEveryPrime p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCuspsAtEveryPrime p
  hii : DeterminantFactorization.WeightOneFixedVectorAtEveryPrime p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  pnt : Pnt_Cut_atEveryPrime p
  cuspCondition₂ : Cus_Cut_atEveryPrime p
  perf : TowerFormsPoints.PerfectnessStatementAtEveryPrime p
  rank : TowerFormsPoints.RankFormulaAtEveryPrime p
  tw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₃ p
  finL : FiniteSetInFiniteExtension p
variable {p}

def PlaceStabilisersInCuspGroupsAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : GroupCrossedProductAtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹)

def FinitelyManyRamifiedPlaces₃AtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) : Prop :=
  ∃ S : Finset (Place (Qb p) T.KK), ∀ (O : Place (Qb p) T.KK) (e : T.E), (e : GroupCrossedProductAtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) →
    ∃ O0 ∈ S, ∃ d : T.E, (d : GroupCrossedProductAtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ T.act d z ∈ O.1

def FreeAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ v ∈ Φ.V 0, (∀ l, Φ.nF l v (y l) = y l) → v = 1

def PPAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK)
    (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  (∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₇ m x (fun j => τ (f m j)) →
    (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) = - (Φ.z 0).G.hy fun δ => (Φ.M 0).ab (q δ)) ∧
  ∃ x : Φ.I 0, Φ.LevelZeroCoordinates x a a ≠ 0 ∧ ∀ i,
    (∀ j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
      - Φ.LevelZeroCoordinates x a b * τ (f i j)) ∧
    ∀ 𝒴 : ContinuousPadicComplexHoms p (Φ.V i) →ₗ[ℂ_[p]] Φ.C 0, IsEvAtEveryPrime (Φ.z i) (fun j => τ (f i j)) 𝒴 →
      ∀ (l : X.F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p (Φ.V i)), IsHom p (Φ.V i) l →
        (∀ v : Φ.V i, (φ : Φ.V i → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
        ∀ b, (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = - Φ.LevelZeroCoordinates x a b * 𝒴 φ
variable (p)

def LevelMatricesCocycleAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (S : ScAtEveryPrime A) (l : ℕ),
    (∀ e ∈ S.E0, ∀ e' ∈ S.E0, S.N l (e * e') = S.N l e * (S.N l e').map fun c => glAtEveryPrime e • c) ∧
    (∀ v ∈ S.V l, S.N l (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v) = 1) ∧
    (∀ e ∈ S.E0, (∀ i j, S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j) = S.N l e i j) ∧
      (∀ i j, ∃ a : Qb p, S.N l e i j = algebraMap (Qb p) ℂ_[p] a) ∧
      (∀ y b, S.nv l e y (S.ι0 l b) = y (S.ι0 l b)) ∧
      ∀ y j, S.nv (l + 1) e y ((S.s l).ι j) = S.nv l e (fun j' => y ((S.s l).ι j')) j) ∧
    (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ S.U0 ∧
      ∀ e : GroupCrossedProductAtEveryPrime A, e.left ∈ S.V l → glAtEveryPrime e ∈ U → e ∈ S.E0 ∧ S.N l e = 1) ∧
    (∀ v, CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v ∈ S.E0 ↔ v ∈ S.V 0) ∧ S.V (l + 1) ≤ S.V l ∧ S.V l ≤ S.V 0 ∧
    IsOpen (S.V l : Set X.F) ∧ (∀ v ∈ S.V 0, ∀ w ∈ S.V l, v * w * v⁻¹ ∈ S.V l) ∧
    (∀ v ∈ S.V 0, ∀ v' ∈ S.V 0, ∀ y, S.nF l (v * v') y = S.nF l v (S.nF l v' y)) ∧ (∀ y, S.nF l 1 y = y) ∧
    (S.V (l + 1)).relIndex (S.V l) = p ^ (S.k l * (S.M l).h) ∧
    (S.M l).R - 1 = (S.V l).relIndex (S.V 0) * ((S.M 0).R - 1) ∧ l ≤ (S.V l).relIndex (S.V 0) ∧
    p ^ (∑ i ∈ Finset.range l, S.k i) ≤ (S.V l).relIndex (S.V 0) ∧
    Function.Injective (S.ι0 l) ∧ (∀ c, ‖S.φ0 l c‖ = ‖c‖) ∧ (∀ c, S.φ0 l ((S.z 0).G.io c) = (S.z l).G.io c) ∧
    ∀ j, S.φ0 l ((S.z 0).G.θ j) = (S.z l).G.θ (S.ι0 l j)

def StableStepChainsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
    (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3AtEveryPrime X V) → ∀ κ : KapAtEveryPrime X, ∃ S : ScAtEveryPrime A, S.Big κ ∧
      (⟨S.M 0, S.z 0⟩ : Σ M : ModAtEveryPrime X, PtAtEveryPrime M) = ⟨M, z⟩

def ApproximantFamilyExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), (∀ S : ScAtEveryPrime A, ∃ Φ : FamAtEveryPrime A, Φ.toApAtEveryPrime.toScAtEveryPrime = S) ∧
    ∀ (Φ : FamAtEveryPrime A) (W : Subgroup X.F), IsOpen (W : Set X.F) → ∃ l, Φ.V l ≤ W

def PairsPermuteClassesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A) (i : ℕ), ∀ v ∈ Φ.V i,
    ∀ δ : ℕ → (Φ.z i).G.De, ∃ T, Φ.IsPair i v δ T

open Classical in
def AncestorLimitsBaseLevelAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A),
    (∀ (l : ℕ) (x : Φ.I l),
      (∀ a b, Tendsto (fun t => Φ.Y l x t (Φ.ι0 l a) b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.LevelZeroCoordinates (Φ.ancestorZero l x) a b)))) ∧
      (∃ C : ℝ, ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, ‖Φ.Y l x t j b‖ ≤ C) ∧
      (∀ a y, Φ.PointTendsTo₇ l x y → y (Φ.ι0 l a) = 1 → Φ.LevelZeroCoordinates (Φ.ancestorZero l x) a a ≠ 0 ∧
        (∀ j b, Tendsto (fun t => Φ.Y l x t j b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.LevelZeroCoordinates (Φ.ancestorZero l x) a b * y j)))) ∧
        (∀ y', Φ.PointTendsTo₇ l x y' → y' (Φ.ι0 l a) = 1 → y' = y) ∧ Φ.PointTendsTo₇ 0 (Φ.ancestorZero l x) fun j => y (Φ.ι0 l j)) ∧
      0 < Φ.m l x ∧ (∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).Cl (Φ.rep l x t)) ∧
      ∀ b : (Φ.M l).B,
        ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentAtLevel₄ l (Φ.clu l x') b), Φ.m (l + 1) x' = Φ.m l x) ∧
    (∀ l, ∑ x, Φ.m l x + 1 = (Φ.M l).R) ∧
    (∀ (l : ℕ) (x' : Φ.I (l + 1)),
      (∀ j b, Tendsto (fun t => Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)) NonprincipalUltrafilter (𝓝 0)) ∧
      (∀ y', Φ.PointTendsTo₇ (l + 1) x' y' → Φ.PointTendsTo₇ l (Φ.par l x') fun j => y' ((Φ.s l).ι j)) ∧
      ∀ a y (𝒴 : ContinuousPadicComplexHoms p (Φ.V (l + 1)) →ₗ[ℂ_[p]] Φ.C 0), Φ.PointTendsTo₇ (l + 1) x' y → y (Φ.ι0 (l + 1) a) = 1 →
        IsEvAtEveryPrime (Φ.z (l + 1)) y 𝒴 → ∀ (i : Fin (Φ.M (l + 1)).h) (φ : ContinuousPadicComplexHoms p (Φ.V (l + 1))),
        (∀ v : Φ.V (l + 1), (φ : Φ.V (l + 1) → ℂ_[p]) v = GaussFieldAbelConverse.zc p ((Φ.M (l + 1)).ab v i)) → ∀ b,
          ‖Φ.LevelZeroCoordinates (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l))) ∧
    Function.Injective Φ.x0 ∧ (Φ.z 0).Reps (Finset.univ.image Φ.x0) ∧
    (∀ t, Φ.zt t 0 = Φ.z 0) ∧
    ∀ x : Φ.I 0, Φ.m 0 x = (Φ.z 0).m (Φ.x0 x) ∧ (∀ t j b, Φ.Y 0 x t j b = Φ.LevelZeroCoordinates x j b) ∧
      (∀ y, y ≠ 0 → (Φ.PointTendsTo₇ 0 x y ↔ (Φ.z 0).HasBlockPointAt (Φ.x0 x) y)) ∧
      ∀ a, Φ.IsVisiblePoint₄ 0 x a ↔ (Φ.z 0).IsVisible₂ fun j => Φ.LevelZeroCoordinates x j a

def LimitPointPropertiesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l : ℕ),
    (∀ x : Φ.I l, Φ.IsVisiblePoint₄ l x a → Φ.LevelZeroCoordinates (Φ.ancestorZero l x) a a ≠ 0 → ∃ y ∈ Φ.VisiblePointLimits₃ a l, Φ.PointTendsTo₇ l x y) ∧
    ∀ y ∈ Φ.VisiblePointLimits₃ a l,
      (∀ e ∈ Φ.E0, ∀ (K : Type) [Field K] [Algebra (Qb p) K] (f : Φ.J l → K) (τ τ' : K →+* Φ.C 0),
        Φ.IsEmbeddingOverPadicAlgClosure₄ τ → (∀ j, τ (f j) = y j) →
        (∀ s : Qb p, τ' (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (glAtEveryPrime e s))) →
        ∑ j, (Φ.z 0).G.θ j * τ' (f (Φ.ι0 l j)) = 0 → Φ.nv l e (fun j => τ' (f j)) ∈ Φ.VisiblePointLimits₃ a l) ∧
      Algebra.trdeg (PadicAlgCl p) (RatioFieldOverAlgClosure p y) = 1 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      (∃ j, y (Φ.ι0 l j) ∉ (Φ.z 0).G.C') ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 ∧
      (∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j)) ∧
      ∀ y' : Φ.J l → ℂ_[p], IsSpecializationOverAlgClosure p y y' → (∀ j, y' (Φ.ι0 l j) = 0) → y' = 0

open Classical in
def VisibleClassSumOnChainsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0), ∀ y0 ∈ Φ.VisiblePointLimits₃ a 0,
    ∀ Good : Φ.I 0 → Prop,
    (∀ y, Φ.Chain a y → y 0 = y0 → ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₇ m x (y m) → Good (Φ.ancestorZero m x)) →
    ∃ (N : ℕ) (w : Φ.I 0 → ℕ), N ≠ 0 ∧ (∀ x, w x ≠ 0 → Φ.PointTendsTo₇ 0 x y0 ∧ Good x) ∧ ∀ j b,
      (N : Φ.C 0) * ∑ x ∈ Finset.univ.filter (fun x => Φ.PointTendsTo₇ 0 x y0), (Φ.m 0 x : Φ.C 0) * Φ.LevelZeroCoordinates x j b =
        ∑ x, (w x : Φ.C 0) * Φ.LevelZeroCoordinates x j b

def OrbitCountBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0),
    (∀ l m, l ≤ m → ∀ (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0), (∀ i, f i ∈ Φ.VisiblePointLimits₃ a m) →
      (∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) → n < (Φ.M l).R) ∧
    (∀ (l n : ℕ) (f : Fin n → ∀ m, Φ.J m → Φ.C 0), (∀ i, Φ.Chain a (f i)) →
      (∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) → n < (Φ.M l).R) ∧
    ∀ y, Φ.Chain a y → FreeAtEveryPrime Φ y → ∀ l, ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₇ m x (y m) ∧ Φ.IsAncestor₇ x l x'}.ncard < (Φ.M 0).R

def FreenessStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → FreeAtEveryPrime Φ y

def TowerPropertyAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0),
    Φ.Chain a y → FreeAtEveryPrime Φ y → ∃ (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0),
      Φ.GeneratedByMatrixFamily T f ∧ Φ.MapsGeneratorsToChain₇ a T f τ ∧ ∀ l j, τ (f l j) = y l j

def CuspConditionAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0AtEveryPrime A, PlaceStabilisersInCuspGroupsAtEveryPrime T

def TowerStabiliserGroupAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ →
    FreeAtEveryPrime Φ (fun l j => τ (f l j)) ∧ (∃ q, Φ.IsDecompositionLift₃ T τ q) ∧
    (∀ q, Φ.IsDecompositionLift₃ T τ q → ∀ l, ∃ W : Subgroup (Φ.z 0).G.De,
      (∀ σ, σ ∈ W ↔ Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V l) ∧ (Φ.z 0).G.HoldsOnOpenGaussSubgroup (· ∈ W) ∧ W.index < (Φ.M l).R ∧
      (∀ σ ∈ W, ∀ σ' ∈ W, q (σ * σ') = q σ * q σ') ∧
      ∀ (h : ℕ) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p (Φ.V l) fun v => P v i) →
        (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => P (q σ)) ∧
    ∀ (l : ℕ) (y' : Φ.J l → Φ.C 0), Spec p (fun j => τ (f l j)) y' → y' ≠ 0 →
      ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0 →
      ∃ (τ' : T.KK →+* Φ.C 0) (la : Φ.C 0), Φ.MapsGeneratorsToChain₇ a T f τ' ∧ ∀ j, y' j = la * τ' (f l j)

def TowerPointPropertyAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
      Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ → Φ.IsDecompositionLift₃ T τ q → PPAtEveryPrime Φ a T f τ q

def RamificationLocusFiniteAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ →
      (∀ τ' q, Φ.MapsGeneratorsToChain₇ a T f τ' → Φ.IsDecompositionLift₃ T τ' q → PPAtEveryPrime Φ a T f τ' q) → PlaceStabilisersInCuspGroupsAtEveryPrime T → FinitelyManyRamifiedPlaces₃AtEveryPrime T

def TowerFieldIsUnionOfCurveFieldsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : PreAtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F), Φ.GeneratedByMatrixFamily T.toPre0AtEveryPrime f →
    Φ.MapsGeneratorsToChain₇ a T.toPre0AtEveryPrime f τ → Φ.IsDecompositionLift₃ T.toPre0AtEveryPrime τ q → PPAtEveryPrime Φ a T.toPre0AtEveryPrime f τ q → T.Tower

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

abbrev glAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

def TrnAtEveryPrime (f : GroupCrossedProductAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v v', CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v' = f * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * f⁻¹ →
    (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (glAtEveryPrime f) * glAtEveryPrime f • w v

def GoodAtEveryPrime (T : Pre0AtEveryPrime A) (f : GroupCrossedProductAtEveryPrime A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (glAtEveryPrime f s)) ∧
  ∀ (V V' : Subgroup X.F) (w1 w2 w1' w2' : X.F → ℂ_[p]) (g1 g2 g1' g2' : T.KK), IsOpen (V : Set X.F) →
    w1 ∈ WeightOneHoms₄AtEveryPrime A V → w2 ∈ WeightOneHoms₄AtEveryPrime A V → TrnAtEveryPrime f V V' w1 w1' → TrnAtEveryPrime f V V' w2 w2' → T.IsDifferentialFormOf₂ V w1 g1 → T.IsDifferentialFormOf₂ V w2 g2 →
    T.IsDifferentialFormOf₂ V' w1' g1' → T.IsDifferentialFormOf₂ V' w2' g2' → ψ (g1 / g2) = g1' / g2'

def MxAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Prop :=
  ∀ s ∈ V, ∀ ψ : T.KK →+* T.KK, GoodAtEveryPrime T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl s) ψ → s ∈ T.D

def LeadAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (W : Subgroup X.F) (y : X.F) : Prop :=
  ∀ w ∈ WeightOneHoms₄AtEveryPrime A W, ∀ w' ∈ WeightOneHoms₄AtEveryPrime A W, ∀ g g' : T.KK, T.IsDifferentialFormOf₂ W w g → T.IsDifferentialFormOf₂ W w' g' → w y = 0 → w' y ≠ 0 →
    O.1.valuation g < O.1.valuation g'

def IsCuspidalPlace₂AtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (I : Subgroup X.F) : Prop :=
  ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∀ y ∈ I ⊓ W, LeadAtEveryPrime T O W y

def FixAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) : Prop := ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1

def SectAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : Fin (M.d + 1) → ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ M.V ∧
    glAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) = (u : padicAbsGaloisGroup p) ∧ FixAtEveryPrime T O e ∧
    ∀ j, form (z.c j) (M.ab (e : GroupCrossedProductAtEveryPrime A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j

def FormsHaveLargerOrderAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Prop :=
  (∃ j g, T.IsDifferentialFormOf₂ M.V (fmAtEveryPrime z j) g ∧ g ≠ 0) ∧ ∃ w ∈ WeightOneHoms₄AtEveryPrime A M.V, ∃ g0, T.IsDifferentialFormOf₂ M.V w g0 ∧
    ∀ j g, T.IsDifferentialFormOf₂ M.V (fmAtEveryPrime z j) g → O.1.valuation g < O.1.valuation g0

def DatAtEveryPrime (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK)
    (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  (L0.PtAtEveryPrime.AlgAtEveryPrime z) A ∧ OmZAtEveryPrime T z g ∧ g ≠ 0 ∧ GensAtEveryPrime T M.V B U ∧ z.Grp U ∧ ∀ j, g j ∈ B

def IsZeroWithClass₃AtEveryPrime (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  ∑ j, z.G.θ j * io (g j) = 0 ∧ z.Cl x ∧ IsPtAtEveryPrime T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
  (∀ k, ∃ w ∈ z.K x, ∀ i, ∑ r, W72.ev0 w r * z.G.zp (M.ab (M.b r) i) = z.G.hy (fun δ => M.ab (q δ)) i k) ∧
  ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
    ∃ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ M.V ∧ glAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) = (u : padicAbsGaloisGroup p) ∧
      (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProductAtEveryPrime A).left)

def IsConjugateTower₃AtEveryPrime (T T' : PreAtEveryPrime A) (g : X.F) (φ : T.KK ≃+* T'.KK) : Prop :=
  (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧ φ T.x = T'.x ∧
  (∀ e : GroupCrossedProductAtEveryPrime A, CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl g * e * (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl g)⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
  (∀ (e : T.E) (e' : T'.E), (e' : GroupCrossedProductAtEveryPrime A) = CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl g * (e : GroupCrossedProductAtEveryPrime A) * (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl g)⁻¹ →
    ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
  ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
    (∀ v, (g * v * g⁻¹ ∈ V' ↔ v ∈ V) ∧ w' (g * v * g⁻¹) = w v) →
    IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHoms₄AtEveryPrime A V' ↔ w ∈ WeightOneHoms₄AtEveryPrime A V) ∧ ∀ γ, T'.IsDifferentialFormOf₂ V' w' (φ γ) ↔ T.IsDifferentialFormOf₂ V w γ

def BaseAtEveryPrime (A : ArithAtEveryPrime X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) : Prop :=
  IsCuspGeneratorAtLevelAtEveryPrime M c t y U ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z) A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
  (∀ w ∈ WeightOneHoms₄AtEveryPrime A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
  (∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z y α H ∧ z.m (linAtEveryPrime z α) = 1) ∧
  ∀ x, z.Cl x → z.eta x = 0 → ∃ f ∈ U, ∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z (f * y * f⁻¹) α H ∧ z.m (linAtEveryPrime z α) = 1 ∧ Eqv z.β (linAtEveryPrime z α) x

end
variable (p)

def ClassesOverCappedCuspAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → ∃ (y : X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), BaseAtEveryPrime A c t y U M z

def VisibleClassFromTowerAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V ≤ N → M.IsFull → z.Level → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
      ∀ y, z.IsVisible₂ y → ∃ x, z.Cl x ∧ z.HasBlockPointAt x y ∧ ∃ T : PreAtEveryPrime A, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime M.V ∧
        ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
          z.eta x = - z.G.hy fun δ => M.ab (q δ)

structure InAtEveryPrime : Prop where
  h : TowerFormsPoints.InAtEveryPrime p
  emb : L0.EmbeddingStatement p
  eig : EigenvectorStatementAtEveryPrime p
  bc : BaseChangeStatement p
  dual : ClassDualityAtEveryPrime p
  pair : TransportsAndPairsExistAtEveryPrime p
  cof : CofinalityStatementAtEveryPrime p
  ce : ConstantClassPlane.ConstantClassDimensionBoundAtEveryPrime p
  vis : W80.EveryPointVisibleAtEveryPrime p
  r4 : W80.EigensectionValueClusterLimitAtEveryPrime p
  same : W80.CurveUniquenessAtEveryPrime p
  mult : W80.CoverMultiplicityFullLatticeAtEveryPrime p
  pointProperty : W80.EigensectionValuesAtZeroAtEveryPrime p
  step0 : W80.StepZeroStatementAtEveryPrime p
  dec : W77.WeightZeroOneDecompositionAtEveryPrime p
  cusp : W77.CuspConditionAtEveryPrime p
  pow : PadicPowersAtEveryPrime p
  cen : CentraliserPropertiesAtEveryPrime p
  span : TowerFormsPoints.AlgebraicFormsSpanAtEveryPrime p
  finL : TowerFormsPoints.FiniteSetInFiniteExtension p
  tw : TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p
  gens : GeneratorsOpenStabiliserAtEveryPrime p
  perf : PerfectnessStatementAtEveryPrime p
  lim : TowerFormsPoints.LimitProperties
  c3 : TowerFormsPoints.HyperplanePointGivesBlockAtEveryPrime p
  c3y : L1.HyperplaneClassEigensectionValuesAtEveryPrime p
  c7p : L1.CuspClassesMultiplicityOneAtEveryPrime p
  ff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M],
    TowerFormsPoints.HyperplanePointsTendToPlace (Qb p) M ∧ TowerFormsPoints.OrbitCountBound (Qb p) M ∧ TowerFormsPoints.ConstantClassDimensionBound (Qb p) M

end

end AbsoluteGrothendieck.CrossedProductExtension.W82

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PointClassEigensectionValuesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → g ≠ 0 → GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime z.G io →
    ∑ j, z.G.θ j * io (g j) = 0 → ∃ x q, IsZeroWithClass₃AtEveryPrime T.toPre0AtEveryPrime z g B U io x q

def PointFormValueAtZeroAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X),
    (∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q →
      ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK), (fun v => form c (M.ab v)) ∈ WeightOneHoms₄AtEveryPrime A M.V →
        T.IsDifferentialFormOf₂ M.V (fun v => form c (M.ab v)) g → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = io g * d k) ∧
    ∀ (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), (L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
      OmZAtEveryPrime T.toPre0AtEveryPrime z g → IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q →
      (∑ j, z.G.θ j * io (g j) = 0 ↔ ∀ k, ∑ j, z.G.θ j * EptAtEveryPrime z q j k = 0) ∧
      (∑ j, z.G.θ j * io (g j) = 0 → g ≠ 0 → TwoAtEveryPrime T.toPre0AtEveryPrime M.V ∧
        ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 → ∑ l, z.G.θ l * io (Dx (g l)) ≠ 0 ∧
          ∀ j k, EptAtEveryPrime z q j k = - (io (g j) * io (g k)) / ∑ l, z.G.θ l * io (Dx (g l)))

def ThirdPartStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M')
    (s : StepAtEveryPrime z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → (L0.PtAtEveryPrime.AlgAtEveryPrime z') A → OmZAtEveryPrime T.toPre0AtEveryPrime z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) j k = 0) →
    (∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 ∧ (∃ j k, EptAtEveryPrime z q0 j k ≠ 0) ∧
      ∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (s.φ (EptAtEveryPrime z q0 j k)))) ∨
    ((∀ j k, Tendsto (fun N => EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (0 : z'.G.CC))) ∧
      ∃ O : Place (Qb p) T.KK, TendsToPlace 𝒰 (fun N => io N) O ∧
        ∃ l, ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l))

def UltrafilterTowerDatumConstantAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (T : ℕ → PreAtEveryPrime A) (𝒰 : Ultrafilter ℕ)
    (Q : ℕ → Prop), M.IsFull → (∀ᶠ N in (𝒰 : Filter ℕ), Q N ∧ TwoAtEveryPrime (T N).toPre0AtEveryPrime M.V) →
    ∃ N0, Q N0 ∧ ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (n : ℕ) (G : GaussField₂ p n) (τ : (T N).KK →+* G.CC) (q' : G.De → X.F),
      IsPtAtEveryPrime (T N).toPre0AtEveryPrime M.V G τ q' → ∃ (io : (T N0).KK →+* G.CC) (q : G.De → X.F), IsPtAtEveryPrime (T N0).toPre0AtEveryPrime M.V G io q ∧
        ∀ c : Fin M.h → ℂ_[p], (fun v => form c (M.ab v)) ∈ WeightOneHoms₄AtEveryPrime A M.V → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = G.frm c (fun i => G.hy (fun δ => M.ab (q' δ)) i k)

def LimitClassHasPlaceCocycleAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (zn : ℕ → PtAtEveryPrime M)
    (e : ℕ → Fin (M.d + 1) → ℕ) (J : Finset (Fin (M.d + 1))) (𝒰 : Ultrafilter ℕ) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : ℕ → (T.KK →+* z.G.CC)) (x : ℕ → z.G.CC)
    (q : ℕ → z.G.De → X.F) (κ : z.G.CC) (O : Place (Qb p) T.KK) (a : Fin (M.d + 1) → ℂ_[p]),
    DatAtEveryPrime T.toPre0AtEveryPrime z g B U → SclAtEveryPrime z zn e → Shr 𝒰 (J : Set (Fin (M.d + 1))) e → TendsToPlace 𝒰 (fun N => io N) O →
    Tendsto x 𝒰 (𝓝 κ) →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClass₃AtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T.KK) ^ e N j * g j) B U (io N) (x N) (q N)) →
    (κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j) → ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ f : T.E,
      (f : GroupCrossedProductAtEveryPrime A).left ∈ M.V ∧ glAtEveryPrime (f : GroupCrossedProductAtEveryPrime A) = (u : padicAbsGaloisGroup p) ∧ FixAtEveryPrime T.toPre0AtEveryPrime O f ∧ ∀ j ∈ J,
        form (z.c j) (M.ab (f : GroupCrossedProductAtEveryPrime A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) ∧
    ∀ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex → (∀ u ∈ H, ∀ f : T.E, (f : GroupCrossedProductAtEveryPrime A).left ∈ M.V →
      glAtEveryPrime (f : GroupCrossedProductAtEveryPrime A) = (u : padicAbsGaloisGroup p) → FixAtEveryPrime T.toPre0AtEveryPrime O f → ∀ j ∈ J,
        form (z.c j) (M.ab (f : GroupCrossedProductAtEveryPrime A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) →
      κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j)

def WeightOneFormsAlgebraicAtCuspsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (V : Subgroup X.F), IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₄AtEveryPrime A V,
    ∀ y ∈ V, y ∈ Cusp X.x → ∃ a : Qb p, w y = algebraMap (Qb p) ℂ_[p] a

def ChainOpenNormalCofinalAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (V : Subgroup X.F),
    (∀ W, IsOpen (V : Set X.F) → IsKernelChainAtEveryPrime V W → IsOpen (W : Set X.F) ∧ W ≤ V ∧ ∀ v ∈ V, ∀ w ∈ W, v * w * v⁻¹ ∈ W) ∧
    ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V = V → M.IsFull → z.Level → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W, IsKernelChainAtEveryPrime V W ∧ W ≤ N

open Classical in
def TotalMultiplicityOverClassAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (W : Subgroup X.F), (L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
    IsKernelChainAtEveryPrime M.V W → ∃ (M1 : ModAtEveryPrime X) (z1 : PtAtEveryPrime M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
      (φ : z.G.CC ≃+* z1.G.CC), M1.V = W ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z1) A ∧ SubAtEveryPrime z z1 j ι φ ∧ ∀ κ XX, z1.Reps XX →
        ∑ x ∈ XX.filter (fun x => ∃ a, x = φ (κ + z.β a)), z1.m x = W.relIndex M.V * z.m κ

def VanishingCuspClassAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (c : Fin X.n) (t y : X.F)
    (U : Subgroup X.F), 2 ≤ X.n → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → IsCuspGeneratorAtLevelAtEveryPrime M c t y U → (∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z y α H) ∧ ∀ α H, CuspCocycleIsCoboundaryAtEveryPrime z y α H →
      (∀ α' H', CuspCocycleIsCoboundaryAtEveryPrime z y α' H' → α' = α) ∧ z.Cl (linAtEveryPrime z α) ∧ ∃ w ∈ z.K (linAtEveryPrime z α),
        ∀ l : X.F → ℤ_[p], IsHom p M.V l → ∑ r, W72.ev0 w r * z.G.zp (l (M.b r)) = z.G.zp (l y)

def CuspKillingLatticeExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V ≤ N → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → (∀ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ M.V, M.ab y = 0) →
      ∃ (y : X.F) (Mf : ModAtEveryPrime X) (zf : PtAtEveryPrime Mf) (s : StepAtEveryPrime z zf), s.k = 0 ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime zf) A ∧ IsCuspGeneratorAtLevelAtEveryPrime Mf c t y M.V ∧
        ∀ w ∈ WeightOneHoms₄AtEveryPrime A Mf.V, w y = 0 → ∀ v ∈ Mf.V, Mf.ab v = 0 → w v = 0

def DepthZeroStepCuspValuesAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), 2 ≤ X.n → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
    ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = 0 ∧ M'.IsFull ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z') A ∧
      ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) α H, IsCuspGeneratorAtLevelAtEveryPrime M c t y U → CuspCocycleIsCoboundaryAtEveryPrime z y α H → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N in atTop, ∃ v ∈ Submodule.span z'.G.CC
          {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' (linAtEveryPrime z α) ∧ ∃ w' ∈ (s.pt N).K x', v = W72.ev0 w'},
          ∀ i, ‖∑ r, v r * z'.G.zp (M'.ab (M'.b r) i) - z'.G.zp (M'.ab y i)‖ ≤ ε

def TowerEnlargementToStabilizerAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F), NoStableNoncuspidalClass p X.ρ X.x →
    IsOpen (V : Set X.F) → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime V → ∃ (T' : PreAtEveryPrime A) (φ : T'.KK ≃+* T.KK), T'.Tower ∧
      MxAtEveryPrime T'.toPre0AtEveryPrime ⊤ ∧ ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime V G io q →
        IsPtAtEveryPrime T'.toPre0AtEveryPrime V G (io.comp φ) q

def AuxiliaryStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK),
    IsOpen (V : Set X.F) → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime ⊤ → (∀ d, T.SendsPlaceTo d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (zn : ℕ → PtAtEveryPrime M)
      (e : ℕ → Fin (M.d + 1) → ℕ) (𝒰 : Ultrafilter ℕ), IsKernelChainAtEveryPrime V M.V → M.V ≤ N → M.IsFull → SclAtEveryPrime z zn e →
      ∀ (T1 T2 : PreAtEveryPrime A) (f1 f2 : X.F) (φ1 : T.KK ≃+* T1.KK) (φ2 : T.KK ≃+* T2.KK) g1 B1 U1 g2 B2 U2
        (io1 : ℕ → (T1.KK →+* z.G.CC)) (io2 : ℕ → (T2.KK →+* z.G.CC)) (x1 x2 : ℕ → z.G.CC)
        (q1 q2 : ℕ → z.G.De → X.F), f1 ∈ V → f2 ∈ V → IsConjugateTower₃AtEveryPrime T T1 f1 φ1 → IsConjugateTower₃AtEveryPrime T T2 f2 φ2 →
        DatAtEveryPrime T1.toPre0AtEveryPrime z g1 B1 U1 → DatAtEveryPrime T2.toPre0AtEveryPrime z g2 B2 U2 →
        TendsToPlace 𝒰 (fun N a => io1 N (φ1 a)) O → TendsToPlace 𝒰 (fun N a => io2 N (φ2 a)) O →
        (∀ᶠ N in (𝒰 : Filter ℕ),
          IsZeroWithClass₃AtEveryPrime T1.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T1.KK) ^ e N j * g1 j) B1 U1 (io1 N) (x1 N) (q1 N) ∧
          IsZeroWithClass₃AtEveryPrime T2.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T2.KK) ^ e N j * g2 j) B2 U2 (io2 N) (x2 N) (q2 N) ∧
          Eqv (onAtEveryPrime z (zn N)).β (x1 N) (x2 N)) → f2 * f1⁻¹ ∈ M.V

def CuspidalPlaceFixedByCuspGroupAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → c ≠ c0 → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime ⊤ →
    IsCuspidalPlace₂AtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹)) → ∀ i ∈ Cyc (t * X.x c * t⁻¹), T.SendsPlaceTo i O O

def ClassHasFormOfTowerZeroAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V ≤ N → M.IsFull → z.Level → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
      ∀ x, z.Cl x → ∃ T : PreAtEveryPrime A, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime ⊤ ∧ ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F),
        IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧ ∀ j k, EptAtEveryPrime z q j k = - z.E x j k

def LevelStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M M' : ModAtEveryPrime X)
    (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), 2 ≤ X.n → BaseAtEveryPrime A c t y U M z → s.k = 0 → M'.IsFull →
    ∀ᶠ N in atTop, (s.pt N).Level

def PlaceOverCuspClassAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
      U ≤ N → BaseAtEveryPrime A c t y U M z →
      (∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M'), M'.V = M.V ∧ M'.IsFull ∧ z'.Level ∧ (L0.PtAtEveryPrime.AlgAtEveryPrime z') A) ∧
      ∃ (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK), ∃ f ∈ U, ∃ α H, ∃ b : M.B, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime ⊤ ∧
        CuspCocycleIsCoboundaryAtEveryPrime z (f * y * f⁻¹) α H ∧ z.m (linAtEveryPrime z α) = 1 ∧ SectAtEveryPrime T.toPre0AtEveryPrime O z (fun j => α j + form (z.c j) b) ∧
        FormsHaveLargerOrderAtEveryPrime T.toPre0AtEveryPrime O z

def ExhaustionAtOneLevelAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : ModAtEveryPrime X)
    (z : PtAtEveryPrime M) α H (b : M.B) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK), 2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    c ≠ c0 → IsCuspGeneratorAtLevelAtEveryPrime M c t y U → (L0.PtAtEveryPrime.AlgAtEveryPrime z) A → CuspCocycleIsCoboundaryAtEveryPrime z y α H → z.m (linAtEveryPrime z α) = 1 → T.Tower → MxAtEveryPrime T.toPre0AtEveryPrime ⊤ →
    SectAtEveryPrime T.toPre0AtEveryPrime O z (fun j => α j + form (z.c j) b) → FormsHaveLargerOrderAtEveryPrime T.toPre0AtEveryPrime O z → (∀ d, T.SendsPlaceTo d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ W, IsKernelChainAtEveryPrime M.V W → W ≤ N →
      ∃ g ∈ M.V, ∀ y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ W, LeadAtEveryPrime T.toPre0AtEveryPrime O W (g⁻¹ * y1 * g)

def NonsplitBranchPointMainStatementAtEveryPrime : Prop := InAtEveryPrime p → VisibleClassFromTowerAtEveryPrime p → L1.TowerHasBranchPointAtEveryPrime p

end

end AbsoluteGrothendieck.CrossedProductExtension.W82

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NormStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c : Fin X.n) (t : X.F) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → IsCuspidalPlace₂AtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹)) → ∀ e : T.E, FixAtEveryPrime T.toPre0AtEveryPrime O e →
    ∀ a ∈ Cyc (t * X.x c * t⁻¹), W77.cjAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) a ∈ Cyc (t * X.x c * t⁻¹)

def CuspidalPlaceLimitOfZerosAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) →
    ∃ (M : ModAtEveryPrime X) (n : ℕ) (G : GaussField₂ p n) (E : ℕ → Fin M.h → Fin n → G.CC), M.IsFull ∧ M.V ≤ N ∧
      ∀ T : PreAtEveryPrime A, TwoAtEveryPrime T.toPre0AtEveryPrime N → ∀ O : Place (Qb p) T.KK, IsCuspidalPlace₂AtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹)) →
        ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
          (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G (io i) (q i) ∧
            G.hy (fun δ => M.ab (q i δ)) = E i) ∧ TendsToPlace (hyperfilter ℕ) (fun i => io i) O

end

end AbsoluteGrothendieck.CrossedProductExtension.W82

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ZerosTendToPlaceForExponentsAtEveryPrime {n : ℕ} (J : Set (Fin n)) (e : ℕ → Fin n → ℕ) (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F) (G : GaussField₂ p n) (g : Fin n → T.KK)
    (O : Place (Qb p) T.KK), IsOpen (V : Set X.F) → (∀ j, g j ∈ T.M V) → (∃ j ∈ J, g j ≠ 0) →
    (∃ l, ∀ j ∈ J, O.1.valuation (g j) < O.1.valuation (g l)) →
    ∃ io : ℕ → (T.KK →+* G.CC), (∀ N, IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime G (io N)) ∧ TendsToPlace 𝒰 (fun N => io N) O ∧
      ∀ᶠ N in (𝒰 : Filter ℕ), ∑ j, G.θ j * io N ((p : T.KK) ^ e N j * g j) = 0

end

end AbsoluteGrothendieck.CrossedProductExtension.W82

end
