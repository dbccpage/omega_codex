import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation

section

namespace AbsoluteGrothendieck.CrossedProductExtension.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section

section Series
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

variable {p : ℕ} [Fact p.Prime]
end Series

variable (p : ℕ) [Fact p.Prime]

variable {p}
namespace GF
variable {g : ℕ} (G : GaussField₂ p g)
end GF
variable (p)

variable {p}

namespace Mod
variable {X : Ctx p} (M : Mod X)
end Mod

namespace Pt
variable {X : Ctx p} {M : Mod X} (z : Pt M)
def Alg (A : Arith X) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
    A.ρ1 u v ∈ M.V ∧ ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

end Pt

namespace Step
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')
end Step

namespace Sym
variable {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1)
end Sym

namespace Step
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')
end Step

end
end AbsoluteGrothendieck.CrossedProductExtension.L0
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GaussPointExistence₃ : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  (∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c0 : Fin n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → Good p ρ) ∧
  ∀ X : Ctx p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : Mod X, M.V = V ∧ M.IsFull) ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsMod X V d e R b ab D T) ∧
    ∀ M : Mod X, 2 ≤ M.R ∧ Nonempty (Pt M) ∧ (∀ A : Arith X, M.IsFull → ∃ z : Pt M, (L0.Pt.Alg z) A) ∧
      (∀ (M' : Mod X), M'.V ≤ M.V → M'.IsFull →
        ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) ∧
      ∀ z : Pt M, (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

def StepsExist : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), (L0.Pt.Alg z) A → ∀ k : ℕ,
    ∃ (M' : Mod X) (z' : Pt M') (s : Step z z'), s.k = k ∧ M'.IsFull ∧ (L0.Pt.Alg z') A ∧ (M.IsFull → s.Stab M.V)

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

end
end AbsoluteGrothendieck.CrossedProductExtension.L0
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Alg_Cut : Prop := Dim_Cut p → (∀ g : ℕ, Nonempty (GaussField₂ p g)) → ∀ (X : Ctx p) (M : Mod X) (A : Arith X),
    M.IsFull → ∃ z : Pt M, (L0.Pt.Alg z) A

theorem ex_of (hL : LinkStatement p) (h1 : CleanPairModule₂ p) (h2 : Full_Cut p) (h3 : Rk_Cut p) (h4 : Dim_Cut p)
    (h5 : Ad_Cut p) (h6 : Pi_Cut p) (h7 : Alg_Cut p) (he : isCompatibleRootsOfUnity p (eps p))
    (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : GaussPointExistence₃ p := by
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

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
variable {p : ℕ} [Fact p.Prime]
end

variable (p : ℕ) [Fact p.Prime]

def StepEx_Top : Prop := GaussPointExistence₃ p → EmbeddingStatement p → TransportsAndPairsExist p → StepsExist p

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
def Cap {X Y : Ctx p} (A : Arith X) (A' : Arith Y) (U : Subgroup X.F) (y0 : X.F) (π : X.F → Y.F) : Prop :=
  IsOpen (U : Set X.F) ∧ y0 ∈ U ∧ ContinuousOn π U ∧ (∀ u ∈ U, ∀ u' ∈ U, π (u * u') = π u * π u') ∧
  (∀ γ : Y.F, ∃ u ∈ U, π u = γ) ∧
  (∀ u ∈ U, π u = 1 ↔ u ∈ (Subgroup.closure {z | ∃ f ∈ U, z = f * y0 * f⁻¹}).topologicalClosure) ∧
  (∀ γ : Y.F, γ ∈ Cusp Y.x ↔ ∃ u ∈ U, u ∈ Cusp X.x ∧ π u = γ) ∧ Y.H0 ≤ X.H0 ∧ A'.G1 ≤ A.G1 ∧
  ∀ (σ : A.G1) (σ' : A'.G1), (σ : padicAbsGaloisGroup p) = σ' → ∀ u ∈ U, A.ρ1 σ u ∈ U ∧ π (A.ρ1 σ u) = A'.ρ1 σ' (π u)
variable (p)

def QuotientByCuspInertia : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → (∃ y0, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) ∧
      ∀ y0 : X.F, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U →
      ∃ (Y : Ctx p) (A' : Arith Y) (π : X.F → Y.F), Cap A A' U y0 π ∧ 3 ≤ Y.n ∧
        ∃ c1 : Fin Y.n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c1)

def BasicStatement : Prop := ∀ (X Y : Ctx p) (A : Arith X) (A' : Arith Y) (U : Subgroup X.F) (c : Fin X.n)
    (t y0 : X.F) (π : X.F → Y.F), Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U → Cap A A' U y0 π →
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

structure Pre0 {X : Ctx p} (A : Arith X) where
  KK : Type
  [iF : Field KK]
  [iR : Algebra (RatFunc (Qb p)) KK]
  [iK : Algebra (Qb p) KK]
  [iT : IsScalarTower (Qb p) (RatFunc (Qb p)) KK]
  E : Subgroup (GroupCrossedProduct A)
  act : E →* RingAut KK
  faith : Function.Injective act
  semi : ∀ (e : E) (s : Qb p),
    act e (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK ((((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) s)
  cont : ∀ z : KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : E, (e : GroupCrossedProduct A).left ∈ N → (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → act e z = z
  img : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ ∈ U, ∃ e : E, (e : GroupCrossedProduct A).left ∈ N ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = σ
  D_closed : IsClosed {d : X.F | CrossedProductTowers.GroupCrossedProduct.inl d ∈ E}
  fixX : ∀ e : E, (e : GroupCrossedProduct A).right = 1 → ∀ r : RatFunc (Qb p),
    act e (algebraMap (RatFunc (Qb p)) KK r) = algebraMap (RatFunc (Qb p)) KK r
  fin : ∃ B : Finset KK, ∀ z : KK, (∀ e : E, (e : GroupCrossedProduct A).right = 1 → act e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set KK)

attribute [instance] Pre0.iF Pre0.iR Pre0.iK Pre0.iT

structure Pre {X : Ctx p} (A : Arith X) extends Pre0 A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : GroupCrossedProduct A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : GroupCrossedProduct A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1
  cusp : ∀ O : Place (Qb p) KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : E, (e : GroupCrossedProduct A).right = 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → (e : GroupCrossedProduct A).left ∈ Cyc (t * X.x c * t⁻¹)

def WeightOneHoms₄ {X : Ctx p} (A : Arith X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}

namespace Pre0
variable {X : Ctx p} {A : Arith X} (T : Pre0 A)
def D : Subgroup X.F := T.E.comap CrossedProductTowers.GroupCrossedProduct.inl
open Classical in
def a (d : X.F) (z : T.KK) : T.KK := if h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E then T.act ⟨_, h⟩ z else z
def x : T.KK := algebraMap (RatFunc (Qb p)) T.KK RatFunc.X
def M (V : Subgroup X.F) : IntermediateField (RatFunc (Qb p)) T.KK where
  carrier := {z | ∀ d ∈ T.D ⊓ V, T.a d z = z}
  mul_mem' := fun ha hb d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  add_mem' := fun ha hb d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_add, h1, h2]
  algebraMap_mem' := fun r d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    simp only [a, dif_pos h]
    exact T.fixX ⟨_, h⟩ rfl r
  inv_mem' := fun z ha d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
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
def Frm (V : Subgroup X.F) : Set T.KK := {g | ∃ w ∈ WeightOneHoms₄ A V, T.IsDifferentialFormOf₂ V w g}
def KY (V : Subgroup X.F) : IntermediateField (Qb p) T.KK :=
  IntermediateField.adjoin (Qb p) {z | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, z = g / g'}
def Tower : Prop := ∀ z : T.KK, ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ T.KY V
def Br : Prop := ∃ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 ∧ T.SendsPlaceTo d O O
def SameImageCurve (T' : Pre0 A) (V : Subgroup X.F) : Prop :=
  ∀ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (g : Fin m → T.KK) (g' : Fin m → T'.KK),
    (∀ j, w j ∈ WeightOneHoms₄ A V ∧ T.IsDifferentialFormOf₂ V (w j) (g j) ∧ T'.IsDifferentialFormOf₂ V (w j) (g' j)) →
    ∀ (k : ℕ) (f : MvPolynomial (Fin m) (Qb p)), f.IsHomogeneous k →
      (MvPolynomial.aeval g f = 0 ↔ MvPolynomial.aeval g' f = 0)
def RepresentsBranchPointsOverCusp₂ (V : Subgroup X.F) (y : X.F) (B : Finset (Place (Qb p) T.KK)) (h : Place (Qb p) T.KK → ℤ_[p]) : Prop :=
  (∀ O ∈ B, ∃ ν, ∃ v ∈ V, T.Gen V O ν ∧ ν ≠ 1 ∧ IsPadicPower₃ p (v * y * v⁻¹) (h O) ν) ∧
  (∀ O ∈ B, ∀ O' ∈ B, ∀ d ∈ V, T.SendsPlaceTo d O O' → O = O') ∧
  ∀ O ν, ∀ v ∈ V, T.Gen V O ν → ν ≠ 1 → ν ∈ Cyc (v * y * v⁻¹) → ∃ O0 ∈ B, ∃ d ∈ V, T.SendsPlaceTo d O0 O
def Lam (V : Subgroup X.F) (la : ℤ_[p]) : Prop :=
  ∀ (c : Fin X.n) (t : X.F) B h, T.RepresentsBranchPointsOverCusp₂ V (t * X.x c * t⁻¹) B h →
    ∑ O ∈ B, h O = (V.relIndex (Cyc (t * X.x c * t⁻¹)) : ℤ_[p]) * la
end Pre0

variable (p)
def GaloisTheoryStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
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

def DifferentialOfCharacter : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ WeightOneHoms₄ A V, (∃! g, T.IsDifferentialFormOf₂ V w g) ∧ ∀ g, T.IsDifferentialFormOf₂ V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ WeightOneHoms₄ A V' ∧ T.IsDifferentialFormOf₂ V' w g) ∧
      (∀ w' ∈ WeightOneHoms₄ A V, ∀ g', T.IsDifferentialFormOf₂ V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHoms₄ A V ∧
        T.IsDifferentialFormOf₂ V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', CrossedProductTowers.GroupCrossedProduct.inl v' = (e : GroupCrossedProduct A) * CrossedProductTowers.GroupCrossedProduct.inl v * (e : GroupCrossedProduct A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : GroupCrossedProduct A).right * (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ WeightOneHoms₄ A V' ∧ T.IsDifferentialFormOf₂ V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)

def GaussPointLambdaExists : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∀ (c : Fin X.n) (t : X.F), ∃ B h, T.RepresentsBranchPointsOverCusp₂ V (t * X.x c * t⁻¹) B h) ∧ (∃! la, T.Lam V la) ∧
    ∀ la, T.Lam V la →
      (∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → V' ≤ V → T.Lam V' la' →
        (V'.relIndex V : ℤ_[p]) * la' = ((T.D ⊓ V').relIndex (T.D ⊓ V) : ℤ_[p]) * la) ∧
      (la ≠ 0 → IsOpen (T.D : Set X.F) ∧
        ∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → T.Lam V' la' → la' ≠ 0)

variable {p}
variable (p)

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Pnt_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre0 A),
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

def HomomorphismFormsExist₂ : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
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

def Cus_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∀ (c c' : Fin X.n) (t t' d : X.F), d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) → d ∈ Cyc (t' * X.x c' * t'⁻¹) →
      c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c)) ∧
    ∃ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F),
      (∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s) ∧
      ∀ y : Fin N → X.F, (∀ i, y i = (t i * X.x (c i) * (t i)⁻¹) ^ V.relIndex (Cyc (t i * X.x (c i) * (t i)⁻¹))) →
        (∀ i, Cyc (y i) = Cyc (t i * X.x (c i) * (t i)⁻¹) ⊓ V) ∧
        (∀ l, IsHom p V l → ∑ i, l (y i) = 0) ∧
        ∀ r : Fin N → ℤ_[p], ∑ i, r i = 0 → (∃ l, IsHom p V l ∧ ∀ i, l (y i) = r i) ∧
          ∃ w ∈ WeightOneHoms₄ A V, ∀ i, w (y i) = GaussFieldAbelConverse.zc p (r i)

def ConjugationStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (f : GroupCrossedProduct A), ∃ (T' : Pre A) (φ : T.KK ≃+* T'.KK),
    (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s)) ∧
    φ T.x = T'.x ∧ (∀ e : GroupCrossedProduct A, f * e * f⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
    (∀ (e : T.E) (e' : T'.E), (e' : GroupCrossedProduct A) = f * e * f⁻¹ → ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
    (∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', CrossedProductTowers.GroupCrossedProduct.inl v' = f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p f.right * ((f.right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHoms₄ A V' ↔ w ∈ WeightOneHoms₄ A V) ∧ ∀ g, T'.IsDifferentialFormOf₂ V' w' (φ g) ↔ T.IsDifferentialFormOf₂ V w g) ∧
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

def cj {X : Ctx p} {A : Arith X} (e : GroupCrossedProduct A) (v : X.F) : X.F := e.left * A.ρ1 e.right v * e.left⁻¹
abbrev gl {X : Ctx p} {A : Arith X} (e : GroupCrossedProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

namespace Sc
end Sc

namespace Ap
end Ap

namespace Fam

end Fam

end
end AbsoluteGrothendieck.CrossedProductExtension.W77
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Ctx p} {A : Arith X}
def IsEmbeddingOverAlgClosure₄ (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)
def IsPt (T : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverAlgClosure₄ T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)
end
variable (p)

def PerfectnessStatement : Prop := ∀ (X : Ctx p) (_ : Arith X) (M : Mod X), 2 ≤ X.n → M.IsFull → M.Perfect

end
end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W80
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology AbsoluteGrothendieck.CrossedProductExtension.W72
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def StepZeroStatement : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B), M'.V = M.V →
    (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    (∃ (z' : Pt M') (s : Step z z'), s.k = 0 ∧ s.π = π) ∧
    ∀ A : Arith X, (L0.Pt.Alg z) A → (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M'.V, M'.ab v = 0 → M'.ab (A.ρ1 u v) = 0) →
      ∃ (z' : Pt M') (s : Step z z'), s.k = 0 ∧ s.π = π ∧ (L0.Pt.Alg z') A

def BStep0 : Prop := GaussPointExistence₃ p → EmbeddingStatement p → StepZeroStatement p

end
end AbsoluteGrothendieck.CrossedProductExtension.W80
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : GaussPointExistence₃ p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPoint p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  tr : TransportPreservesMultiplicity p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  r1 : LevelEtaRankOne p
  ab : AbelRelationGenusZero p
  chow : ChowFormGenusZero p
  hi : OldEtaComponentsGrowthBound p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCusps p
  hii : DeterminantFactorization.WeightOneFixedVector p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  perf : TowerFormsPoints.PerfectnessStatement p
  rank : TowerFormsPoints.RankFormula p
  tw : TwistedConjugationAction p
  finL : FiniteSetInFiniteExtension p

variable {p}
def StabilisersInCuspGroups₄ {X : Ctx p} {A : Arith X} (T : Pre0 A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : GroupCrossedProduct A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : GroupCrossedProduct A).left ∈ Cyc (t * X.x c * t⁻¹)
variable (p)

def CuspCondition : Prop := ∀ (X : Ctx p) (A : Arith X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0 A, StabilisersInCuspGroups₄ T

end
end AbsoluteGrothendieck.CrossedProductExtension.W77
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : GaussPointExistence₃ p
  hy : EtaExistsUnique p
  fn : FunAuxiliaryStatement p
  cl : ClassesOfPoint p
  pt : GenusZeroSectionGivesBlock p
  add : RankAdditivity p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  r1 : LevelEtaRankOne p
  ab : AbelRelationGenusZero p
  ax : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants
  res : GaussFieldAbelConverse.RestrictionStatement
  ker : GaussFieldAbelConverse.DerivationKernelConstants
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  lam : GaussPointLambdaExists p
  cap : QuotientByCuspInertia p
  bas : BasicStatement p
  h1 : GaussFieldAbelConverse.TateTwistH1VanishingCp
  o1 : SenSplittingMarkedGroup.galoisDataGivesSenOperator
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  conj : ConjugationStatement p

variable {p}
section
variable {X : Ctx p} {A : Arith X}
def OmZ (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) : Prop :=
  ∀ j, T.IsDifferentialFormOf₂ M.V (fun v => form (z.c j) (M.ab v)) (g j)
def Gens (T : Pre0 A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ V ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b
def Two (T : Pre0 A) (N : Subgroup X.F) : Prop :=
  ∃ g ∈ T.Frm N, ∃ g' ∈ T.Frm N, LinearIndependent (Qb p) ![g, g']
end
variable (p)

def AlgebraicFormsSpan : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), (L0.Pt.Alg z) A →
    (∀ j, (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHoms₄ A M.V) ∧ ∀ w ∈ WeightOneHoms₄ A M.V,
      (M.IsFull ∨ ∀ v ∈ M.V, M.ab v = 0 → w v = 0) → ∃ a : Fin (M.d + 1) → Qb p,
        ∀ v ∈ M.V, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v)

def GeneratorsOpenStabiliser : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F) (B0 : Finset T.KK),
    IsOpen (V : Set X.F) → (∀ b ∈ B0, b ∈ T.M V) → ∃ B U, B0 ⊆ B ∧ Gens T V B U
def HyperplanePointGivesBlock : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    (L0.Pt.Alg z) A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₄ T.toPre0 z.G io → ∑ j, z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPt T.toPre0 M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
      ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
        ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ M.V ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
          (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProduct A).left)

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
def IsClassOfPoint₃ {X : Ctx p} {A : Arith X} (T : Pre0 A) {M : Mod X} (z : Pt M) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  z.Cl x ∧ IsPt T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
    ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
      ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ M.V ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
        (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProduct A).left)
variable (p)

def TowerHasBranchPoint : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → ∃ T : Pre A, T.Tower ∧ T.Br

end
end AbsoluteGrothendieck.CrossedProductExtension.L1
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspClassesMultiplicityOne : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) →
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧ ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N0 →
    ∃ (y : X.F) (M : Mod X) (z : Pt M) (q : ℕ) (f : Fin (q + 1) → X.F)
      (α : Fin (q + 1) → Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), M.V ≤ U ∧ y ∈ M.V ∧
      Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ (L0.Pt.Alg z) A ∧
      (∀ u ∈ U, u * y * u⁻¹ ∈ M.V ∧ M.ab (u * y * u⁻¹) = 0) ∧
      (∀ w ∈ WeightOneHoms₄ A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
      f 0 = 1 ∧ (∀ i, f i ∈ U) ∧ (∀ u ∈ U, ∃! i, u * (f i)⁻¹ ∈ M.V) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ i, z.m (∑ j, z.G.θ j * z.G.io (α i j)) = 1 ∧
        ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V,
          v * X.ρ σ (f i * y * (f i)⁻¹) * v⁻¹ ∈ Cyc (f i * y * (f i)⁻¹) → ∀ j, form (z.c j) (M.ab v) =
            α i j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α i j) ∧
      (∀ i i', Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) (∑ j, z.G.θ j * z.G.io (α i' j)) → i = i') ∧
      ∀ x, z.Cl x → z.eta x = 0 → ∃ i, Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) x

def HyperplaneClassEigensectionValues : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC) (x : z.G.CC)
    (q : z.G.De → X.F), (L0.Pt.Alg z) A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U →
    ∑ j, z.G.θ j * io (g j) = 0 → IsClassOfPoint₃ T.toPre0 z B U io x q → ∀ k, ∃ w ∈ z.K x, ∀ i, yB z w i = - z.eta x i k

end
end AbsoluteGrothendieck.CrossedProductExtension.L1
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

export AbsoluteGrothendieck.CrossedProductExtension.W77 (NonprincipalUltrafilter form_smul sc scS cH cj gl)

structure Sc {X : Ctx p} (A : Arith X) where
  M : ℕ → Mod X
  z : ∀ l, Pt (M l)
  s : ∀ l, Step (z l) (z (l + 1))
  full : ∀ l, (M l).IsFull
  kpos : ∀ l, 1 ≤ (s l).k
  alg : ∀ l, (L0.Pt.Alg (z l)) A
  lev0 : (z 0).Level
  E0 : Subgroup (GroupCrossedProduct A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  mem0 : ∀ e : GroupCrossedProduct A, e ∈ E0 ↔ e.left ∈ (M 0).V ∧ gl e ∈ U0
  N : ∀ l, GroupCrossedProduct A → Matrix (Fin ((M l).d + 1)) (Fin ((M l).d + 1)) ℂ_[p]
  N_int : ∀ l, ∀ e ∈ E0, ∀ i j, ‖N l e i j‖ ≤ 1
  N_eq : ∀ l, ∀ e ∈ E0, ∀ v ∈ (M l).V, cj e v ∈ (M l).V ∧ ∀ i, form ((z l).c i) ((M l).ab (cj e v)) =
    chi p (gl e) * ∑ j, N l e i j * gl e • form ((z l).c j) ((M l).ab v)
  N_zero : ∀ e ∈ E0, N 0 e = 1
  N_blk : ∀ l, ∀ e ∈ E0, (s l).Blk (s l) (N (l + 1) e)
  n3 : ∀ l, L1.N3 X (M l).V

namespace Sc
variable {X : Ctx p} {A : Arith X} (S : Sc A)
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
def nv (l : ℕ) (e : GroupCrossedProduct A) (y : S.J l → S.C 0) : S.J l → S.C 0 := ((S.N l e).map (S.z 0).G.io) *ᵥ y
abbrev nF (l : ℕ) (v : X.F) (y : S.J l → S.C 0) : S.J l → S.C 0 := S.nv l (CrossedProductTowers.GroupCrossedProduct.inl v) y
def Big (κ : (M0 : Mod X) → Pt M0 → Mod X → ℕ) : Prop := ∀ l, κ (S.M 0) (S.z 0) (S.M l) ≤ S.k l
end Sc

structure Ap {X : Ctx p} (A : Arith X) extends Sc A where
  e : ℕ → ∀ l, Fin ((M l).d + 1) → ℕ
  e0 : ∀ t j, e t 0 j = 0
  eι : ∀ t l j, e t (l + 1) ((s l).ι j) = e t l j
  big : ∀ t l j, j ∉ Set.range (s l).ι → t ≤ e t (l + 1) j
  same : ∀ t l j j', j ∉ Set.range (s l).ι → j' ∉ Set.range (s l).ι → e t (l + 1) j = e t (l + 1) j'

namespace Ap
variable {X : Ctx p} {A : Arith X} (Φ : Ap A)
abbrev zt (t l : ℕ) : Pt (Φ.M l) := sc (Φ.z l) (Φ.e t l)
abbrev st (t l : ℕ) : Step (Φ.zt t l) (Φ.zt t (l + 1)) := scS (Φ.s l) (Φ.e t l) (Φ.e t (l + 1)) (Φ.eι t l)
end Ap

open Classical in
structure Fam {X : Ctx p} (A : Arith X) extends Ap A where
  lev : ∀ t l, (toAp.zt t l).Level
  fine : ∀ t l : ℕ, ∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ (toAp.st t l).Fine μ C
  hi : ∀ t l x', (toAp.zt t (l + 1)).Cl x' → ∀ i j,
    ‖(toAp.zt t (l + 1)).eta x' i ((s l).ι j)‖ ≤ (p : ℝ) ^ (((s l).k : ℝ) + cH (M l))
  pair : ∀ t l (T : Tr (toAp.zt t l) (toAp.zt t l)) (T' : Tr (toAp.zt t (l + 1)) (toAp.zt t (l + 1))) (v : X.F),
    T'.y.Conj v → (toAp.st t l).Compat (toAp.st t l) T T' → ∀ x' κ, (toAp.zt t (l + 1)).Cl x' →
      (toAp.st t l).Clu x' κ → (toAp.st t l).Clu (T'.map x') (T.map κ)
  n : ℕ → ℕ
  rep : ∀ l, Fin (n l) → ℕ → (z l).G.CC
  reps : ∀ l, ∀ᶠ t in NonprincipalUltrafilter, Function.Injective (fun x => rep l x t) ∧
    (toAp.zt t l).Reps (Finset.univ.image fun x => rep l x t)
  rep0 : ∀ x t, rep 0 x t = rep 0 x 0
  m : ∀ l, Fin (n l) → ℕ
  hm : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, (toAp.zt t l).m (rep l x t) = m l x
  par : ∀ l, Fin (n (l + 1)) → Fin (n l)
  clu : ∀ l, Fin (n (l + 1)) → (M l).B
  limitVector_eventually : ∀ l x', ∀ᶠ t in NonprincipalUltrafilter,
    (toAp.st t l).Clu (rep (l + 1) x' t) (rep l (par l x') t + show (z l).G.CC from (toAp.zt t l).β (clu l x'))

namespace Fam
variable {X : Ctx p} {A : Arith X} (Φ : Fam A)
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
def GeneratedByMatrixFamily (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) : Prop :=
  IntermediateField.adjoin (Qb p) {u : T.KK | ∃ l j, u = f l j} = ⊤ ∧ T.E ≤ Φ.E0 ∧
  (∀ l j, f (l + 1) ((Φ.s l).ι j) = f l j) ∧ (∃ j, T.x = f 0 j) ∧
  (∀ τ : T.KK →+* Φ.C 0, Φ.IsEmbeddingOverPadicAlgClosure₄ τ → ∀ (e : T.E) (l : ℕ),
    Φ.nv l e (fun j => τ (T.act e (f l j))) = fun j => τ (f l j)) ∧
  ∀ v ∈ Φ.V 0, ∀ τ τ' : T.KK →+* Φ.C 0, Φ.IsEmbeddingOverPadicAlgClosure₄ τ → Φ.IsEmbeddingOverPadicAlgClosure₄ τ' →
    (∀ l, Φ.nF l v (fun j => τ' (f l j)) = fun j => τ (f l j)) → v ∈ T.D ∧ ∀ u, τ' u = τ (T.a v u)
def MapsGeneratorsToChain₇ (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) : Prop :=
  Φ.IsEmbeddingOverPadicAlgClosure₄ τ ∧ τ T.x ∉ (Φ.z 0).G.C' ∧ Φ.Chain a fun l j => τ (f l j)
def Cov (T : Pre0 A) (τ : T.KK →+* Φ.C 0) (σ : (Φ.z 0).G.De) (d : X.F) : Prop :=
  d ∈ T.D ∧ ∀ u, σ.1 (τ u) = τ (T.a d u)
def IsDecompositionLift₃ (T : Pre0 A) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  ∀ σ, (∃ d, Φ.Cov T τ σ d) → Φ.Cov T τ σ (q σ)
end Fam

end
end AbsoluteGrothendieck.CrossedProductExtension.LevelTower
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : GaussPointExistence₃ p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPoint p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  tr : TransportPreservesMultiplicity p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  r1 : LevelEtaRankOne p
  ab : L1.AbelRelationAnyGenus p
  chow : L1.ChowFormAnyGenus p
  n3 : SmallSubgroupCleanQuotientRankGeThree p
  hi : OldEtaComponentsGrowthBound p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCusps p
  hii : DeterminantFactorization.WeightOneFixedVector p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  perf : TowerFormsPoints.PerfectnessStatement p
  rank : TowerFormsPoints.RankFormula p
  tw : TwistedConjugationAction p
  finL : FiniteSetInFiniteExtension p

variable {p}
def PlaceStabilisersInCuspGroups {X : Ctx p} {A : Arith X} (T : Pre0 A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : GroupCrossedProduct A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : GroupCrossedProduct A).left ∈ Cyc (t * X.x c * t⁻¹)
def FinitelyManyRamifiedPlaces₃ {X : Ctx p} {A : Arith X} (T : Pre0 A) : Prop :=
  ∃ S : Finset (Place (Qb p) T.KK), ∀ (O : Place (Qb p) T.KK) (e : T.E), (e : GroupCrossedProduct A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) →
    ∃ O0 ∈ S, ∃ d : T.E, (d : GroupCrossedProduct A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ T.act d z ∈ O.1
def Free {X : Ctx p} {A : Arith X} (Φ : Fam A) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ v ∈ Φ.V 0, (∀ l, Φ.nF l v (y l) = y l) → v = 1
def PP {X : Ctx p} {A : Arith X} (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK)
    (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  (∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₇ m x (fun j => τ (f m j)) →
    (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) = - (Φ.z 0).G.hy fun δ => (Φ.M 0).ab (q δ)) ∧
  ∃ x : Φ.I 0, Φ.LevelZeroCoordinates x a a ≠ 0 ∧ ∀ i,
    (∀ j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
      - Φ.LevelZeroCoordinates x a b * τ (f i j)) ∧
    ∀ 𝒴 : ContinuousPadicComplexHoms p (Φ.V i) →ₗ[ℂ_[p]] Φ.C 0, IsEv (Φ.z i) (fun j => τ (f i j)) 𝒴 →
      ∀ (l : X.F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p (Φ.V i)), IsHom p (Φ.V i) l →
        (∀ v : Φ.V i, (φ : Φ.V i → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
        ∀ b, (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = - Φ.LevelZeroCoordinates x a b * 𝒴 φ
variable (p)

def LevelMatricesCocycle : Prop := ∀ (X : Ctx p) (A : Arith X) (S : Sc A) (l : ℕ),
    (∀ e ∈ S.E0, ∀ e' ∈ S.E0, S.N l (e * e') = S.N l e * (S.N l e').map fun c => gl e • c) ∧
    (∀ v ∈ S.V l, S.N l (CrossedProductTowers.GroupCrossedProduct.inl v) = 1) ∧
    (∀ e ∈ S.E0, (∀ i j, S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j) = S.N l e i j) ∧
      (∀ i j, ∃ a : Qb p, S.N l e i j = algebraMap (Qb p) ℂ_[p] a) ∧
      (∀ y b, S.nv l e y (S.ι0 l b) = y (S.ι0 l b)) ∧
      ∀ y j, S.nv (l + 1) e y ((S.s l).ι j) = S.nv l e (fun j' => y ((S.s l).ι j')) j) ∧
    (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ S.U0 ∧
      ∀ e : GroupCrossedProduct A, e.left ∈ S.V l → gl e ∈ U → e ∈ S.E0 ∧ S.N l e = 1) ∧
    (∀ v, CrossedProductTowers.GroupCrossedProduct.inl v ∈ S.E0 ↔ v ∈ S.V 0) ∧ S.V (l + 1) ≤ S.V l ∧ S.V l ≤ S.V 0 ∧
    IsOpen (S.V l : Set X.F) ∧ (∀ v ∈ S.V 0, ∀ w ∈ S.V l, v * w * v⁻¹ ∈ S.V l) ∧
    (∀ v ∈ S.V 0, ∀ v' ∈ S.V 0, ∀ y, S.nF l (v * v') y = S.nF l v (S.nF l v' y)) ∧ (∀ y, S.nF l 1 y = y) ∧
    (S.V (l + 1)).relIndex (S.V l) = p ^ (S.k l * (S.M l).h) ∧
    (S.M l).R - 1 = (S.V l).relIndex (S.V 0) * ((S.M 0).R - 1) ∧ l ≤ (S.V l).relIndex (S.V 0) ∧
    p ^ (∑ i ∈ Finset.range l, S.k i) ≤ (S.V l).relIndex (S.V 0) ∧
    Function.Injective (S.ι0 l) ∧ (∀ c, ‖S.φ0 l c‖ = ‖c‖) ∧ (∀ c, S.φ0 l ((S.z 0).G.io c) = (S.z l).G.io c) ∧
    ∀ j, S.φ0 l ((S.z 0).G.θ j) = (S.z l).G.θ (S.ι0 l j)

def StableStepChainsExist : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), M.IsFull → z.Level → (L0.Pt.Alg z) A →
    (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3 X V) → ∀ κ : Kap X, ∃ S : Sc A, S.Big κ ∧
      (⟨S.M 0, S.z 0⟩ : Σ M : Mod X, Pt M) = ⟨M, z⟩
def ApproximantFamilyExists : Prop := ∀ (X : Ctx p) (A : Arith X), (∀ S : Sc A, ∃ Φ : Fam A, Φ.toAp.toSc = S) ∧
    ∀ (Φ : Fam A) (W : Subgroup X.F), IsOpen (W : Set X.F) → ∃ l, Φ.V l ≤ W

def PairsPermuteClasses : Prop := ∀ (X : Ctx p) (A : Arith X) (Φ : Fam A) (i : ℕ), ∀ v ∈ Φ.V i,
    ∀ δ : ℕ → (Φ.z i).G.De, ∃ T, Φ.IsPair i v δ T

open Classical in
def AncestorLimitsBaseLevel : Prop := ∀ (X : Ctx p) (A : Arith X) (Φ : Fam A),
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
        IsEv (Φ.z (l + 1)) y 𝒴 → ∀ (i : Fin (Φ.M (l + 1)).h) (φ : ContinuousPadicComplexHoms p (Φ.V (l + 1))),
        (∀ v : Φ.V (l + 1), (φ : Φ.V (l + 1) → ℂ_[p]) v = GaussFieldAbelConverse.zc p ((Φ.M (l + 1)).ab v i)) → ∀ b,
          ‖Φ.LevelZeroCoordinates (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cH (Φ.M l))) ∧
    Function.Injective Φ.x0 ∧ (Φ.z 0).Reps (Finset.univ.image Φ.x0) ∧
    (∀ t, Φ.zt t 0 = Φ.z 0) ∧
    ∀ x : Φ.I 0, Φ.m 0 x = (Φ.z 0).m (Φ.x0 x) ∧ (∀ t j b, Φ.Y 0 x t j b = Φ.LevelZeroCoordinates x j b) ∧
      (∀ y, y ≠ 0 → (Φ.PointTendsTo₇ 0 x y ↔ (Φ.z 0).HasBlockPointAt (Φ.x0 x) y)) ∧
      ∀ a, Φ.IsVisiblePoint₄ 0 x a ↔ (Φ.z 0).IsVisible₂ fun j => Φ.LevelZeroCoordinates x j a

def LimitPointProperties : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (l : ℕ),
    (∀ x : Φ.I l, Φ.IsVisiblePoint₄ l x a → Φ.LevelZeroCoordinates (Φ.ancestorZero l x) a a ≠ 0 → ∃ y ∈ Φ.VisiblePointLimits₃ a l, Φ.PointTendsTo₇ l x y) ∧
    ∀ y ∈ Φ.VisiblePointLimits₃ a l,
      (∀ e ∈ Φ.E0, ∀ (K : Type) [Field K] [Algebra (Qb p) K] (f : Φ.J l → K) (τ τ' : K →+* Φ.C 0),
        Φ.IsEmbeddingOverPadicAlgClosure₄ τ → (∀ j, τ (f j) = y j) →
        (∀ s : Qb p, τ' (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (gl e s))) →
        ∑ j, (Φ.z 0).G.θ j * τ' (f (Φ.ι0 l j)) = 0 → Φ.nv l e (fun j => τ' (f j)) ∈ Φ.VisiblePointLimits₃ a l) ∧
      Algebra.trdeg (PadicAlgCl p) (RatioFieldOverAlgClosure p y) = 1 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      (∃ j, y (Φ.ι0 l j) ∉ (Φ.z 0).G.C') ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 ∧
      (∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j)) ∧
      ∀ y' : Φ.J l → ℂ_[p], IsSpecializationOverAlgClosure p y y' → (∀ j, y' (Φ.ι0 l j) = 0) → y' = 0

open Classical in
def VisibleClassSumOnChains : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0), ∀ y0 ∈ Φ.VisiblePointLimits₃ a 0,
    ∀ Good : Φ.I 0 → Prop,
    (∀ y, Φ.Chain a y → y 0 = y0 → ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₇ m x (y m) → Good (Φ.ancestorZero m x)) →
    ∃ (N : ℕ) (w : Φ.I 0 → ℕ), N ≠ 0 ∧ (∀ x, w x ≠ 0 → Φ.PointTendsTo₇ 0 x y0 ∧ Good x) ∧ ∀ j b,
      (N : Φ.C 0) * ∑ x ∈ Finset.univ.filter (fun x => Φ.PointTendsTo₇ 0 x y0), (Φ.m 0 x : Φ.C 0) * Φ.LevelZeroCoordinates x j b =
        ∑ x, (w x : Φ.C 0) * Φ.LevelZeroCoordinates x j b

def OrbitCountBound : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0),
    (∀ l m, l ≤ m → ∀ (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0), (∀ i, f i ∈ Φ.VisiblePointLimits₃ a m) →
      (∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) → n < (Φ.M l).R) ∧
    (∀ (l n : ℕ) (f : Fin n → ∀ m, Φ.J m → Φ.C 0), (∀ i, Φ.Chain a (f i)) →
      (∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) → n < (Φ.M l).R) ∧
    ∀ y, Φ.Chain a y → Free Φ y → ∀ l, ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₇ m x (y m) ∧ Φ.IsAncestor₇ x l x'}.ncard < (Φ.M 0).R
def FreenessStatement : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → Free Φ y

def TowerProperty : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0),
    Φ.Chain a y → Free Φ y → ∃ (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0),
      Φ.GeneratedByMatrixFamily T f ∧ Φ.MapsGeneratorsToChain₇ a T f τ ∧ ∀ l j, τ (f l j) = y l j
def CuspCondition : Prop := ∀ (X : Ctx p) (A : Arith X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0 A, PlaceStabilisersInCuspGroups T
def TowerStabiliserGroup : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ →
    Free Φ (fun l j => τ (f l j)) ∧ (∃ q, Φ.IsDecompositionLift₃ T τ q) ∧
    (∀ q, Φ.IsDecompositionLift₃ T τ q → ∀ l, ∃ W : Subgroup (Φ.z 0).G.De,
      (∀ σ, σ ∈ W ↔ Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V l) ∧ (Φ.z 0).G.HoldsOnOpenGaussSubgroup (· ∈ W) ∧ W.index < (Φ.M l).R ∧
      (∀ σ ∈ W, ∀ σ' ∈ W, q (σ * σ') = q σ * q σ') ∧
      ∀ (h : ℕ) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p (Φ.V l) fun v => P v i) →
        (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => P (q σ)) ∧
    ∀ (l : ℕ) (y' : Φ.J l → Φ.C 0), Spec p (fun j => τ (f l j)) y' → y' ≠ 0 →
      ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0 →
      ∃ (τ' : T.KK →+* Φ.C 0) (la : Φ.C 0), Φ.MapsGeneratorsToChain₇ a T f τ' ∧ ∀ j, y' j = la * τ' (f l j)
def TowerPointProperty : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
      Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ → Φ.IsDecompositionLift₃ T τ q → PP Φ a T f τ q
def RamificationLocusFinite : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ →
      (∀ τ' q, Φ.MapsGeneratorsToChain₇ a T f τ' → Φ.IsDecompositionLift₃ T τ' q → PP Φ a T f τ' q) → PlaceStabilisersInCuspGroups T → FinitelyManyRamifiedPlaces₃ T
def TowerFieldIsUnionOfCurveFields : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (T : Pre A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F), Φ.GeneratedByMatrixFamily T.toPre0 f →
    Φ.MapsGeneratorsToChain₇ a T.toPre0 f τ → Φ.IsDecompositionLift₃ T.toPre0 τ q → PP Φ a T.toPre0 f τ q → T.Tower

end
end AbsoluteGrothendieck.CrossedProductExtension.LevelTower
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Ctx p} {A : Arith X}

abbrev gl (e : GroupCrossedProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)
def Trn (f : GroupCrossedProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v v', CrossedProductTowers.GroupCrossedProduct.inl v' = f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹ →
    (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (gl f) * gl f • w v
def Good (T : Pre0 A) (f : GroupCrossedProduct A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (gl f s)) ∧
  ∀ (V V' : Subgroup X.F) (w1 w2 w1' w2' : X.F → ℂ_[p]) (g1 g2 g1' g2' : T.KK), IsOpen (V : Set X.F) →
    w1 ∈ WeightOneHoms₄ A V → w2 ∈ WeightOneHoms₄ A V → Trn f V V' w1 w1' → Trn f V V' w2 w2' → T.IsDifferentialFormOf₂ V w1 g1 → T.IsDifferentialFormOf₂ V w2 g2 →
    T.IsDifferentialFormOf₂ V' w1' g1' → T.IsDifferentialFormOf₂ V' w2' g2' → ψ (g1 / g2) = g1' / g2'
def Mx (T : Pre0 A) (V : Subgroup X.F) : Prop :=
  ∀ s ∈ V, ∀ ψ : T.KK →+* T.KK, Good T (CrossedProductTowers.GroupCrossedProduct.inl s) ψ → s ∈ T.D
def Lead (T : Pre0 A) (O : Place (Qb p) T.KK) (W : Subgroup X.F) (y : X.F) : Prop :=
  ∀ w ∈ WeightOneHoms₄ A W, ∀ w' ∈ WeightOneHoms₄ A W, ∀ g g' : T.KK, T.IsDifferentialFormOf₂ W w g → T.IsDifferentialFormOf₂ W w' g' → w y = 0 → w' y ≠ 0 →
    O.1.valuation g < O.1.valuation g'
def IsCuspidalPlace₂ (T : Pre0 A) (O : Place (Qb p) T.KK) (I : Subgroup X.F) : Prop :=
  ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∀ y ∈ I ⊓ W, Lead T O W y
def Fix (T : Pre0 A) (O : Place (Qb p) T.KK) (e : T.E) : Prop := ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1
def Sect (T : Pre0 A) (O : Place (Qb p) T.KK) {M : Mod X} (z : Pt M) (a : Fin (M.d + 1) → ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ M.V ∧
    gl (e : GroupCrossedProduct A) = (u : padicAbsGaloisGroup p) ∧ Fix T O e ∧
    ∀ j, form (z.c j) (M.ab (e : GroupCrossedProduct A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j
def FormsHaveLargerOrder (T : Pre0 A) (O : Place (Qb p) T.KK) {M : Mod X} (z : Pt M) : Prop :=
  (∃ j g, T.IsDifferentialFormOf₂ M.V (fm z j) g ∧ g ≠ 0) ∧ ∃ w ∈ WeightOneHoms₄ A M.V, ∃ g0, T.IsDifferentialFormOf₂ M.V w g0 ∧
    ∀ j g, T.IsDifferentialFormOf₂ M.V (fm z j) g → O.1.valuation g < O.1.valuation g0
def Dat (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK)
    (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  (L0.Pt.Alg z) A ∧ OmZ T z g ∧ g ≠ 0 ∧ Gens T M.V B U ∧ z.Grp U ∧ ∀ j, g j ∈ B
def IsZeroWithClass₃ (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  ∑ j, z.G.θ j * io (g j) = 0 ∧ z.Cl x ∧ IsPt T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
  (∀ k, ∃ w ∈ z.K x, ∀ i, ∑ r, W72.ev0 w r * z.G.zp (M.ab (M.b r) i) = z.G.hy (fun δ => M.ab (q δ)) i k) ∧
  ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
    ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ M.V ∧ gl (e : GroupCrossedProduct A) = (u : padicAbsGaloisGroup p) ∧
      (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProduct A).left)
def IsConjugateTower₃ (T T' : Pre A) (g : X.F) (φ : T.KK ≃+* T'.KK) : Prop :=
  (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s) ∧ φ T.x = T'.x ∧
  (∀ e : GroupCrossedProduct A, CrossedProductTowers.GroupCrossedProduct.inl g * e * (CrossedProductTowers.GroupCrossedProduct.inl g)⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
  (∀ (e : T.E) (e' : T'.E), (e' : GroupCrossedProduct A) = CrossedProductTowers.GroupCrossedProduct.inl g * (e : GroupCrossedProduct A) * (CrossedProductTowers.GroupCrossedProduct.inl g)⁻¹ →
    ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
  ∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
    (∀ v, (g * v * g⁻¹ ∈ V' ↔ v ∈ V) ∧ w' (g * v * g⁻¹) = w v) →
    IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHoms₄ A V' ↔ w ∈ WeightOneHoms₄ A V) ∧ ∀ γ, T'.IsDifferentialFormOf₂ V' w' (φ γ) ↔ T.IsDifferentialFormOf₂ V w γ
def Base (A : Arith X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : Mod X) (z : Pt M) : Prop :=
  IsCuspGeneratorAtLevel M c t y U ∧ (L0.Pt.Alg z) A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
  (∀ w ∈ WeightOneHoms₄ A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
  (∃ α H, CuspCocycleIsCoboundary z y α H ∧ z.m (lin z α) = 1) ∧
  ∀ x, z.Cl x → z.eta x = 0 → ∃ f ∈ U, ∃ α H, CuspCocycleIsCoboundary z (f * y * f⁻¹) α H ∧ z.m (lin z α) = 1 ∧ Eqv z.β (lin z α) x
end
variable (p)

def ClassesOverCappedCusp : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → ∃ (y : X.F) (M : Mod X) (z : Pt M), Base A c t y U M z

def VisibleClassFromTower : Prop := ∀ (X : Ctx p) (A : Arith X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : Mod X) (z : Pt M), M.V ≤ N → M.IsFull → z.Level → (L0.Pt.Alg z) A →
      ∀ y, z.IsVisible₂ y → ∃ x, z.Cl x ∧ z.HasBlockPointAt x y ∧ ∃ T : Pre A, T.Tower ∧ Mx T.toPre0 M.V ∧
        ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), IsPt T.toPre0 M.V z.G io q ∧
          z.eta x = - z.G.hy fun δ => M.ab (q δ)

structure In : Prop where
  h : TowerFormsPoints.In p
  emb : L0.EmbeddingStatement p
  eig : EigenvectorStatement p
  bc : BaseChangeStatement p
  dual : ClassDuality p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  ce : ConstantClassPlane.ConstantClassDimensionBound p
  vis : W80.EveryPointVisible p
  r4 : W80.EigensectionValueClusterLimit p
  same : W80.CurveUniqueness p
  mult : W80.CoverMultiplicityFullLattice p
  pointProperty : W80.EigensectionValuesAtZero p
  step0 : W80.StepZeroStatement p
  dec : W77.WeightZeroOneDecomposition p
  cusp : W77.CuspCondition p
  pow : PadicPowers p
  cen : CentraliserProperties p
  span : TowerFormsPoints.AlgebraicFormsSpan p
  finL : TowerFormsPoints.FiniteSetInFiniteExtension p
  tw : TowerFormsPoints.TwistedConjugationAction p
  gens : GeneratorsOpenStabiliser p
  perf : PerfectnessStatement p
  lim : TowerFormsPoints.LimitProperties
  c3 : TowerFormsPoints.HyperplanePointGivesBlock p
  c3y : L1.HyperplaneClassEigensectionValues p
  c7p : L1.CuspClassesMultiplicityOne p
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

def PointClassEigensectionValues : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    (L0.Pt.Alg z) A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₄ T.toPre0 z.G io →
    ∑ j, z.G.θ j * io (g j) = 0 → ∃ x q, IsZeroWithClass₃ T.toPre0 z g B U io x q
def PointFormValueAtZero : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X),
    (∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPt T.toPre0 M.V G io q →
      ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK), (fun v => form c (M.ab v)) ∈ WeightOneHoms₄ A M.V →
        T.IsDifferentialFormOf₂ M.V (fun v => form c (M.ab v)) g → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = io g * d k) ∧
    ∀ (z : Pt M) (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), (L0.Pt.Alg z) A →
      OmZ T.toPre0 z g → IsPt T.toPre0 M.V z.G io q →
      (∑ j, z.G.θ j * io (g j) = 0 ↔ ∀ k, ∑ j, z.G.θ j * Ept z q j k = 0) ∧
      (∑ j, z.G.θ j * io (g j) = 0 → g ≠ 0 → Two T.toPre0 M.V ∧
        ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 → ∑ l, z.G.θ l * io (Dx (g l)) ≠ 0 ∧
          ∀ j k, Ept z q j k = - (io (g j) * io (g k)) / ∑ l, z.G.θ l * io (Dx (g l)))
def ThirdPartStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M M' : Mod X) (z : Pt M) (z' : Pt M')
    (s : Step z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), (L0.Pt.Alg z) A → (L0.Pt.Alg z') A → OmZ T.toPre0 z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPt T.toPre0 M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * Ept (on z' (s.pt N)) (q N) j k = 0) →
    (∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPt T.toPre0 M.V z.G io0 q0 ∧ (∃ j k, Ept z q0 j k ≠ 0) ∧
      ∀ j k, Tendsto (fun N => Ept (on z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (s.φ (Ept z q0 j k)))) ∨
    ((∀ j k, Tendsto (fun N => Ept (on z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (0 : z'.G.CC))) ∧
      ∃ O : Place (Qb p) T.KK, TendsToPlace 𝒰 (fun N => io N) O ∧
        ∃ l, ∀ j, O.1.valuation (g (s.ι j)) < O.1.valuation (g l))
def UltrafilterTowerDatumConstant : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (T : ℕ → Pre A) (𝒰 : Ultrafilter ℕ)
    (Q : ℕ → Prop), M.IsFull → (∀ᶠ N in (𝒰 : Filter ℕ), Q N ∧ Two (T N).toPre0 M.V) →
    ∃ N0, Q N0 ∧ ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (n : ℕ) (G : GaussField₂ p n) (τ : (T N).KK →+* G.CC) (q' : G.De → X.F),
      IsPt (T N).toPre0 M.V G τ q' → ∃ (io : (T N0).KK →+* G.CC) (q : G.De → X.F), IsPt (T N0).toPre0 M.V G io q ∧
        ∀ c : Fin M.h → ℂ_[p], (fun v => form c (M.ab v)) ∈ WeightOneHoms₄ A M.V → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = G.frm c (fun i => G.hy (fun δ => M.ab (q' δ)) i k)
def LimitClassHasPlaceCocycle : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M) (zn : ℕ → Pt M)
    (e : ℕ → Fin (M.d + 1) → ℕ) (J : Finset (Fin (M.d + 1))) (𝒰 : Ultrafilter ℕ) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : ℕ → (T.KK →+* z.G.CC)) (x : ℕ → z.G.CC)
    (q : ℕ → z.G.De → X.F) (κ : z.G.CC) (O : Place (Qb p) T.KK) (a : Fin (M.d + 1) → ℂ_[p]),
    Dat T.toPre0 z g B U → Scl z zn e → Shr 𝒰 (J : Set (Fin (M.d + 1))) e → TendsToPlace 𝒰 (fun N => io N) O →
    Tendsto x 𝒰 (𝓝 κ) →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClass₃ T.toPre0 (on z (zn N)) (fun j => (p : T.KK) ^ e N j * g j) B U (io N) (x N) (q N)) →
    (κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j) → ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ f : T.E,
      (f : GroupCrossedProduct A).left ∈ M.V ∧ gl (f : GroupCrossedProduct A) = (u : padicAbsGaloisGroup p) ∧ Fix T.toPre0 O f ∧ ∀ j ∈ J,
        form (z.c j) (M.ab (f : GroupCrossedProduct A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) ∧
    ∀ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex → (∀ u ∈ H, ∀ f : T.E, (f : GroupCrossedProduct A).left ∈ M.V →
      gl (f : GroupCrossedProduct A) = (u : padicAbsGaloisGroup p) → Fix T.toPre0 O f → ∀ j ∈ J,
        form (z.c j) (M.ab (f : GroupCrossedProduct A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) →
      κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j)

def WeightOneFormsAlgebraicAtCusps : Prop := ∀ (X : Ctx p) (A : Arith X) (V : Subgroup X.F), IsOpen (V : Set X.F) → ∀ w ∈ WeightOneHoms₄ A V,
    ∀ y ∈ V, y ∈ Cusp X.x → ∃ a : Qb p, w y = algebraMap (Qb p) ℂ_[p] a
def ChainOpenNormalCofinal : Prop := ∀ (X : Ctx p) (A : Arith X) (V : Subgroup X.F),
    (∀ W, IsOpen (V : Set X.F) → IsKernelChain V W → IsOpen (W : Set X.F) ∧ W ≤ V ∧ ∀ v ∈ V, ∀ w ∈ W, v * w * v⁻¹ ∈ W) ∧
    ∀ (M : Mod X) (z : Pt M), M.V = V → M.IsFull → z.Level → (L0.Pt.Alg z) A → ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W, IsKernelChain V W ∧ W ≤ N
open Classical in
def TotalMultiplicityOverClass : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M) (W : Subgroup X.F), (L0.Pt.Alg z) A →
    IsKernelChain M.V W → ∃ (M1 : Mod X) (z1 : Pt M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
      (φ : z.G.CC ≃+* z1.G.CC), M1.V = W ∧ (L0.Pt.Alg z1) A ∧ Sub z z1 j ι φ ∧ ∀ κ XX, z1.Reps XX →
        ∑ x ∈ XX.filter (fun x => ∃ a, x = φ (κ + z.β a)), z1.m x = W.relIndex M.V * z.m κ
def VanishingCuspClass : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M) (c : Fin X.n) (t y : X.F)
    (U : Subgroup X.F), 2 ≤ X.n → (L0.Pt.Alg z) A → IsCuspGeneratorAtLevel M c t y U → (∃ α H, CuspCocycleIsCoboundary z y α H) ∧ ∀ α H, CuspCocycleIsCoboundary z y α H →
      (∀ α' H', CuspCocycleIsCoboundary z y α' H' → α' = α) ∧ z.Cl (lin z α) ∧ ∃ w ∈ z.K (lin z α),
        ∀ l : X.F → ℤ_[p], IsHom p M.V l → ∑ r, W72.ev0 w r * z.G.zp (l (M.b r)) = z.G.zp (l y)
def CuspKillingLatticeExists : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ (M : Mod X) (z : Pt M), M.V ≤ N → (L0.Pt.Alg z) A → (∀ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ M.V, M.ab y = 0) →
      ∃ (y : X.F) (Mf : Mod X) (zf : Pt Mf) (s : Step z zf), s.k = 0 ∧ (L0.Pt.Alg zf) A ∧ IsCuspGeneratorAtLevel Mf c t y M.V ∧
        ∀ w ∈ WeightOneHoms₄ A Mf.V, w y = 0 → ∀ v ∈ Mf.V, Mf.ab v = 0 → w v = 0
def DepthZeroStepCuspValues : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), 2 ≤ X.n → (L0.Pt.Alg z) A →
    ∃ (M' : Mod X) (z' : Pt M') (s : Step z z'), s.k = 0 ∧ M'.IsFull ∧ (L0.Pt.Alg z') A ∧
      ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) α H, IsCuspGeneratorAtLevel M c t y U → CuspCocycleIsCoboundary z y α H → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N in atTop, ∃ v ∈ Submodule.span z'.G.CC
          {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' (lin z α) ∧ ∃ w' ∈ (s.pt N).K x', v = W72.ev0 w'},
          ∀ i, ‖∑ r, v r * z'.G.zp (M'.ab (M'.b r) i) - z'.G.zp (M'.ab y i)‖ ≤ ε

def TowerEnlargementToStabilizer : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F), NoStableNoncuspidalClass p X.ρ X.x →
    IsOpen (V : Set X.F) → T.Tower → Mx T.toPre0 V → ∃ (T' : Pre A) (φ : T'.KK ≃+* T.KK), T'.Tower ∧
      Mx T'.toPre0 ⊤ ∧ ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPt T.toPre0 V G io q →
        IsPt T'.toPre0 V G (io.comp φ) q
def AuxiliaryStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F) (O : Place (Qb p) T.KK),
    IsOpen (V : Set X.F) → T.Tower → Mx T.toPre0 ⊤ → (∀ d, T.SendsPlaceTo d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : Mod X) (z : Pt M) (zn : ℕ → Pt M)
      (e : ℕ → Fin (M.d + 1) → ℕ) (𝒰 : Ultrafilter ℕ), IsKernelChain V M.V → M.V ≤ N → M.IsFull → Scl z zn e →
      ∀ (T1 T2 : Pre A) (f1 f2 : X.F) (φ1 : T.KK ≃+* T1.KK) (φ2 : T.KK ≃+* T2.KK) g1 B1 U1 g2 B2 U2
        (io1 : ℕ → (T1.KK →+* z.G.CC)) (io2 : ℕ → (T2.KK →+* z.G.CC)) (x1 x2 : ℕ → z.G.CC)
        (q1 q2 : ℕ → z.G.De → X.F), f1 ∈ V → f2 ∈ V → IsConjugateTower₃ T T1 f1 φ1 → IsConjugateTower₃ T T2 f2 φ2 →
        Dat T1.toPre0 z g1 B1 U1 → Dat T2.toPre0 z g2 B2 U2 →
        TendsToPlace 𝒰 (fun N a => io1 N (φ1 a)) O → TendsToPlace 𝒰 (fun N a => io2 N (φ2 a)) O →
        (∀ᶠ N in (𝒰 : Filter ℕ),
          IsZeroWithClass₃ T1.toPre0 (on z (zn N)) (fun j => (p : T1.KK) ^ e N j * g1 j) B1 U1 (io1 N) (x1 N) (q1 N) ∧
          IsZeroWithClass₃ T2.toPre0 (on z (zn N)) (fun j => (p : T2.KK) ^ e N j * g2 j) B2 U2 (io2 N) (x2 N) (q2 N) ∧
          Eqv (on z (zn N)).β (x1 N) (x2 N)) → f2 * f1⁻¹ ∈ M.V
def CuspidalPlaceFixedByCuspGroup : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F) (T : Pre A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → c ≠ c0 → T.Tower → Mx T.toPre0 ⊤ →
    IsCuspidalPlace₂ T.toPre0 O (Cyc (t * X.x c * t⁻¹)) → ∀ i ∈ Cyc (t * X.x c * t⁻¹), T.SendsPlaceTo i O O
def ClassHasFormOfTowerZero : Prop := ∀ (X : Ctx p) (A : Arith X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (M : Mod X) (z : Pt M), M.V ≤ N → M.IsFull → z.Level → (L0.Pt.Alg z) A →
      ∀ x, z.Cl x → ∃ T : Pre A, T.Tower ∧ Mx T.toPre0 ⊤ ∧ ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F),
        IsPt T.toPre0 M.V z.G io q ∧ ∀ j k, Ept z q j k = - z.E x j k
def LevelStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M M' : Mod X)
    (z : Pt M) (z' : Pt M') (s : Step z z'), 2 ≤ X.n → Base A c t y U M z → s.k = 0 → M'.IsFull →
    ∀ᶠ N in atTop, (s.pt N).Level
def PlaceOverCuspClass : Prop := ∀ (X : Ctx p) (A : Arith X), 2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : Mod X) (z : Pt M),
      U ≤ N → Base A c t y U M z →
      (∃ (M' : Mod X) (z' : Pt M'), M'.V = M.V ∧ M'.IsFull ∧ z'.Level ∧ (L0.Pt.Alg z') A) ∧
      ∃ (T : Pre A) (O : Place (Qb p) T.KK), ∃ f ∈ U, ∃ α H, ∃ b : M.B, T.Tower ∧ Mx T.toPre0 ⊤ ∧
        CuspCocycleIsCoboundary z (f * y * f⁻¹) α H ∧ z.m (lin z α) = 1 ∧ Sect T.toPre0 O z (fun j => α j + form (z.c j) b) ∧
        FormsHaveLargerOrder T.toPre0 O z
def ExhaustionAtOneLevel : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : Mod X)
    (z : Pt M) α H (b : M.B) (T : Pre A) (O : Place (Qb p) T.KK), 2 ≤ X.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    c ≠ c0 → IsCuspGeneratorAtLevel M c t y U → (L0.Pt.Alg z) A → CuspCocycleIsCoboundary z y α H → z.m (lin z α) = 1 → T.Tower → Mx T.toPre0 ⊤ →
    Sect T.toPre0 O z (fun j => α j + form (z.c j) b) → FormsHaveLargerOrder T.toPre0 O z → (∀ d, T.SendsPlaceTo d O O → d = 1) →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ W, IsKernelChain M.V W → W ≤ N →
      ∃ g ∈ M.V, ∀ y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ W, Lead T.toPre0 O W (g⁻¹ * y1 * g)

def NonsplitBranchPointMainStatement : Prop := In p → VisibleClassFromTower p → L1.TowerHasBranchPoint p

end
end AbsoluteGrothendieck.CrossedProductExtension.W82
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NormStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (c : Fin X.n) (t : X.F) (T : Pre A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → IsCuspidalPlace₂ T.toPre0 O (Cyc (t * X.x c * t⁻¹)) → ∀ e : T.E, Fix T.toPre0 O e →
    ∀ a ∈ Cyc (t * X.x c * t⁻¹), W77.cj (e : GroupCrossedProduct A) a ∈ Cyc (t * X.x c * t⁻¹)

def CuspidalPlaceLimitOfZeros : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) →
    ∃ (M : Mod X) (n : ℕ) (G : GaussField₂ p n) (E : ℕ → Fin M.h → Fin n → G.CC), M.IsFull ∧ M.V ≤ N ∧
      ∀ T : Pre A, Two T.toPre0 N → ∀ O : Place (Qb p) T.KK, IsCuspidalPlace₂ T.toPre0 O (Cyc (t * X.x c * t⁻¹)) →
        ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
          (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPt T.toPre0 M.V G (io i) (q i) ∧
            G.hy (fun δ => M.ab (q i δ)) = E i) ∧ TendsToPlace (hyperfilter ℕ) (fun i => io i) O

end
end AbsoluteGrothendieck.CrossedProductExtension.W82
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ZerosTendToPlaceForExponents {n : ℕ} (J : Set (Fin n)) (e : ℕ → Fin n → ℕ) (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F) (G : GaussField₂ p n) (g : Fin n → T.KK)
    (O : Place (Qb p) T.KK), IsOpen (V : Set X.F) → (∀ j, g j ∈ T.M V) → (∃ j ∈ J, g j ≠ 0) →
    (∃ l, ∀ j ∈ J, O.1.valuation (g j) < O.1.valuation (g l)) →
    ∃ io : ℕ → (T.KK →+* G.CC), (∀ N, IsEmbeddingOverAlgClosure₄ T.toPre0 G (io N)) ∧ TendsToPlace 𝒰 (fun N => io N) O ∧
      ∀ᶠ N in (𝒰 : Filter ℕ), ∑ j, G.θ j * io N ((p : T.KK) ^ e N j * g j) = 0

end
end AbsoluteGrothendieck.CrossedProductExtension.W82
end
