import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneBase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ toV form beta FunAuxiliaryStatement IndependenceStatement Eqv)
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime

noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure SrcAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) where
  act : OpenInertiaAction p M.h
  c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])
  up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])
  U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)
  pair : Pair p X.ρ M.V act M.ab
  fox : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U
  ht : openActionHodgeTateData p M.d M.e act c up
  H0 : Subgroup (padicInertiaSubgroup p)
  H1 : Subgroup (padicInertiaSubgroup p)
  n1 : ℕ
  c' : ℝ
  gal : GalQ p act H0 U
    (CorrectedJetsCondition p act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Rad X.x : Set X.F)) M.lam)
  sen : isSenOperatorOnSeries p M.d M.e act c up H0 H1 U M.T n1 c'
  c_eq : ∀ j a, c j (toV p a) = form (z.c j) a
  G : GaussField₂ p (M.d + 1 + M.e)
  φ : z.G.CC →+* G.CC
  φ_norm : ∀ a, ‖φ a‖ = ‖a‖
  mapCompEmbedding : ∀ a, φ (z.G.io a) = G.io a
  φ_θ : ∀ j, φ (z.G.θ j) = G.θ (Fin.castAdd M.e j)
  Γ : Type
  [iG : Group Γ]
  [iT : TopologicalSpace Γ]
  [iTG : IsTopologicalGroup Γ]
  [iA : MulSemiringAction Γ G.CC]
  S : W4Base p G.CC Γ
  O : openImageBaseOver M.d M.e act c up S
  io_eq : O.io = G.io
  hN : W4Norm S
  hD : S.sDom
  hM : S.taAreMonomialVariables
  hF : S.F' = G.FF
  ta_eq : ∀ j, S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) = G.θ (Fin.castAdd M.e j) / G.θ (Fin.castAdd M.e 0)
  θ_fix : ∀ (σ : Γ) k, σ • G.θ k = G.θ k
  actB : Γ →* (M.B ≃ₗ[ℤ_[p]] M.B)
  actB_eq : ∀ σ a, toV p (actB σ a) = act (O.res σ) (toV p a)
attribute [instance] SrcAtEveryPrime.iG SrcAtEveryPrime.iT SrcAtEveryPrime.iTG SrcAtEveryPrime.iA

namespace SrcAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane.Src
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def β (a : M.B) : s.G.CC := beta p s.G.io (fun j => s.G.θ (Fin.castAdd M.e j)) s.c a

def γ (a : M.B) : s.G.CC :=
  ∑ l, s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l) * s.G.io (s.up l (toV p a))

def onP (f : padicComplexPowerSeries p M.h) : IteratedPowerSeries s.G.CC :=
  toPlaneSeries (MvPowerSeries.subst (fun i : Fin M.h => exM (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) - 1)
    (MvPowerSeries.map s.G.io f))

def iwasawaToPlane (f : padicIntMvPowerSeries p M.h) : IteratedPowerSeries s.G.CC := s.onP (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f)

def ck (σ : s.Γ) : s.G.CC := s.G.io (GaussFieldAbelConverse.zc p (s.S.chi σ : ℤ_[p]))

def a2 (σ : s.Γ) : IteratedPowerSeries s.G.CC →+* IteratedPowerSeries s.G.CC := coeffMapRescale (MulSemiringAction.toRingHom s.Γ s.G.CC σ) (s.ck σ)

def δ (_ : SrcAtEveryPrime z) (r : Fin M.R) : M.B := M.ab (M.b r)

def T : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC) := M.T.map s.onP

def TateCharacterPowerBound (H : Subgroup s.Γ) : Prop := ∀ i : ℕ, 1 ≤ i → ∃ cT : ℝ, ∀ (ν : ℕ), ∀ c ∈ s.G.FF, ∀ ε : ℝ,
    (∀ σ : H, (∀ a j, ‖(s.actB σ a - a) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
      ‖(s.S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖s.ck σ ^ i * (σ : s.Γ) • c - c‖ ≤ ε) → ‖c‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

structure IsPlaneBase (H : Subgroup s.Γ) : Prop where
  p3 : 2 ≤ p
  hFun : FunAuxiliaryStatement p
  hInd : IndependenceStatement p
  F_closed : IsClosed (s.G.FF : Set s.G.CC)
  io_mem_field : ∀ a, s.G.io a ∈ s.G.FF
  β_lin : ∀ a, s.β a = ∑ i, s.G.io (GaussFieldAbelConverse.zc p (a i)) * s.β (Pi.single i 1)
  γ_lin : ∀ a, s.γ a = ∑ i, s.G.io (GaussFieldAbelConverse.zc p (a i)) * s.γ (Pi.single i 1)
  β_F : ∀ a, s.β a ∈ s.G.FF
  γ_F : ∀ a, s.γ a ∈ s.G.FF
  β_low : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖s.β a‖
  radius_mem_field : s.S.vr ∈ s.G.FF
  dom : ∀ a, ‖s.γ a‖ ≤ ‖s.S.vr‖ * ‖s.β a‖
  ne_expConvergenceRadius : ∀ (n : ℕ) (a : M.B), (p : ℝ) ^ n * ‖s.S.vr‖ * ‖s.β a‖ ≠ expConvergenceRadius p
  padicIntFixed : ∀ (σ : s.Γ) (a : ℤ_[p]), σ • s.G.io (GaussFieldAbelConverse.zc p a) = s.G.io (GaussFieldAbelConverse.zc p a)
  F_stab : ∀ (σ : s.Γ), ∀ c ∈ s.G.FF, σ • c ∈ s.G.FF
  β_act : ∀ σ a, s.β (s.actB σ a) = s.ck σ * σ • s.β a
  γ_act : ∀ σ a, s.γ (s.actB σ a) = σ • s.γ a
  Mem_field_of_fixed : ∀ c : s.G.CC, (∀ σ ∈ s.S.De.subgroupOf H, σ • c = c) → c ∈ s.G.FF
  Chi_act_trivial_on_De : ∀ σ ∈ s.S.De, s.S.chi σ = 1 ∧ s.actB σ = 1 ∧ s.O.res σ = 1
  ax : AxLemmaProperty s.G.CC H ((p : ℝ) ^ 3)
  tf : s.TateCharacterPowerBound H
  gen : ∃ y : ℕ → s.G.CC, (∀ k, y k ∈ s.G.FF ∧ ‖y k‖ = 1 ∧ ∀ σ : s.Γ, σ • y k = y k) ∧
    ∀ k l, k ≠ l → ‖y k - y l‖ = 1

end SrcAtEveryPrime

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane
