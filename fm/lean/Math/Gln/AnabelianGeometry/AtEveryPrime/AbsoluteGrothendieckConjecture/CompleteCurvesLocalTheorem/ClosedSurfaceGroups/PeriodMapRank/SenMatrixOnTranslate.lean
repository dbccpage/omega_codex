import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.SenMatrixOnTranslate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.LatticeMapPullback

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

def r1_T_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) :
    Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC) :=
  M'.T.map (res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ))

def r1_δ_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) :
    Fin M'.R → PowerSeries z.G.CC :=
  fun r => res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p (th p (M'.ab (M'.b r)))) - 1

def r1_w_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p]) (y : X.F) :
    Fin M'.R → PowerSeries z.G.CC := fun r => res p z.G.io (fun a => z.β (π a)) (addCharBasisValues p ψ) (iA p (M'.D y r))

def r1_Cus_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : Prop :=
  ∃ (n : ℕ) (y : Fin n → X.F) (z : PtAtEveryPrime M) (a : Fin n → Fin (M.d + 1) → ℂ_[p]) (t : Fin n → padicInertiaSubgroup p → X.F)
    (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ (∀ f, y f ∈ Rad X.x) ∧
    (∀ v ∈ Rad X.x, M.D v ∈ Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun f => M.D (y f))) ∧
    ∀ f, ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H →
      M.D (X.ρ σ (y f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.ab (t f σ))) • M.D (y f) ∧
      ∀ j, form (z.c j) (M.ab (t f σ)) =
        chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a f j - a f j

def r1_Cov_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B) : Prop :=
  (∀ g ∈ M.V, ∃ q : M'.B ≃ₗ[ℤ_[p]] M'.B, ∀ w ∈ M'.V, M'.ab (g * w * g⁻¹) = q (M'.ab w)) ∧
    M.IsModPowerKernel k' M'.V ∧ (∀ a, ψ a ^ p ^ k = 1) ∧ (∀ i, v i ∈ M.V ∧ M.ab (v i) = - Pi.single i 1) ∧
    (∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) ∧
    (∀ i, ψ (M'.ab (v i ^ p ^ k')) = 1) ∧
    (∀ i l, l < i → ψ (M'.ab (v i * v l * (v i)⁻¹ * (v l)⁻¹)) = cm i l) ∧
    ∀ w ∈ M'.V, M.ab w = π (M'.ab w)

def r1_C_St_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), r1_Cov_atEveryPrime p k cm k' M' ψ v π →
    ∃ C C' : Fin M.h → Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ i, C i * C' i = 1 ∧ C' i * C i = 1 ∧ Matrix.vecMul (r1_δ_atEveryPrime p z π ψ) (C i) = r1_δ_atEveryPrime p z π ψ ∧
      (∀ r r', Hol (fun a => z.β (π a)) (C i r r') ∧ Hol (fun a => z.β (π a)) (C' i r r') ∧
        ∀ n, PowerSeries.coeff n (C i r r') ∈ z.G.FF) ∧
      (∀ w, r1_δ_atEveryPrime p z π ψ ⬝ᵥ w = 0 → ThetaConnection (r1_T_atEveryPrime p z π ψ) ((C i).mulVec w) =
        (C i).mulVec (ThetaConnection (r1_T_atEveryPrime p z π ψ) w - (PowerSeries.C (z.β (Pi.single i 1)) * PowerSeries.X) • w)) ∧
      ∃ m, C i ^ (p ^ k') = es (- ((p ^ k' : ℕ) : z.G.CC) * z.β (Pi.single i 1)) •
        (1 : Matrix (Fin M'.R) (Fin M'.R) _) - Matrix.vecMulVec m (r1_δ_atEveryPrime p z π ψ)) ∧
    (∀ i, ∀ y ∈ Rad X.x, (C i).mulVec (r1_w_atEveryPrime p z π ψ y) ∈ M'.TranslateCuspSpan z.G (fun a => z.β (π a)) (addCharBasisValues p ψ) ∧
      (C' i).mulVec (r1_w_atEveryPrime p z π ψ y) ∈ M'.TranslateCuspSpan z.G (fun a => z.β (π a)) (addCharBasisValues p ψ)) ∧
    ∀ i l, l < i → ∃ m, C i * C l =
      (PowerSeries.C (z.G.io (cm i l)) : PowerSeries z.G.CC) • (C l * C i) -
        Matrix.vecMulVec m (r1_δ_atEveryPrime p z π ψ)

def r1_Cg_St_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ) (M' : ModAtEveryPrime X)
    (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), r1_Cov_atEveryPrime p k cm k' M' ψ v π →
    ∃ Cg Cg' : X.F → Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ g ∈ M.V, Cg g * Cg' g = 1 ∧ Cg' g * Cg g = 1 ∧ Matrix.vecMul (r1_δ_atEveryPrime p z π ψ) (Cg g) = r1_δ_atEveryPrime p z π ψ ∧
      (∀ r r', Hol (fun a => z.β (π a)) (Cg g r r') ∧ Hol (fun a => z.β (π a)) (Cg' g r r') ∧
        ∀ n, PowerSeries.coeff n (Cg g r r') ∈ z.G.FF) ∧
      (∀ w, r1_δ_atEveryPrime p z π ψ ⬝ᵥ w = 0 → ThetaConnection (r1_T_atEveryPrime p z π ψ) ((Cg g).mulVec w) =
        (Cg g).mulVec (ThetaConnection (r1_T_atEveryPrime p z π ψ) w + (PowerSeries.C (z.β (M.ab g)) * PowerSeries.X) • w))) ∧
    (∀ g ∈ M.V, ∀ y ∈ Rad X.x, (Cg g).mulVec (r1_w_atEveryPrime p z π ψ y) ∈ M'.TranslateCuspSpan z.G (fun a => z.β (π a)) (addCharBasisValues p ψ) ∧
      (Cg' g).mulVec (r1_w_atEveryPrime p z π ψ y) ∈ M'.TranslateCuspSpan z.G (fun a => z.β (π a)) (addCharBasisValues p ψ)) ∧
    (∀ g ∈ M.V, ∀ g' ∈ M.V, ∃ m, Cg (g * g') = Cg g * Cg g' - Matrix.vecMulVec m (r1_δ_atEveryPrime p z π ψ)) ∧
    ∀ g ∈ M'.V, ∃ m, Cg g = (PowerSeries.C (z.G.io (ψ (M'.ab g))) * es (z.β (M.ab g))) •
      (1 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC)) - Matrix.vecMulVec m (r1_δ_atEveryPrime p z π ψ)
variable {p}

theorem coeff_translate_delta_mem_FF_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (ψ : AddChar M'.B ℂ_[p])
    (r : Fin M'.R) (n : ℕ) : PowerSeries.coeff n (r1_δ_atEveryPrime p z π ψ r) ∈ z.G.FF := by
  rw [r1_δ_atEveryPrime, map_sub]
  refine sub_mem (coeff_onS_pullback_mem_FF₃_atEveryPrime z π _ n) ?_
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
