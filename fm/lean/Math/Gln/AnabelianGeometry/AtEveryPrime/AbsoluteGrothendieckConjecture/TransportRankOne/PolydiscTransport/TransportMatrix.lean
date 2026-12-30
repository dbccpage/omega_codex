import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def symmetryFoxMatrix₂AtEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) :
    Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h) := Matrix.of fun r1 r => M1.D (y.φ (M.b r : X.F)) r1

theorem continuous_symmetry_restrict₃_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) :
    Continuous fun v : M.V => (⟨y.φ v, y.bij.mapsTo v.2⟩ : M1.V) :=
  (continuousOn_iff_continuous_domRestrict.mp y.cont).subtype_mk _

theorem foxDerivation_eq_symmetryFoxMatrix_mulVec_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) :
    ∀ v ∈ M.V, M1.D (y.φ v) = (symmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r) := by
  obtain ⟨hP, hF, -⟩ := hD
  obtain ⟨hP1, hF1, -⟩ := hD1
  have hb : IsFreeProPBasis p M.V M.R M.b := M.ex.2.1
  have hab1 := hP1.2.2.1
  intro v hv
  funext r1
  have hm : ∀ v : M.V, y.φ v ∈ M1.V := fun v => y.bij.mapsTo v.2
  refine crossedMap_ext_of_basis (p := p) (h := M1.h) hb (a := fun v : M.V => M1.ab (y.φ v))
    (fun v w => by
      show M1.ab (y.φ ((v : X.F) * w)) = _
      rw [y.mul _ v.2 _ w.2]; exact abelianCoords_mul hab1 (hm v) (hm w))
    (fun k => (isLocallyConstant_toZModPow_of_isHom₂ hab1 k).comp_continuous (continuous_symmetry_restrict₃_atEveryPrime y))
    (E1 := fun v : M.V => M1.D (y.φ v) r1)
    (E2 := fun v : M.V => (symmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) r1)
    (fun v w => by
      show M1.D (y.φ ((v : X.F) * w)) r1 = _
      rw [y.mul _ v.2 _ w.2, hF1.1 _ (hm v) _ (hm w)]; rfl)
    (fun v w => by
      show (symmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D ((v : X.F) * w) r)) r1 = _
      rw [hF.1 _ v.2 _ w.2, y.hq _ v.2]
      have e : (fun r => psh p (latticeMapMatrix₂ p y.q) ((M.D (v : X.F) + th p (M.ab (v : X.F)) • M.D (w : X.F)) r)) =
          (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) +
            th p (y.q (M.ab (v : X.F))) • fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (w : X.F) r) := by
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← psh_th, psh_eq, map_add, map_mul]
      rw [e, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun k => (hF1.2.2.2.1 k r1).comp_continuous (continuous_symmetry_restrict₃_atEveryPrime y))
    (fun k => by
      obtain ⟨g, hg⟩ := psh_lc (latticeMapMatrix₂ p y.q) k
      have e : (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          ((symmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) r1)) =
          (fun x : Fin M.R → padicIntMvPowerSeries p M.h ⧸ padicSeriesMaximalIdeal p M.h ^ k =>
            ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (symmetryFoxMatrix₂AtEveryPrime M M1 y r1 r) * g (x r)) ∘
          fun v : M.V => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := by
        funext v
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, hg]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r => hF.2.2.2.1 k r).comp _)
    (fun r => by
      show M1.D (y.φ ((M.b r : M.V) : X.F)) r1 =
        (symmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (fun r' => psh p (latticeMapMatrix₂ p y.q) (M.D ((M.b r : M.V) : X.F) r')) r1
      rw [hF.2.1 r, fin_castAdd_zero_eq₂, psh_single, Matrix.mulVec_single_one]; rfl)
    ⟨v, hv⟩
