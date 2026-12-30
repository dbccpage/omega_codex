import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.InverseTransportMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.FoxDerivativeIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.BasisDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.InverseMap


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def inverseSymmetryFoxMatrix₂AtEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) :
    Matrix (Fin M.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h) :=
  Matrix.of fun r r1 => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃AtEveryPrime y (M1.b r1 : X1.F)) r)

theorem inverseSymmetryFoxMatrix_mulVec₂_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) :
    ∀ w ∈ M1.V, (inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (M1.D w) = fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃AtEveryPrime y w) r) := by
  obtain ⟨hP, hF, -⟩ := hD
  obtain ⟨hP1, hF1, -⟩ := hD1
  have hb1 : IsFreeProPBasis p M1.V M1.R M1.b := M1.ex.2.1
  have hab1 := hP1.2.2.1
  intro w hw
  funext r
  refine crossedMap_ext_of_basis (p := p) (h := M1.h) hb1 (a := fun w : M1.V => M1.ab w)
    (fun v w => abelianCoords_mul hab1 v.2 w.2) (isLocallyConstant_toZModPow_of_isHom₂ hab1)
    (E1 := fun w : M1.V => (inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (M1.D w) r)
    (E2 := fun w : M1.V => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃AtEveryPrime y w) r))
    (fun v w => by
      show (inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (M1.D ((v : X1.F) * w)) r = _
      rw [hF1.1 _ v.2 _ w.2, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun v w => by
      show psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃AtEveryPrime y ((v : X1.F) * w)) r) = _
      rw [symmetryInverse_mul₃_atEveryPrime y v.2 w.2, hF.1 _ (symmetryInverse_mem₃_atEveryPrime y v.2) _ (symmetryInverse_mem₃_atEveryPrime y w.2)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, psh_eq, map_add, map_mul]
      rw [← psh_eq (latticeMapMatrix₂ p y.q) (th p (M.ab (symmetryInverse₃AtEveryPrime y v))), psh_th, ← y.hq _ (symmetryInverse_mem₃_atEveryPrime y v.2),
        symmetry_apply_symmetryInverse₂_atEveryPrime y v.2])
    (fun k => by
      have e : (fun w : M1.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          ((inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (M1.D (w : X1.F)) r)) =
          (fun x : Fin M1.R → padicIntMvPowerSeries p M1.h ⧸ padicSeriesMaximalIdeal p M1.h ^ k =>
            ∑ r1, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y r r1) * x r1) ∘
          fun w : M1.V => fun r1 => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (M1.D (w : X1.F) r1) := by
        funext w
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r1 => hF1.2.2.2.1 k r1).comp _)
    (fun k => by
      obtain ⟨g, hg⟩ := psh_lc (latticeMapMatrix₂ p y.q) k
      have e : (fun w : M1.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          (psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃AtEveryPrime y w) r))) =
          g ∘ (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r)) ∘
            fun w : M1.V => (⟨symmetryInverse₃AtEveryPrime y w, symmetryInverse_mem₃_atEveryPrime y w.2⟩ : M.V) := by
        funext w; simp only [Function.comp_apply, hg]
      rw [e]
      exact IsLocallyConstant.comp ((hF.2.2.2.1 k r).comp_continuous (continuous_symmetryInverse₃_atEveryPrime y)) g)
    (fun r1 => by
      show (inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y).mulVec (M1.D ((M1.b r1 : M1.V) : X1.F)) r = _
      rw [hF1.2.1 r1, fin_castAdd_zero_eq₂, Matrix.mulVec_single_one]; rfl)
    ⟨w, hw⟩

theorem symmetryFoxMatrix_mul_inverse₂_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) :
    symmetryFoxMatrix₂AtEveryPrime M M1 y * inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y = 1 ∧ inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y * symmetryFoxMatrix₂AtEveryPrime M M1 y = 1 := by
  constructor
  · refine Matrix.ext fun i j => ?_
    have := congrFun (foxDerivation_eq_symmetryFoxMatrix_mulVec_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 _ (symmetryInverse_mem₃_atEveryPrime y (M1.b j).2)) i
    rw [symmetry_apply_symmetryInverse₂_atEveryPrime y (M1.b j).2, foxDerivation_basis_eq_single₂_atEveryPrime M1 act1 c1 up1 U1 hD1 j] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct] at this
    rw [Pi.single_apply] at this
    rw [this]; rfl
  · refine Matrix.ext fun r r' => ?_
    have := congrFun (inverseSymmetryFoxMatrix_mulVec₂_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 _ (y.bij.mapsTo (M.b r').2)) r
    rw [symmetryInverse_apply_symmetry₂_atEveryPrime y (M.b r').2, foxDerivation_basis_eq_single₂_atEveryPrime M act c up U hD r'] at this
    have e2 := congrFun (psh_single (p := p) (latticeMapMatrix₂ p y.q) r') r
    rw [e2, Pi.single_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    rfl

theorem sum_symmetryFoxMatrix_mul_th_sub_one₂_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) (r : Fin M.R) :
    ∑ r1, symmetryFoxMatrix₂AtEveryPrime M M1 y r1 r * (th p (delAtEveryPrime p M1 r1) - 1) = psh p (latticeMapMatrix₂ p y.q) (th p (delAtEveryPrime p M r) - 1) := by
  have h1 := dZ_foxDerivation_eq_th_sub_one_atEveryPrime M1 act1 c1 up1 U1 hD1 _ (y.bij.mapsTo (M.b r).2)
  rw [y.hq _ (M.b r).2] at h1
  rw [psh_eq, map_sub, map_one, ← psh_eq, delAtEveryPrime, psh_th, ← h1]
  rfl
