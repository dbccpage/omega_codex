import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.InverseMap

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def inverseSymmetryFoxMatrix₂ {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) (y : Sym M M1) :
    Matrix (Fin M.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h) :=
  Matrix.of fun r r1 => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃ y (M1.b r1 : X1.F)) r)

theorem inverseSymmetryFoxMatrix_mulVec₂ {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) (y : Sym M M1) act c up U act1 c1 up1 U1
    (hD : Data p M act c up U) (hD1 : Data p M1 act1 c1 up1 U1) :
    ∀ w ∈ M1.V, (inverseSymmetryFoxMatrix₂ M M1 y).mulVec (M1.D w) = fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃ y w) r) := by
  obtain ⟨hP, hF, -⟩ := hD
  obtain ⟨hP1, hF1, -⟩ := hD1
  have hb1 : IsFreeProPBasis p M1.V M1.R M1.b := M1.ex.2.1
  have hab1 := hP1.2.2.1
  intro w hw
  funext r
  refine crossedMap_ext_of_basis (p := p) (h := M1.h) hb1 (a := fun w : M1.V => M1.ab w)
    (fun v w => abelianCoords_mul hab1 v.2 w.2) (isLocallyConstant_toZModPow_of_isHom₂ hab1)
    (E1 := fun w : M1.V => (inverseSymmetryFoxMatrix₂ M M1 y).mulVec (M1.D w) r)
    (E2 := fun w : M1.V => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃ y w) r))
    (fun v w => by
      show (inverseSymmetryFoxMatrix₂ M M1 y).mulVec (M1.D ((v : X1.F) * w)) r = _
      rw [hF1.1 _ v.2 _ w.2, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun v w => by
      show psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃ y ((v : X1.F) * w)) r) = _
      rw [symmetryInverse_mul₃ y v.2 w.2, hF.1 _ (symmetryInverse_mem₃ y v.2) _ (symmetryInverse_mem₃ y w.2)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, psh_eq, map_add, map_mul]
      rw [← psh_eq (latticeMapMatrix₂ p y.q) (th p (M.ab (symmetryInverse₃ y v))), psh_th, ← y.hq _ (symmetryInverse_mem₃ y v.2),
        symmetry_apply_symmetryInverse₂ y v.2])
    (fun k => by
      have e : (fun w : M1.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          ((inverseSymmetryFoxMatrix₂ M M1 y).mulVec (M1.D (w : X1.F)) r)) =
          (fun x : Fin M1.R → padicIntMvPowerSeries p M1.h ⧸ padicSeriesMaximalIdeal p M1.h ^ k =>
            ∑ r1, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (inverseSymmetryFoxMatrix₂ M M1 y r r1) * x r1) ∘
          fun w : M1.V => fun r1 => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (M1.D (w : X1.F) r1) := by
        funext w
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r1 => hF1.2.2.2.1 k r1).comp _)
    (fun k => by
      obtain ⟨g, hg⟩ := psh_lc (latticeMapMatrix₂ p y.q) k
      have e : (fun w : M1.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          (psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₃ y w) r))) =
          g ∘ (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r)) ∘
            fun w : M1.V => (⟨symmetryInverse₃ y w, symmetryInverse_mem₃ y w.2⟩ : M.V) := by
        funext w; simp only [Function.comp_apply, hg]
      rw [e]
      exact IsLocallyConstant.comp ((hF.2.2.2.1 k r).comp_continuous (continuous_symmetryInverse₃ y)) g)
    (fun r1 => by
      show (inverseSymmetryFoxMatrix₂ M M1 y).mulVec (M1.D ((M1.b r1 : M1.V) : X1.F)) r = _
      rw [hF1.2.1 r1, fin_castAdd_zero_eq₂, Matrix.mulVec_single_one]; rfl)
    ⟨w, hw⟩

theorem symmetryFoxMatrix_mul_inverse₂ {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) (y : Sym M M1) act c up U act1 c1 up1 U1
    (hD : Data p M act c up U) (hD1 : Data p M1 act1 c1 up1 U1) :
    symmetryFoxMatrix₂ M M1 y * inverseSymmetryFoxMatrix₂ M M1 y = 1 ∧ inverseSymmetryFoxMatrix₂ M M1 y * symmetryFoxMatrix₂ M M1 y = 1 := by
  constructor
  · refine Matrix.ext fun i j => ?_
    have := congrFun (foxDerivation_eq_symmetryFoxMatrix_mulVec M M1 y act c up U act1 c1 up1 U1 hD hD1 _ (symmetryInverse_mem₃ y (M1.b j).2)) i
    rw [symmetry_apply_symmetryInverse₂ y (M1.b j).2, foxDerivation_basis_eq_single₂ M1 act1 c1 up1 U1 hD1 j] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct] at this
    rw [Pi.single_apply] at this
    rw [this]; rfl
  · refine Matrix.ext fun r r' => ?_
    have := congrFun (inverseSymmetryFoxMatrix_mulVec₂ M M1 y act c up U act1 c1 up1 U1 hD hD1 _ (y.bij.mapsTo (M.b r').2)) r
    rw [symmetryInverse_apply_symmetry₂ y (M.b r').2, foxDerivation_basis_eq_single₂ M act c up U hD r'] at this
    have e2 := congrFun (psh_single (p := p) (latticeMapMatrix₂ p y.q) r') r
    rw [e2, Pi.single_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    rfl

theorem sum_symmetryFoxMatrix_mul_th_sub_one₂ {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) (y : Sym M M1) act c up U act1 c1 up1 U1
    (hD : Data p M act c up U) (hD1 : Data p M1 act1 c1 up1 U1) (r : Fin M.R) :
    ∑ r1, symmetryFoxMatrix₂ M M1 y r1 r * (th p (del p M1 r1) - 1) = psh p (latticeMapMatrix₂ p y.q) (th p (del p M r) - 1) := by
  have h1 := dZ_foxDerivation_eq_th_sub_one M1 act1 c1 up1 U1 hD1 _ (y.bij.mapsTo (M.b r).2)
  rw [y.hq _ (M.b r).2] at h1
  rw [psh_eq, map_sub, map_one, ← psh_eq, del, psh_th, ← h1]
  rfl
