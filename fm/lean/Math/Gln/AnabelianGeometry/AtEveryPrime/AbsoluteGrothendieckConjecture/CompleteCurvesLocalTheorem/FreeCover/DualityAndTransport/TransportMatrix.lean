import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TransportMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.ExistenceStatement


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hD : DataAtEveryPrime p M act c up U) : ∀ v ∈ M.V, dZ p (delAtEveryPrime p M) (M.D v) = th p (M.ab v) - 1 := by
  obtain ⟨hP, hF, -⟩ := hD
  have hb : IsFreeProPBasis p M.V M.R M.b := M.ex.2.1
  have hab := hP.2.2.1
  intro v hv
  have key := crossedMap_ext_of_basis (p := p) (h := M.h) hb (a := fun v : M.V => M.ab (v : X.F))
    (fun v w => abelianCoords_mul hab v.2 w.2) (isLocallyConstant_toZModPow_of_isHom₂ hab)
    (E1 := fun v : M.V => dZ p (delAtEveryPrime p M) (M.D (v : X.F))) (E2 := fun v : M.V => th p (M.ab (v : X.F)) - 1)
    (fun v w => by
      show dZ p (delAtEveryPrime p M) (M.D ((v : X.F) * w)) = _
      rw [hF.1 v v.2 w w.2, dZ_add_smul₂])
    (fun v w => by
      show th p (M.ab ((v : X.F) * w)) - 1 = _
      rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add]; ring)
    (fun k => by
      have e : (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (dZ p (delAtEveryPrime p M) (M.D (v : X.F)))) =
          fun v : M.V => ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) *
            Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (th p (delAtEveryPrime p M r) - 1) := by
        funext v; simp only [dZ, map_sum, map_mul]
      rw [e]
      exact (isLocallyConstant_pi_fin (f := fun v : M.V => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r))
        fun r => hF.2.2.2.1 k r).comp fun g => ∑ r, g r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (th p (delAtEveryPrime p M r) - 1))
    (fun k => by
      simp only [map_sub, map_one]
      exact (isLocallyConstant_mk_binomialMonomial hab k).sub (IsLocallyConstant.const _))
    (fun r => by
      show dZ p (delAtEveryPrime p M) (M.D ((M.b r : M.V) : X.F)) = th p (M.ab ((M.b r : M.V) : X.F)) - 1
      rw [hF.2.1 r, fin_castAdd_zero_eq₂, dZ_single_one]; rfl)
    ⟨v, hv⟩
  exact key

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem matrix_eq_of_mulVec_foxDerivative_eq_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1)
    (Ψ Ψ' : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h))
    (hΨ : ∀ v ∈ M.V, Ψ.mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) =
      Ψ'.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r))
    (hF : ∀ r : Fin M.R, M.D (M.b r : X.F) = Pi.single r 1) : Ψ = Ψ' := by
  refine Matrix.ext fun i r => ?_
  have := congrFun (hΨ _ (M.b r).2) i
  rw [hF r, psh_single, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  exact this

theorem foxDerivative_basis_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hD : DataAtEveryPrime p M act c up U) (r : Fin M.R) : M.D (M.b r : X.F) = Pi.single r 1 := by
  rw [hD.2.1.2.1 r, fin_castAdd_zero_eq₂]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def symmetryFoxMatrixAtEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) :
    Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h) := Matrix.of fun r1 r => M1.D (y.φ (M.b r : X.F)) r1

theorem continuous_symmetry_restrict₂_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) :
    Continuous fun v : M.V => (⟨y.φ v, y.bij.mapsTo v.2⟩ : M1.V) :=
  (continuousOn_iff_continuous_domRestrict.mp y.cont).subtype_mk _

theorem foxDerivative_symmetry_eq_mulVec₂_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) :
    ∀ v ∈ M.V, M1.D (y.φ v) = (symmetryFoxMatrixAtEveryPrime M M1 y).mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r) := by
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
    (fun k => (isLocallyConstant_toZModPow_of_isHom₂ hab1 k).comp_continuous (continuous_symmetry_restrict₂_atEveryPrime y))
    (E1 := fun v : M.V => M1.D (y.φ v) r1)
    (E2 := fun v : M.V => (symmetryFoxMatrixAtEveryPrime M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) r1)
    (fun v w => by
      show M1.D (y.φ ((v : X.F) * w)) r1 = _
      rw [y.mul _ v.2 _ w.2, hF1.1 _ (hm v) _ (hm w)]; rfl)
    (fun v w => by
      show (symmetryFoxMatrixAtEveryPrime M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D ((v : X.F) * w) r)) r1 = _
      rw [hF.1 _ v.2 _ w.2, y.hq _ v.2]
      have e : (fun r => psh p (latticeMapMatrix₂ p y.q) ((M.D (v : X.F) + th p (M.ab (v : X.F)) • M.D (w : X.F)) r)) =
          (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) +
            th p (y.q (M.ab (v : X.F))) • fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (w : X.F) r) := by
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← psh_th, psh_eq, map_add, map_mul]
      rw [e, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun k => (hF1.2.2.2.1 k r1).comp_continuous (continuous_symmetry_restrict₂_atEveryPrime y))
    (fun k => by
      obtain ⟨g, hg⟩ := psh_lc (latticeMapMatrix₂ p y.q) k
      have e : (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          ((symmetryFoxMatrixAtEveryPrime M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) r1)) =
          (fun x : Fin M.R → padicIntMvPowerSeries p M.h ⧸ padicSeriesMaximalIdeal p M.h ^ k =>
            ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (symmetryFoxMatrixAtEveryPrime M M1 y r1 r) * g (x r)) ∘
          fun v : M.V => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := by
        funext v
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, hg]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r => hF.2.2.2.1 k r).comp _)
    (fun r => by
      show M1.D (y.φ ((M.b r : M.V) : X.F)) r1 =
        (symmetryFoxMatrixAtEveryPrime M M1 y).mulVec (fun r' => psh p (latticeMapMatrix₂ p y.q) (M.D ((M.b r : M.V) : X.F) r')) r1
      rw [hF.2.1 r, fin_castAdd_zero_eq₂, psh_single, Matrix.mulVec_single_one]; rfl)
    ⟨v, hv⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1)

def symmetryInverse₂AtEveryPrime : X1.F → X.F := Function.invFunOn y.φ M.V

theorem symmetryInverse_mem₂_atEveryPrime {w : X1.F} (hw : w ∈ M1.V) : symmetryInverse₂AtEveryPrime y w ∈ M.V :=
  Function.invFunOn_mem (y.bij.surjOn hw)

theorem apply_symmetryInverse_atEveryPrime {w : X1.F} (hw : w ∈ M1.V) : y.φ (symmetryInverse₂AtEveryPrime y w) = w := y.bij.invOn_invFunOn.2 hw

theorem symmetryInverse_apply_atEveryPrime {v : X.F} (hv : v ∈ M.V) : symmetryInverse₂AtEveryPrime y (y.φ v) = v := y.bij.invOn_invFunOn.1 hv

theorem symmetryInverse_mul₂_atEveryPrime {w w' : X1.F} (hw : w ∈ M1.V) (hw' : w' ∈ M1.V) :
    symmetryInverse₂AtEveryPrime y (w * w') = symmetryInverse₂AtEveryPrime y w * symmetryInverse₂AtEveryPrime y w' := by
  refine y.bij.injOn (symmetryInverse_mem₂_atEveryPrime y (M1.V.mul_mem hw hw')) (M.V.mul_mem (symmetryInverse_mem₂_atEveryPrime y hw) (symmetryInverse_mem₂_atEveryPrime y hw')) ?_
  rw [apply_symmetryInverse_atEveryPrime y (M1.V.mul_mem hw hw'), y.mul _ (symmetryInverse_mem₂_atEveryPrime y hw) _ (symmetryInverse_mem₂_atEveryPrime y hw'), apply_symmetryInverse_atEveryPrime y hw,
    apply_symmetryInverse_atEveryPrime y hw']

theorem continuous_symmetryInverse₂_atEveryPrime : Continuous fun w : M1.V => (⟨symmetryInverse₂AtEveryPrime y w, symmetryInverse_mem₂_atEveryPrime y w.2⟩ : M.V) := by
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.mp (M.V.isClosed_of_isOpen M.ex.1).isCompact
  have hbij : Function.Bijective fun v : M.V => (⟨y.φ v, y.bij.mapsTo v.2⟩ : M1.V) :=
    ⟨fun a b hab => Subtype.ext (y.bij.injOn a.2 b.2 (congrArg Subtype.val hab)),
      fun w => ⟨⟨symmetryInverse₂AtEveryPrime y w, symmetryInverse_mem₂_atEveryPrime y w.2⟩, Subtype.ext (apply_symmetryInverse_atEveryPrime y w.2)⟩⟩
  let H := (continuous_symmetry_restrict₂_atEveryPrime y).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have e : (fun w : M1.V => (⟨symmetryInverse₂AtEveryPrime y w, symmetryInverse_mem₂_atEveryPrime y w.2⟩ : M.V)) = H.symm := by
    funext w
    refine (H.symm_apply_eq.mpr ?_).symm
    exact Subtype.ext (apply_symmetryInverse_atEveryPrime y w.2).symm
  rw [e]; exact H.symm.continuous

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def inverseSymmetryFoxMatrixAtEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) :
    Matrix (Fin M.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h) :=
  Matrix.of fun r r1 => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₂AtEveryPrime y (M1.b r1 : X1.F)) r)

theorem inverseSymmetryFoxMatrix_mulVec_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) :
    ∀ w ∈ M1.V, (inverseSymmetryFoxMatrixAtEveryPrime M M1 y).mulVec (M1.D w) = fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₂AtEveryPrime y w) r) := by
  obtain ⟨hP, hF, -⟩ := hD
  obtain ⟨hP1, hF1, -⟩ := hD1
  have hb1 : IsFreeProPBasis p M1.V M1.R M1.b := M1.ex.2.1
  have hab1 := hP1.2.2.1
  intro w hw
  funext r
  refine crossedMap_ext_of_basis (p := p) (h := M1.h) hb1 (a := fun w : M1.V => M1.ab w)
    (fun v w => abelianCoords_mul hab1 v.2 w.2) (isLocallyConstant_toZModPow_of_isHom₂ hab1)
    (E1 := fun w : M1.V => (inverseSymmetryFoxMatrixAtEveryPrime M M1 y).mulVec (M1.D w) r)
    (E2 := fun w : M1.V => psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₂AtEveryPrime y w) r))
    (fun v w => by
      show (inverseSymmetryFoxMatrixAtEveryPrime M M1 y).mulVec (M1.D ((v : X1.F) * w)) r = _
      rw [hF1.1 _ v.2 _ w.2, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun v w => by
      show psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₂AtEveryPrime y ((v : X1.F) * w)) r) = _
      rw [symmetryInverse_mul₂_atEveryPrime y v.2 w.2, hF.1 _ (symmetryInverse_mem₂_atEveryPrime y v.2) _ (symmetryInverse_mem₂_atEveryPrime y w.2)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, psh_eq, map_add, map_mul]
      rw [← psh_eq (latticeMapMatrix₂ p y.q) (th p (M.ab (symmetryInverse₂AtEveryPrime y v))), psh_th, ← y.hq _ (symmetryInverse_mem₂_atEveryPrime y v.2),
        apply_symmetryInverse_atEveryPrime y v.2])
    (fun k => by
      have e : (fun w : M1.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          ((inverseSymmetryFoxMatrixAtEveryPrime M M1 y).mulVec (M1.D (w : X1.F)) r)) =
          (fun x : Fin M1.R → padicIntMvPowerSeries p M1.h ⧸ padicSeriesMaximalIdeal p M1.h ^ k =>
            ∑ r1, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (inverseSymmetryFoxMatrixAtEveryPrime M M1 y r r1) * x r1) ∘
          fun w : M1.V => fun r1 => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (M1.D (w : X1.F) r1) := by
        funext w
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r1 => hF1.2.2.2.1 k r1).comp _)
    (fun k => by
      obtain ⟨g, hg⟩ := psh_lc (latticeMapMatrix₂ p y.q) k
      have e : (fun w : M1.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          (psh p (latticeMapMatrix₂ p y.q) (M.D (symmetryInverse₂AtEveryPrime y w) r))) =
          g ∘ (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r)) ∘
            fun w : M1.V => (⟨symmetryInverse₂AtEveryPrime y w, symmetryInverse_mem₂_atEveryPrime y w.2⟩ : M.V) := by
        funext w; simp only [Function.comp_apply, hg]
      rw [e]
      exact IsLocallyConstant.comp ((hF.2.2.2.1 k r).comp_continuous (continuous_symmetryInverse₂_atEveryPrime y)) g)
    (fun r1 => by
      show (inverseSymmetryFoxMatrixAtEveryPrime M M1 y).mulVec (M1.D ((M1.b r1 : M1.V) : X1.F)) r = _
      rw [hF1.2.1 r1, fin_castAdd_zero_eq₂, Matrix.mulVec_single_one]; rfl)
    ⟨w, hw⟩

theorem symmetryFoxMatrix_mul_inverse_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) :
    symmetryFoxMatrixAtEveryPrime M M1 y * inverseSymmetryFoxMatrixAtEveryPrime M M1 y = 1 ∧ inverseSymmetryFoxMatrixAtEveryPrime M M1 y * symmetryFoxMatrixAtEveryPrime M M1 y = 1 := by
  constructor
  · refine Matrix.ext fun i j => ?_
    have := congrFun (foxDerivative_symmetry_eq_mulVec₂_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 _ (symmetryInverse_mem₂_atEveryPrime y (M1.b j).2)) i
    rw [apply_symmetryInverse_atEveryPrime y (M1.b j).2, foxDerivative_basis_atEveryPrime M1 act1 c1 up1 U1 hD1 j] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct] at this
    rw [Pi.single_apply] at this
    rw [this]; rfl
  · refine Matrix.ext fun r r' => ?_
    have := congrFun (inverseSymmetryFoxMatrix_mulVec_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 _ (y.bij.mapsTo (M.b r').2)) r
    rw [symmetryInverse_apply_atEveryPrime y (M.b r').2, foxDerivative_basis_atEveryPrime M act c up U hD r'] at this
    have e2 := congrFun (psh_single (p := p) (latticeMapMatrix₂ p y.q) r') r
    rw [e2, Pi.single_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    rfl

theorem sum_symmetryFoxMatrix_mul_th_sub_one_atEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1
    (hD : DataAtEveryPrime p M act c up U) (hD1 : DataAtEveryPrime p M1 act1 c1 up1 U1) (r : Fin M.R) :
    ∑ r1, symmetryFoxMatrixAtEveryPrime M M1 y r1 r * (th p (delAtEveryPrime p M1 r1) - 1) = psh p (latticeMapMatrix₂ p y.q) (th p (delAtEveryPrime p M r) - 1) := by
  have h1 := dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M1 act1 c1 up1 U1 hD1 _ (y.bij.mapsTo (M.b r).2)
  rw [y.hq _ (M.b r).2] at h1
  rw [psh_eq, map_sub, map_one, ← psh_eq, delAtEveryPrime, psh_th, ← h1]
  rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra

end
