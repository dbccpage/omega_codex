import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.BasisDerivative

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def symmetryFoxMatrix₂ {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) (y : Sym M M1) :
    Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h) := Matrix.of fun r1 r => M1.D (y.φ (M.b r : X.F)) r1

theorem continuous_symmetry_restrict₃ {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1) :
    Continuous fun v : M.V => (⟨y.φ v, y.bij.mapsTo v.2⟩ : M1.V) :=
  (continuousOn_iff_continuous_domRestrict.mp y.cont).subtype_mk _

theorem psh_lc {h h' : ℕ} (M : Fin h → Fin h' → ℤ_[p]) (k : ℕ) :
    ∃ g : padicIntMvPowerSeries p h ⧸ padicSeriesMaximalIdeal p h ^ k → padicIntMvPowerSeries p h' ⧸ padicSeriesMaximalIdeal p h' ^ k,
      ∀ f, Ideal.Quotient.mk (padicSeriesMaximalIdeal p h' ^ k) (psh p M f) = g (Ideal.Quotient.mk _ f) := by
  have hsub : padicSeriesMaximalIdeal p h ^ k ≤ (padicSeriesMaximalIdeal p h' ^ k).comap (binomialSubstRingHom M) := fun f hf => binomialSubstRingHom_mem_pow _ k hf
  exact ⟨Ideal.quotientMap (padicSeriesMaximalIdeal p h' ^ k) (binomialSubstRingHom M) hsub, fun f => by
    rw [Ideal.quotientMap_mk, psh_eq]⟩

theorem foxDerivation_eq_symmetryFoxMatrix_mulVec {X X1 : Ctx p} (M : Mod X) (M1 : Mod X1) (y : Sym M M1) act c up U act1 c1 up1 U1
    (hD : Data p M act c up U) (hD1 : Data p M1 act1 c1 up1 U1) :
    ∀ v ∈ M.V, M1.D (y.φ v) = (symmetryFoxMatrix₂ M M1 y).mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r) := by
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
    (fun k => (isLocallyConstant_toZModPow_of_isHom₂ hab1 k).comp_continuous (continuous_symmetry_restrict₃ y))
    (E1 := fun v : M.V => M1.D (y.φ v) r1)
    (E2 := fun v : M.V => (symmetryFoxMatrix₂ M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) r1)
    (fun v w => by
      show M1.D (y.φ ((v : X.F) * w)) r1 = _
      rw [y.mul _ v.2 _ w.2, hF1.1 _ (hm v) _ (hm w)]; rfl)
    (fun v w => by
      show (symmetryFoxMatrix₂ M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D ((v : X.F) * w) r)) r1 = _
      rw [hF.1 _ v.2 _ w.2, y.hq _ v.2]
      have e : (fun r => psh p (latticeMapMatrix₂ p y.q) ((M.D (v : X.F) + th p (M.ab (v : X.F)) • M.D (w : X.F)) r)) =
          (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) +
            th p (y.q (M.ab (v : X.F))) • fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (w : X.F) r) := by
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← psh_th, psh_eq, map_add, map_mul]
      rw [e, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun k => (hF1.2.2.2.1 k r1).comp_continuous (continuous_symmetry_restrict₃ y))
    (fun k => by
      obtain ⟨g, hg⟩ := psh_lc (latticeMapMatrix₂ p y.q) k
      have e : (fun v : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k)
          ((symmetryFoxMatrix₂ M M1 y).mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D (v : X.F) r)) r1)) =
          (fun x : Fin M.R → padicIntMvPowerSeries p M.h ⧸ padicSeriesMaximalIdeal p M.h ^ k =>
            ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M1.h ^ k) (symmetryFoxMatrix₂ M M1 y r1 r) * g (x r)) ∘
          fun v : M.V => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := by
        funext v
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, hg]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r => hF.2.2.2.1 k r).comp _)
    (fun r => by
      show M1.D (y.φ ((M.b r : M.V) : X.F)) r1 =
        (symmetryFoxMatrix₂ M M1 y).mulVec (fun r' => psh p (latticeMapMatrix₂ p y.q) (M.D ((M.b r : M.V) : X.F) r')) r1
      rw [hF.2.1 r, fin_castAdd_zero_eq₂, psh_single, Matrix.mulVec_single_one]; rfl)
    ⟨v, hv⟩
