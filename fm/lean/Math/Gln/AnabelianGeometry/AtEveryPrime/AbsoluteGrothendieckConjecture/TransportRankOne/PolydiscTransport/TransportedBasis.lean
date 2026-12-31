import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportedBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportedPair


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1)

def transportedBasis₃AtEveryPrime : Fin M.R → M1.V := fun r => ⟨y.φ (M.b r), y.bij.mapsTo (M.b r).2⟩

theorem symmetry_map_one₂_atEveryPrime : y.φ 1 = 1 := by
  have := y.mul 1 M.V.one_mem 1 M.V.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.mp this.symm)

def symmetryMonoidHomAtEveryPrime : M.V →* M1.V where
  toFun v := ⟨y.φ v, y.bij.mapsTo v.2⟩
  map_one' := Subtype.ext (symmetry_map_one₂_atEveryPrime y)
  map_mul' v w := Subtype.ext (y.mul _ v.2 _ w.2)

theorem symmetryInverse_one₂_atEveryPrime : symmetryInverse₃AtEveryPrime y 1 = 1 := by
  rw [← symmetry_map_one₂_atEveryPrime y, symmetryInverse_apply_symmetry₂_atEveryPrime y M.V.one_mem]

def symmetryInverseMonoidHomAtEveryPrime : M1.V →* M.V where
  toFun w := ⟨symmetryInverse₃AtEveryPrime y w, symmetryInverse_mem₃_atEveryPrime y w.2⟩
  map_one' := Subtype.ext (symmetryInverse_one₂_atEveryPrime y)
  map_mul' v w := Subtype.ext (symmetryInverse_mul₃_atEveryPrime y v.2 w.2)

theorem isFreeProPBasis_transportedBasis₃_atEveryPrime : IsFreeProPBasis p M1.V M.R (transportedBasis₃AtEveryPrime y) := by
  intro P _ _ hPg a
  obtain ⟨g, ⟨hgl, hgb⟩, hgu⟩ := M.ex.2.1 P hPg a
  refine ⟨g.comp (symmetryInverseMonoidHomAtEveryPrime y), ⟨hgl.comp_continuous (continuous_symmetryInverse₃_atEveryPrime y), fun i => ?_⟩, ?_⟩
  · show g ⟨symmetryInverse₃AtEveryPrime y (y.φ (M.b i)), _⟩ = a i
    rw [← hgb i]; congr 1; exact Subtype.ext (symmetryInverse_apply_symmetry₂_atEveryPrime y (M.b i).2)
  · rintro f ⟨hfl, hfb⟩
    have e := hgu (f.comp (symmetryMonoidHomAtEveryPrime y)) ⟨hfl.comp_continuous (continuous_symmetry_restrict₃_atEveryPrime y), fun i => hfb i⟩
    ext w
    show f w = g ⟨symmetryInverse₃AtEveryPrime y w, _⟩
    rw [← e]
    show f w = f ⟨y.φ (symmetryInverse₃AtEveryPrime y w), _⟩
    congr 1; exact Subtype.ext (symmetry_apply_symmetryInverse₂_atEveryPrime y w.2).symm
variable (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

theorem exists_galoisData_transportedBasis_atEveryPrime (hP : Pair p X.ρ M.V act M.ab) (hP1 : Pair p X1.ρ M1.V act1 M1.ab) :
    ∃ (D : X1.F → Fin (M.R + 0) → padicIntMvPowerSeries p M.h)
      (U : padicInertiaSubgroup p → Matrix (Fin (M.R + 0)) (Fin (M.R + 0)) (padicIntMvPowerSeries p M.h)),
      IsFoxDerivationMatrix p X1.ρ M1.V M1.V (conjugatedAction₃AtEveryPrime y act act1) (transportedLatticeMap₃AtEveryPrime y) (transportedBasis₃AtEveryPrime y) Fin.elim0 D U ∧
        galoisOpenActionCocycleData p M.h (M.R + 0) (conjugatedAction₃AtEveryPrime y act act1) (conjugatedAction₃AtEveryPrime y act act1).G U :=
  X1.good M1.V M1.V M1.ex.1 M.R 0 (transportedBasis₃AtEveryPrime y) Fin.elim0
    ⟨le_rfl, isFreeProPBasis_transportedBasis₃_atEveryPrime y, fun k => k.elim0, fun _ hy hny => (hny hy).elim⟩ M.h (conjugatedAction₃AtEveryPrime y act act1) (transportedLatticeMap₃AtEveryPrime y)
    (pair_conjugatedAction₂_atEveryPrime y act act1 hP hP1) (conjugatedAction_preserves_subgroup₂_atEveryPrime y act act1 hP)

end
