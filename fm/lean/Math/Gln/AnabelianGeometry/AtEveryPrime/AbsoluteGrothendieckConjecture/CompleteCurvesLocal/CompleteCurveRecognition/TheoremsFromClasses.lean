import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_end_atEveryPrime (hS : CurveUniquenessAtEveryPrime p) (hF : FixedElementsStatementAtEveryPrime p) (hL : LevelStatementAtEveryPrime p) (hR : RiemannHurwitzFormulaAtEveryPrime p) (hE : FullTowerIsCurveTowerAtEveryPrime p) :
    CurveOfOpenAndPointsAtEveryPrime p := by
  intro X A hO hP
  obtain ⟨T, hT, hTw⟩ := closedSurfaceTowers_E83_atEveryPrime p X A hO (hS X A hP)
  have hD : T.D = ⊤ := eq_top_iff.2 fun d _ => show _ ∈ T.E from hT ▸ Subgroup.mem_top _
  obtain ⟨N, hN, -, hN2⟩ := hF X A T hTw (show IsOpen (T.D : Set X.F) by rw [hD]; exact isOpen_univ)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  have hVo : IsOpen (V.toSubgroup : Set X.F) := V.isOpen
  have := (closedSurfaceTowers_Gal_atEveryPrime p X A T.toPre0AtEveryPrime ⊤ isOpen_univ).1
  have := (closedSurfaceTowers_Gal_atEveryPrime p X A T.toPre0AtEveryPrime V.toSubgroup hVo).1
  obtain ⟨m, w, Ω, _, _, _, _, θ, Y, hs, hθ, hY, hZ⟩ := hP V.toSubgroup hVo inferInstance
  choose g hg using fun j => ((closedSurfaceTowers_Om_atEveryPrime p X A T V.toSubgroup hVo).1 (w j) (hs.1 j)).1.exists
  have h1 := (hL X A T V.toSubgroup m w Ω θ Y g hVo (hD ▸ le_top) (hN2 _ hVo inferInstance hV) hs hθ hY hg
    fun io => hZ T g io hg).1
  have h2 := hR X A T V.toSubgroup hVo
  rw [h1, hD, top_inf_eq, Subgroup.relIndex_top_right, gVAtEveryPrime] at h2
  have h3 : V.toSubgroup.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen V.toSubgroup hVo
    exact Subgroup.index_ne_zero_of_finite
  have h4 := X.hyp.2.1.1
  refine hE X A T hT ?_
  push_cast [Nat.cast_sub (show 1 ≤ X.g by omega)] at h2
  have h5 : (X.g : ℤ) - 1 = (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 h3 : (V.toSubgroup.index : ℤ) ≠ 0) (by linarith)
  omega

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)}

def as_base_atEveryPrime (h1 : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (h2 : SurfSys p ⊤ g a b) (h3 : CurveSurfaceGroup.Act p ρ1 ρ) (h4 : H2G p ρ1 a b)
    (h5 : OnlyWeightsZeroOne p ρ) : BaseAtEveryPrime p where
  H0 := H0
  F := F
  ρ := ρ
  g := g
  α := a
  β := b
  hyp := ⟨h1, h2, fun σ l l' hl hl' => by
    rw [← h3.2.2.2 σ ⟨_, (h3.2.2.1 σ).1 σ.2⟩ rfl]
    exact h4 _ l l' hl hl'⟩
  w01 := h5

def as_arith_atEveryPrime (h1 : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (h2 : SurfSys p ⊤ g a b) (h3 : CurveSurfaceGroup.Act p ρ1 ρ) (h4 : H2G p ρ1 a b)
    (h5 : OnlyWeightsZeroOne p ρ) : ArithAtEveryPrime (as_base_atEveryPrime h1 h2 h3 h4 h5) where
  G1 := G1
  G1_open := h3.1
  ρ1 := ρ1
  cont := h3.2.1
  mem := h3.2.2.1
  res := h3.2.2.2
  marked := h4
  ht := AbsoluteGrothendieck.PuncturedLineInertia.langFixedVectorBasis_holds p G1 H0 F ρ1 ρ h3 (as_fg h1.2.2.1 h2) h1.2.2.2.2.2

end

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
