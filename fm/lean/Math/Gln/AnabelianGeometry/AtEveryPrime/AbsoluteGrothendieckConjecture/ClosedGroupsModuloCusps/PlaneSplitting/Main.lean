import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.AllLevels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF DatAtEveryPrime ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg SrcAtEveryPrime)
open AbsoluteGrothendieck.L0 (beta toV)
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting AbsoluteGrothendieck.ConstantClassPlane.Rho

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Up.L0.CtxAtEveryPrime p} {M : Up.L0.ModAtEveryPrime X} {z : Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z)

include s in
theorem constantCoeff_cusp_vector_eq_zero₂_atEveryPrime {g : ℕ} {α β : Fin g → M.V} {y : Fin 1 → M.V} (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β y) (i : Fin M.R) :
    MvPowerSeries.constantCoeff (M.D (y 0) i) = 0 := by
  let φ : M.V →* Multiplicative ℤ_[p] := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd (MvPowerSeries.constantCoeff (M.D v i))) fun a b => by
      rw [← ofAdd_add, Subgroup.coe_mul, s.fox.1 _ a.2 _ b.2]
      simp [constantCoeff_groupElement]
  have := congrArg φ hM.2.2.1
  simp only [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, List.map_ofFn, map_one] at this
  rw [List.prod_eq_one (fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    simp [mul_comm (φ (α j))]), one_mul] at this
  simpa [φ] using this

theorem nondegeneratePlaneFamiliesExist_of_atEveryPrime (hDa : Dat_Cut_atEveryPrime p) (hS : SkewMatrixWedgeFactorization p) (hP : Pole_Cut_atEveryPrime p) (hA : PlaneSmallPolynomialBoundAtEveryPrime p) (hE : HolomorphicEigenvectorExpansion p)
    (hD : Diag_Cut p) (hLn : GaussLineGradedMatrixExistsAtEveryPrime p) : NondegeneratePlaneFamiliesExistAtEveryPrime p := by
  intro X M z s H b hO g α β y cu hM hC hcu hTh hne hγ r hG hd x
  obtain ⟨n, act', N, -, -, -, hI, -, hw, hw0⟩ := hDa X M s.act s.c s.up s.U s.pair s.fox
    ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩ g 1 α β y hM hC
  have hi := linearIndependent_append_form_coords s.ht
  simp only [form_coords_eq_point_coords_atEveryPrime] at hw hi
  have hk : ∀ k : {k : Fin (M.d + 1 + M.e) // Fin.append z.c (0 : Fin M.e → Fin M.h → ℂ_[p]) k ≠ 0},
      ∃ j, k.1 = Fin.castAdd M.e j := by
    rintro ⟨k, hk⟩
    induction k using Fin.addCases with
    | left j => exact ⟨j, rfl⟩
    | right j => simp at hk
  choose u hu using hk
  have e : ∀ i, twoVariableSeriesEquivPlane (restrictToPlaneAtEveryPrime s (zA p (M.D (y 0) i))) = cu i := fun i => by rw [iteratedSeries_oL_eq_onP_atEveryPrime, hcu]; rfl
  refine eigenvector_families_all_levels_of_ne_zero_atEveryPrime (G := s.G) (β := btAtEveryPrime s) hS hP hA hE hD hLn hI (c := Fin.append z.c (0 : Fin M.e → Fin M.h → ℂ_[p]))
    (υ := fun l => s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l))
    (fun e => z.c_ind.ne_zero 0 (by simpa using congrFun e (Fin.castAdd M.e 0))) (fun k => ?_) hw0 ?_
    (fun a => ?_) (fun a => ?_) hγ b.β_low (fun f => ?_) (fun i => twoVariableSeriesEquivPlane.injective ?_) (constantCoeff_cusp_vector_eq_zero₂_atEveryPrime s hM) ?_ hG hd x
  · induction k using Fin.addCases with
    | left j => simpa using hw j
    | right j =>
      obtain ⟨H, a1, a2, -⟩ := hw 0
      exact ⟨H, a1, a2, fun σ _ a => by
        have e : ∀ b, form (0 : Fin M.h → ℂ_[p]) b = 0 := fun b => by simp [form]
        have e' : (σ : MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 := smul_zero _
        rw [Fin.append_right, Pi.zero_apply, e, e, e', mul_zero]⟩
  · convert hi.comp (Sum.elim Subtype.val (Fin.natAdd (M.d + 1))) (Subtype.val_injective.sumElim
      (Fin.natAdd_injective _ _) fun k l hh => by
        have := congrArg Fin.val ((hu k).symm.trans hh)
        have := (u k).2
        simp only [Fin.val_castAdd, Fin.val_natAdd] at *
        omega) using 1
    funext k
    rcases k with k | l
    · simp [hu k, form_coords_eq_point_coords_atEveryPrime]
    · simp
  · show s.β a = _
    simp [SrcAtEveryPrime.β, beta, Fin.sum_univ_add, s.c_eq, form]
  · show s.γ a = _
    simp only [SrcAtEveryPrime.γ, UnconditionalSenOperator.b0_form _ (s.ht.2.2.2.1 _)]
  · exact (congrArg ConstantClassPlane.restrictYZero (iteratedSeries_oL_eq_onP_atEveryPrime s f)).trans (hO.2.2.1 f)
  · have := congrFun hTh i
    rw [map_add, iteratedSeries_Eu, map_sum]
    simp only [map_mul]
    erw [e i]
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun l _ => ?_)) this
    erw [e l, iteratedSeries_oL_eq_onP_atEveryPrime]
    rfl
  · refine fun hz => hne.resolve_left hγ (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz)
    rw [← e, planeCoeff_twoVariableSeriesEquivPlane, Finsupp.single_zero, zero_add]
    rfl

theorem planeSplittingImplication_of_atEveryPrime (hS : SkewMatrixWedgeFactorization p) (hP : Pole_Of_atEveryPrime p) (hA : PlaneSmallPolynomialImplicationAtEveryPrime p) (hD : Diag_Cut p) : PlaneSplittingImplicationAtEveryPrime p :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 => planeSplitting_of_data_line_bound_mid_atEveryPrime h1 h7 h8 (nondegeneratePlaneFamiliesExist_of_atEveryPrime h1 hS (hP h2) (hA h3 h4 h5) h6 hD h7)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
