import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.Duality

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Clusters₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology
noncomputable section

theorem cl_S {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
    [IsAlgClosed CC] {n R : ℕ} {r : ℝ} (L : Matrix (Fin R) (Fin R) CC) {w : Fin R → Fin R → PowerSeries CC}
    {MW : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} {y : Fin n → CC}
    (hW : isMatrixInExpBasis y r (Matrix.of w).transpose MW) (b : Fin n) (i : Fin R) :
    (fun u => ((L * (coordinateSumMatrix n R : Matrix (Fin R) (Fin n × Fin R) CC)) * MW.map PowerSeries.constantCoeff) u (b, i)) =
      L.mulVec (ev0 (w i)) := by
  rw [← coordinateSumMatrix_mul_constantCoeff_eq_ev0 hW b i, Matrix.mul_assoc]
  rfl

variable (p : ℕ) [Fact p.Prime]

open Classical in
def NearPointRankComparison : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R : ℕ) (β0 : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (x0 : Fin R → CC) (w0 : Fin R → Fin R → PowerSeries CC)
    (L : Matrix (Fin R) (Fin R) CC),
    (∀ a, ‖io a‖ = ‖a‖) → Lin io β0 → (∀ i j, Tate (T i j)) → Split p β0 (T.map (onS io β0)) x0 w0 →
    ∀ μ : ℝ, 0 < μ → ∃ η : ℝ, 0 < η ∧
      ∀ β1 : (Fin h → ℤ_[p]) → CC, Lin io β1 → (∀ i, ‖β1 (Pi.single i 1) - β0 (Pi.single i 1)‖ ≤ η) →
      ∀ (x1 : Fin R → CC) (w1 : Fin R → Fin R → PowerSeries CC), Split p β1 (T.map (onS io β1)) x1 w1 →
      ∀ y : CC, (Finset.univ.filter fun i => IsNearModLattice β0 μ y (x1 i)).card =
          (Finset.univ.filter fun i => IsNearModLattice β0 μ y (x0 i)).card ∧
        Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i, IsNearModLattice β0 μ y (x0 i) ∧ v = L.mulVec (ev0 (w0 i))}) ≤
          Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i, IsNearModLattice β0 μ y (x1 i) ∧ v = L.mulVec (ev0 (w1 i))})

theorem cl_cmp : FunAuxiliaryStatement p → Gen_Cut p → Mult_Cut p → Core_Cut → Rank_Cut → NearPointRankComparison p := by
  intro hFun hGen hMultiplicativeFiniteDegreeProd hCore hRank
  intro CC _ _ _ _ _ io h R β0 T x0 w0 L hio hL0 hTate hSp0 μ hμ
  classical
  obtain ⟨r, hr0, hr, ha, n, ξ, hs0⟩ := (hGen CC io h β0 hio hL0).1 μ⁻¹
  have hrμ : r⁻¹ ≤ μ := inv_le_of_inv_le₀ hμ hr0
  have hn : 0 < n := by obtain ⟨i, -⟩ := hs0.1 0; exact i.pos
  have hI0 := exponentials_independent_of_sys hFun hio hL0 hr ha hs0
  obtain ⟨MT0, hMT0⟩ := exists_isMatrixInExpBasis_of_hol hFun hGen hio hL0 hr hs0 (T.map (onS io β0)) hSp0.1
  obtain ⟨MW0, Obj22, Obj24, mW0, mA10, mA20, hT0, hS0, he0, hW0⟩ :=
    exists_expBasis_eigenvector_matrices hFun hGen hio hL0 hr ha hs0 hSp0 hMT0
  obtain ⟨κ, hκ0, hκ⟩ := finrank_span_columns_le_finrank_span_mul hRank R
    ((L * (coordinateSumMatrix n R : Matrix (Fin R) (Fin n × Fin R) CC)) * MW0.map PowerSeries.constantCoeff)
  obtain ⟨C1, hC1, hbA⟩ := exists_bd_of_entriesConvergeOn mA20
  obtain ⟨C2, hC2, hbW⟩ := exists_bd_of_entriesConvergeOn mW0
  have hC : 0 < max C1 C2 := lt_max_of_lt_left hC1
  obtain ⟨c, hc, hsm, hκc⟩ := exists_pos_mul_mul_div_lt_and_le hC hr hμ hκ0
  have hε : 0 < c * r := mul_pos hc hr
  choose ηM hηM hM' using fun q : Fin R × Fin R =>
    hMultiplicativeFiniteDegreeProd CC io h β0 hio hL0 r n ξ hr ha hs0 (T q.1 q.2) (hTate q.1 q.2) (c * r) hε
  obtain ⟨eM, heM, heM'⟩ := exists_pos_le_of_fintype ηM hηM
  obtain ⟨eS, heS, hSys⟩ := cs_sys hr hs0
  refine ⟨min (min eM eS) (min c μ), by positivity, ?_⟩
  intro β1 hL1 hb x1 w1 hSp1 y
  have hη0 : 0 ≤ min (min eM eS) (min c μ) := by positivity
  have hηc : min (min eM eS) (min c μ) ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hημ : min (min eM eS) (min c μ) ≤ μ := (min_le_right _ _).trans (min_le_right _ _)
  have hd := cs_diff hio hL0 hL1 hη0 hb
  have hs1 := hSys β1 fun a => (hd a).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hI1 := exponentials_independent_of_sys hFun hio hL1 hr ha hs1
  choose m0 m1 hm1 hm2 using fun q : Fin R × Fin R =>
    hM' q β1 hL1 fun i => (hb i).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (heM' q)))
  let N0 : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC) := fun k l => m0 (k.2, l.2) k.1 l.1
  let N1 : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC) := fun k l => m1 (k.2, l.2) k.1 l.1
  have hN0 : isMatrixInExpBasis (fun i => β0 (ξ i)) r (T.map (onS io β0)) N0 :=
    ⟨fun k l => (hm1 (k.2, l.2) k.1 l.1).1, fun u v b => (hm2 (u, v) b).1⟩
  have hN1 : isMatrixInExpBasis (fun i => β1 (ξ i)) r (T.map (onS io β1)) N1 :=
    ⟨fun k l => (hm1 (k.2, l.2) k.1 l.1).2.1, fun u v b => (hm2 (u, v) b).2⟩
  have hN0e : N0 = MT0 := isMatrixInExpBasis_unique hI0 hr.le hN0 hMT0
  obtain ⟨F, hF⟩ := exists_eq_X_smul_of_constantCoeff_eq_zero (N1 - N0) fun k l => by
    show PowerSeries.constantCoeff (m1 (k.2, l.2) k.1 l.1 - m0 (k.2, l.2) k.1 l.1) = 0
    rw [map_sub, (hm1 (k.2, l.2) k.1 l.1).2.2.2, sub_self]
  have hFX : ∀ k l, N1 k l - N0 k l = PowerSeries.X * F k l := fun k l => by
    have := congrFun (congrFun hF k) l
    simpa using this
  have mF : EntriesConvergeOn r F := fun k l =>
    conv_divX hr (by rw [← hFX]; exact conv_sub hr.le (hN1.1 k l) (hN0.1 k l))
  have hbF : ∀ k l, Bd r c (F k l) := fun k l => by
    have := bd_divX hr (by rw [← hFX]; exact (hm1 (k.2, l.2) k.1 l.1).2.2.1)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at this
  obtain ⟨MW1, Obj23, Obj25, mW1, mA11, mA21, hT1, hS1, he1, hW1⟩ :=
    exists_expBasis_eigenvector_matrices hFun hGen hio hL1 hr ha hs1 hSp1 hN1
  have hFe : N1 = MT0 + (PowerSeries.X : PowerSeries CC) • F := by rw [← hN0e, ← hF]; abel
  obtain ⟨hcard, hrank⟩ := rankInequality_post hCore r μ κ (max C1 C2) c hr hrμ hC hc.le hsm hκc (L * coordinateSumMatrix n R) MW0 MW1 Obj22
    Obj24 Obj23 Obj25 MT0 N1 F (fun k => β0 (ξ k.1)) (fun k => β1 (ξ k.1)) (fun l => x0 l.2 + β0 (ξ l.1))
    (fun l => x1 l.2 + β1 (ξ l.1)) hκ mW0 mW1 mA10 mA20 mA11 mA21 mF hT0 hS0 hT1 hS1 hFe he0 he1
    (fun k l => bd_mono (hbA k l) (le_max_left _ _)) (fun k l => bd_mono (hbW k l) (le_max_right _ _)) hbF
    (fun k => (hd _).trans hηc) (Finset.univ.filter fun k : Fin n × Fin R => IsNearModLattice β0 μ y (x0 k.2))
    (Finset.univ.filter fun k : Fin n × Fin R => IsNearModLattice β0 μ y (x1 k.2)) (fun i j hij => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact cs_nr hL0 hημ hd y _ _ _ _ hij)
  have e0 := cc_card (n := n) (fun i => IsNearModLattice β0 μ y (x0 i))
  have e1 := cc_card (n := n) (fun i => IsNearModLattice β0 μ y (x1 i))
  have s0 := cc_set hn (fun i => IsNearModLattice β0 μ y (x0 i)) _ _ (cl_S L hW0)
  have s1 := cc_set hn (fun i => IsNearModLattice β0 μ y (x1 i)) _ _ (cl_S L hW1)
  refine ⟨(Nat.eq_of_mul_eq_mul_left hn (e0.symm.trans (hcard.trans e1))).symm, ?_⟩
  have h0 := congrArg (fun s : Set (Fin R → CC) => Module.finrank CC (Submodule.span CC s)) s0
  have h1 := congrArg (fun s : Set (Fin R → CC) => Module.finrank CC (Submodule.span CC s)) s1
  exact h0.symm.le.trans (hrank.trans h1.le)

theorem nearPointRankComparison_holds : NearPointRankComparison p :=
  have hG := Mult.gen_main p (W71.discFunctionProperties_holds₃ p) (W71.functionsDirectSumDecomposition_holds p)
  cl_cmp p (W71.discFunctionProperties_holds₃ p) hG (Mult.mult_main p (W71.discFunctionProperties_holds₃ p) hG) Core.core_main Core.rank_main

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Clusters₂
