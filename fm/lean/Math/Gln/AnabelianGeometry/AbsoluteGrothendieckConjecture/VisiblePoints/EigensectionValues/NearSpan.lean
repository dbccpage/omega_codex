import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.PerturbedBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.PerturbedBlockMatrix

namespace AbsoluteGrothendieck.W80.Span
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eigensection_value_near_span (hFun : FunAuxiliaryStatement p) (hGen : Gen_Cut p) (hMultiplicativeFiniteDegreeProd : Mult_Cut p) (hCore : Core_Cut)
    (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R : ℕ) (β0 : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (x0 : Fin R → CC) (w0 : Fin R → Fin R → PowerSeries CC)
    (hio : ∀ a, ‖io a‖ = ‖a‖) (hL0 : Lin io β0) (hTate : ∀ i j, Tate (T i j))
    (hSp0 : Split p β0 (T.map (onS io β0)) x0 w0) (μ : ℝ) (hμ : 0 < μ) (ε0 : ℝ) (hε0 : 0 < ε0) :
    ∃ η : ℝ, 0 < η ∧
      ∀ β1 : (Fin h → ℤ_[p]) → CC, Lin io β1 → (∀ i, ‖β1 (Pi.single i 1) - β0 (Pi.single i 1)‖ ≤ η) →
      ∀ (x1 : Fin R → CC) (w1 : Fin R → Fin R → PowerSeries CC), Split p β1 (T.map (onS io β1)) x1 w1 →
      ∀ (y : CC) (i : Fin R), IsNearModLattice β0 μ y (x0 i) →
        ∃ v ∈ Submodule.span CC {v : Fin R → CC | ∃ j, IsNearModLattice β0 μ y (x1 j) ∧ v = ev0 (w1 j)},
          ∀ u, ‖v u - ev0 (w0 i) u‖ ≤ ε0 := by
  classical
  obtain ⟨r, hr0, hr, ha, n, ξ, hs0⟩ := (hGen CC io h β0 hio hL0).1 μ⁻¹
  have hrμ : r⁻¹ ≤ μ := inv_le_of_inv_le₀ hμ hr0
  have hn : 0 < n := by obtain ⟨i, -⟩ := hs0.1 0; exact i.pos
  have hI0 := exponentials_independent_of_sys hFun hio hL0 hr ha hs0
  obtain ⟨MT0, hMT0⟩ := exists_isMatrixInExpBasis_of_hol hFun hGen hio hL0 hr hs0 (T.map (onS io β0)) hSp0.1
  obtain ⟨MW0, Obj22, Obj24, mW0, mA10, mA20, hT0, hS0, he0, hW0⟩ :=
    exists_expBasis_eigenvector_matrices hFun hGen hio hL0 hr ha hs0 hSp0 hMT0
  obtain ⟨κ, hκ0, hκ⟩ := block_column_near_span_perturbed
    ((coordinateSumMatrix n R : Matrix (Fin R) (Fin n × Fin R) CC) * MW0.map PowerSeries.constantCoeff) hε0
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
  intro β1 hL1 hb x1 w1 hSp1 y i hi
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
  have hQ := value_property_of_perturbed_basis hCore r μ κ (max C1 C2) c hr hrμ hC hc.le hsm hκc (coordinateSumMatrix n R) MW0 MW1 Obj22
    Obj24 Obj23 Obj25 MT0 N1 F (fun k => β0 (ξ k.1)) (fun k => β1 (ξ k.1)) (fun l => x0 l.2 + β0 (ξ l.1))
    (fun l => x1 l.2 + β1 (ξ l.1)) (Finset.univ.filter fun k : Fin n × Fin R => IsNearModLattice β0 μ y (x0 k.2))
    (Finset.univ.filter fun k : Fin n × Fin R => IsNearModLattice β0 μ y (x1 k.2))
    (fun Z => ∃ v ∈ Submodule.span CC {v : Fin R → CC | ∃ j ∈ (Finset.univ.filter fun k : Fin n × Fin R =>
      IsNearModLattice β0 μ y (x1 k.2)), v = fun u => Z u j}, ∀ u, ‖v u - ((coordinateSumMatrix n R : Matrix (Fin R) (Fin n × Fin R) CC) *
        MW0.map PowerSeries.constantCoeff) u (⟨0, hn⟩, i)‖ ≤ ε0)
    (fun Φ G H a1 a2 a3 => hκ Φ G H a1 a2 _ _ a3 (⟨0, hn⟩, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    mW0 mW1 mA10 mA20 mA11 mA21 mF hT0 hS0 hT1 hS1 hFe he0 he1
    (fun k l => bd_mono (hbA k l) (le_max_left _ _)) (fun k l => bd_mono (hbW k l) (le_max_right _ _)) hbF
    (fun k => (hd _).trans hηc) (fun i j hij => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact cs_nr hL0 hημ hd y _ _ _ _ hij)
  have s1 := cc_set hn (fun i => IsNearModLattice β0 μ y (x1 i)) _ _ (coordinateSumMatrix_mul_constantCoeff_eq_ev0 hW1)
  obtain ⟨v, hv, hv'⟩ := hQ
  refine ⟨v, s1 ▸ hv, fun u => ?_⟩
  rw [← coordinateSumMatrix_mul_constantCoeff_eq_ev0 hW0 ⟨0, hn⟩ i]
  exact hv' u

end
end AbsoluteGrothendieck.W80.Span
