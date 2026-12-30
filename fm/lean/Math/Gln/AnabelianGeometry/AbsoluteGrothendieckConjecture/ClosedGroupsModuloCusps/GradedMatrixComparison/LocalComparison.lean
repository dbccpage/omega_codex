import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.ContinuousSeriesFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R n : ℕ}

theorem cm_S {r : ℝ} (L : Matrix (Fin R) (Fin R) CC) {w : Fin R → Fin R → PowerSeries CC}
    {MW : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} {y : Fin n → CC}
    (hW : isMatrixInExpBasis y r (Matrix.of w).transpose MW) (b : Fin n) (i : Fin R) :
    (fun u => ((L * (coordinateSumMatrix n R : Matrix (Fin R) (Fin n × Fin R) CC)) * MW.map PowerSeries.constantCoeff) u (b, i)) =
      L.mulVec (ev0 (w i)) := by
  rw [← coordinateSumMatrix_mul_constantCoeff_eq_ev0 hW b i, Matrix.mul_assoc]
  rfl

open Classical in
theorem cm_near (hFun : FunAuxiliaryStatement p) (hGen : W72.Gen_Cut p) (hCore : Core_Cut) (hRank : Rank_Cut)
    {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {U : Type} {l : Filter U} {t0 : U}
    {β : U → (Fin h → ℤ_[p]) → CC} (hL : ∀ t, Lin io (β t)) {r μ : ℝ} (hr : 0 < r) (ha : ∃ a : CC, ‖a‖ = r)
    (hμ : 0 < μ) (hrμ : r⁻¹ ≤ μ) {ξ : Fin n → Fin h → ℤ_[p]} (hs : ∀ t, Sys (β t) r ξ)
    (hβ : ∀ η : ℝ, 0 < η → ∀ᶠ t in l, ∀ a, ‖β t a - β t0 a‖ ≤ η)
    {T : U → Matrix (Fin R) (Fin R) (PowerSeries CC)}
    (hT : ∀ i j, (fun t => T t i j) ∈ cmT (fun t i => β t (ξ i)) (cmW l t0 hr))
    {x0 : Fin R → CC} {w0 : Fin R → Fin R → PowerSeries CC} (L : Matrix (Fin R) (Fin R) CC)
    (hSp0 : Split p (β t0) (T t0) x0 w0) :
    ∀ᶠ t in l, ∀ (x1 : Fin R → CC) (w1 : Fin R → Fin R → PowerSeries CC), Split p (β t) (T t) x1 w1 →
      ∀ y : CC, (Finset.univ.filter fun i => IsNearModLattice (β t0) μ y (x1 i)).card =
          (Finset.univ.filter fun i => IsNearModLattice (β t0) μ y (x0 i)).card ∧
        Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i, IsNearModLattice (β t0) μ y (x0 i) ∧ v = L.mulVec (ev0 (w0 i))}) ≤
          Module.finrank CC
            (Submodule.span CC {v : Fin R → CC | ∃ i, IsNearModLattice (β t0) μ y (x1 i) ∧ v = L.mulVec (ev0 (w1 i))}) := by
  have hn : 0 < n := by obtain ⟨i, -⟩ := (hs t0).1 0; exact i.pos
  choose m hm1 hm2 using hT
  let N : U → Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC) := fun t k q => m k.2 q.2 k.1 q.1 t
  have hN : ∀ t, isMatrixInExpBasis (fun i => β t (ξ i)) r (T t) (N t) := fun t =>
    ⟨fun k q => (hm1 k.2 q.2 k.1 q.1).1.1 t, fun u v b => hm2 u v t b⟩
  obtain ⟨MW0, Obj22, Obj24, mW0, mA10, mA20, hT0, hS0, he0, hW0⟩ :=
    exists_expBasis_eigenvector_matrices hFun hGen hio (hL t0) hr ha (hs t0) hSp0 (hN t0)
  obtain ⟨κ, hκ0, hκ⟩ := finrank_span_columns_le_finrank_span_mul hRank R
    ((L * (coordinateSumMatrix n R : Matrix (Fin R) (Fin n × Fin R) CC)) * MW0.map PowerSeries.constantCoeff)
  obtain ⟨C1, hC1, hbA⟩ := exists_bd_of_entriesConvergeOn mA20
  obtain ⟨C2, hC2, hbW⟩ := exists_bd_of_entriesConvergeOn mW0
  have hC : 0 < max C1 C2 := lt_max_of_lt_left hC1
  obtain ⟨c, hc, hsm, hκc⟩ := exists_pos_mul_mul_div_lt_and_le hC hr hμ hκ0
  have hε : 0 < c * r := mul_pos hc hr
  have ev : ∀ᶠ t in l, ∀ k q, Bd r (c * r) (N t k q - N t0 k q) ∧
      PowerSeries.constantCoeff (N t k q) = PowerSeries.constantCoeff (N t0 k q) :=
    eventually_all.2 fun k => eventually_all.2 fun q =>
      ((hm1 k.2 q.2 k.1 q.1).1.2 _ hε).and (hm1 k.2 q.2 k.1 q.1).2
  filter_upwards [ev, hβ (min c μ) (by positivity)] with t hev hd x1 w1 hSp1 y
  obtain ⟨F, hF⟩ := exists_eq_X_smul_of_constantCoeff_eq_zero (N t - N t0) fun k q => by
    rw [Matrix.sub_apply, map_sub, (hev k q).2, sub_self]
  have hFX : ∀ k q, N t k q - N t0 k q = PowerSeries.X * F k q := fun k q => by
    have := congrFun (congrFun hF k) q
    simpa using this
  have mF : EntriesConvergeOn r F := fun k q =>
    conv_divX hr (by rw [← hFX]; exact conv_sub hr.le ((hN t).1 k q) ((hN t0).1 k q))
  have hbF : ∀ k q, Bd r c (F k q) := fun k q => by
    have := bd_divX hr (by rw [← hFX]; exact (hev k q).1)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at this
  obtain ⟨MW1, Obj23, Obj25, mW1, mA11, mA21, hT1, hS1, he1, hW1⟩ :=
    exists_expBasis_eigenvector_matrices hFun hGen hio (hL t) hr ha (hs t) hSp1 (hN t)
  have hFe : N t = N t0 + (PowerSeries.X : PowerSeries CC) • F := by rw [← hF]; abel
  obtain ⟨hcard, hrank⟩ := rankInequality_post hCore r μ κ (max C1 C2) c hr hrμ hC hc.le hsm hκc (L * coordinateSumMatrix n R) MW0 MW1 Obj22
    Obj24 Obj23 Obj25 (N t0) (N t) F (fun k => β t0 (ξ k.1)) (fun k => β t (ξ k.1)) (fun q => x0 q.2 + β t0 (ξ q.1))
    (fun q => x1 q.2 + β t (ξ q.1)) hκ mW0 mW1 mA10 mA20 mA11 mA21 mF hT0 hS0 hT1 hS1 hFe he0 he1
    (fun k q => bd_mono (hbA k q) (le_max_left _ _)) (fun k q => bd_mono (hbW k q) (le_max_right _ _)) hbF
    (fun k => (hd _).trans (min_le_left _ _)) (Finset.univ.filter fun k : Fin n × Fin R => IsNearModLattice (β t0) μ y (x0 k.2))
    (Finset.univ.filter fun k : Fin n × Fin R => IsNearModLattice (β t0) μ y (x1 k.2)) (fun i j hij => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact cs_nr (hL t0) (min_le_right _ _) hd y _ _ _ _ hij)
  have e0 := cc_card (n := n) (fun i => IsNearModLattice (β t0) μ y (x0 i))
  have e1 := cc_card (n := n) (fun i => IsNearModLattice (β t0) μ y (x1 i))
  have s0 := cc_set hn (fun i => IsNearModLattice (β t0) μ y (x0 i)) _ _ (cm_S L hW0)
  have s1 := cc_set hn (fun i => IsNearModLattice (β t0) μ y (x1 i)) _ _ (cm_S L hW1)
  refine ⟨(Nat.eq_of_mul_eq_mul_left hn (e0.symm.trans (hcard.trans e1))).symm, ?_⟩
  have h0 := congrArg (fun s : Set (Fin R → CC) => Module.finrank CC (Submodule.span CC s)) s0
  have h1 := congrArg (fun s : Set (Fin R → CC) => Module.finrank CC (Submodule.span CC s)) s1
  exact h0.symm.le.trans (hrank.trans h1.le)

theorem restriction_mem_normalFormFamilies (hFun : FunAuxiliaryStatement p) (hGen : W72.Gen_Cut p) (hMultiplicativeFiniteDegreeProd : Mult_Cut p)
    {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {U : Type} {l : Filter U} {t0 : U}
    {β : U → (Fin h → ℤ_[p]) → CC} (hL : ∀ t, Lin io (β t)) {r : ℝ} (hr : 0 < r) (ha : ∃ a : CC, ‖a‖ = r)
    {ξ : Fin n → Fin h → ℤ_[p]} (hs : ∀ t, Sys (β t) r ξ)
    (hβ : ∀ η : ℝ, 0 < η → ∀ᶠ t in l, ∀ a, ‖β t a - β t0 a‖ ≤ η) {f : padicComplexPowerSeries p h} (hf : Tate f) :
    (fun t => onS io (β t) f) ∈ cmT (fun t i => β t (ξ i)) (cmW l t0 hr) := by
  have hI := fun t => exponentials_independent_of_sys hFun hio (hL t) hr ha (hs t)
  choose g g1 g2 using fun t b => (hGen CC io h (β t) hio (hL t)).2 r n ξ hr (hs t) _
    ((hFun CC io h (β t) hio (hL t)).1 r hr _ _
      (((hFun CC io h (β t) hio (hL t)).2.2.2.2.2.2.2.2.2 f hf).1 r hr) (coordinateSum_holR_es (ξ b))).2.1
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ a b, Bd r ε (g t b a - g t0 b a) ∧
      PowerSeries.constantCoeff (g t b a) = PowerSeries.constantCoeff (g t0 b a) := fun ε hε => by
    obtain ⟨η, hη, H⟩ := hMultiplicativeFiniteDegreeProd CC io h (β t0) hio (hL t0) r n ξ hr ha (hs t0) f hf ε hε
    filter_upwards [hβ η hη] with t ht a b
    obtain ⟨m0, m1, k1, k2⟩ := H (β t) (hL t) fun i => ht _
    have e0 := congrFun (eq_of_sum_es_mul_eq (hI t0) hr.le (g1 t0 b) (fun a => (k1 a b).1) ((g2 t0 b).symm.trans (k2 b).1)) a
    have e1 := congrFun (eq_of_sum_es_mul_eq (hI t) hr.le (g1 t b) (fun a => (k1 a b).2.1) ((g2 t b).symm.trans (k2 b).2)) a
    rw [e0, e1]
    exact (k1 a b).2.2
  exact ⟨fun a b t => g t b a, fun a b => ⟨⟨fun t => g1 t b a, fun ε hε => (key ε hε).mono fun t ht => (ht a b).1⟩,
    (key 1 one_pos).mono fun t ht => (ht a b).2⟩, g2⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
