import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.NearCuspidalPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TwoScaleZeros.TwoScales
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspidalPlacesStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.LargerGroup


namespace AbsoluteGrothendieck.W82.NearCuspidalPlace
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_nonzero_form_vanishing_at_cusp_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (h : InAtEveryPrime p) (hwa : WeightOneFormsAlgebraicAtCuspsAtEveryPrime p) (T : PreAtEveryPrime A) {N : Subgroup X.F}
    (hN : IsOpen (N : Set X.F)) (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime N) {y : X.F} (hy : y ∈ N) (hc : y ∈ Cusp X.x) :
    ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A N, ∃ g, T.IsFormOfHomomorphism N w g ∧ g ≠ 0 ∧ w y = 0 := by
  obtain ⟨g1, ⟨w1, a1, a2⟩, g2, ⟨w2, b1, b2⟩, hli⟩ := h2
  obtain ⟨c1, e1⟩ := hwa X A N hN w1 a1 y hy hc
  obtain ⟨c2, e2⟩ := hwa X A N hN w2 b1 y hy hc
  by_cases h0 : c1 = 0
  · exact ⟨w1, a1, g1, a2, by simpa using hli.ne_zero 0, by rw [e1, h0, map_zero]⟩
  obtain ⟨d1, d2⟩ := characterDifferential_add_smul_atEveryPrime h.h.gal h.h.om T hN b1 a1 b2 a2 (-(c2 / c1))
  refine ⟨_, d1, _, d2, fun e => one_ne_zero (LinearIndependent.pair_iff.mp hli (-(c2 / c1)) 1 ?_).2, ?_⟩
  · rw [one_smul, Algebra.smul_def, add_comm, e]
  · have : algebraMap (Qb p) ℂ_[p] c1 ≠ 0 := (map_ne_zero _).mpr h0
    simp only [e1, e2, map_neg, map_div₀]
    field_simp
    ring

theorem cuspidalPlaceLimitOfZeros_of_statements_atEveryPrime (h : InAtEveryPrime p) (hwa : WeightOneFormsAlgebraicAtCuspsAtEveryPrime p) (hls : LimitClassHasPlaceCocycleAtEveryPrime p) (hno : NormStatementAtEveryPrime p) :
    CuspidalPlaceLimitOfZerosAtEveryPrime p := by
  classical
  intro X A c0 c t N hn hat hI hN
  obtain ⟨N0, hN0, a1⟩ := BranchPointDeduction.classesOverCappedCusp_of_hypotheses_atEveryPrime h X A c0 c t hat hI
  obtain ⟨y, M, z, hY, hz, -, hfac, ⟨α, H, hα, hm⟩, -⟩ := a1 (N ⊓ N0) (hN.inter hN0) inf_le_right
  obtain ⟨M', z', s, hk, hf, hz', -⟩ := h.h.stepEx X A M z hz 0
  have hV := Cm.step_V_eq_of_depth_zero_atEveryPrime s hk
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨μ0, C, h0, hF0⟩ := Cm.cm_fine_atEveryPrime h.h.step s
  have hF := fun μ a b => (hF0 μ a b).filter_mono hU
  obtain ⟨y1, hy1⟩ := Eventually.choice (β := z'.G.CC) ((hF μ0 h0 le_rfl).mono fun N b =>
    Cm.cm_child_atEveryPrime h.h.cl (s.scale N) b (κ := linAtEveryPrime z α) (by unfold PtAtEveryPrime.Cl; omega))
  have hMN : M.V ≤ N := hY.2.1.trans inf_le_left
  refine ⟨M', _, z'.G, fun i => - (s.pt i).eta (y1 i), hf, (Cm.cm_le_atEveryPrime s).trans hMN, fun T h2 O hP => ?_⟩
  obtain ⟨g, hg⟩ := Cm.exists_omZ_of_alg₂_atEveryPrime h T z' hz'
  have hw := (h.span X A M' z' hz').1
  obtain ⟨hy, hyc⟩ := Cm.cm_y_ne_atEveryPrime h hY
  have hyV : y ∈ M'.V := hV ▸ hY.2.2.2.1
  have hyI : y ∈ Cyc (t * X.x c * t⁻¹) := (hY.2.2.1 ▸ self_cyc y : y ∈ Cyc (t * X.x c * t⁻¹) ⊓ (N ⊓ N0)).1
  have hfm : ∀ j, ∀ v ∈ M'.V, fmAtEveryPrime z' (s.ι j) v = fmAtEveryPrime z j v := fun j v hv => by
    simp only [fmAtEveryPrime]; rw [s.hc, ← s.hπ v hv]
  have hne : ∃ j, g (s.ι j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, b1, g1, b2, b3, b4⟩ := exists_nonzero_form_vanishing_at_cusp_atEveryPrime h hwa T hN h2 (hMN hY.2.2.2.1) hyc
    obtain ⟨b, hb⟩ := (h.span X A M z hz).2 w (characterDifferential_restrict_atEveryPrime h.h.gal h.h.om T hN b1 b2 M.ex.1 hMN).1
      (Or.inr (hfac w (characterDifferential_restrict_atEveryPrime h.h.gal h.h.om T hN b1 b2 hY.1 inf_le_left).1 b4))
    obtain ⟨hwV, hgV⟩ := characterDifferential_restrict_atEveryPrime h.h.gal h.h.om T hN b1 b2 M'.ex.1 ((Cm.cm_le_atEveryPrime s).trans hMN)
    have h5 := (characterDifferential_sum_atEveryPrime h.h.gal h.h.om T M'.ex.1 (fun j => hw (s.ι j)) (fun j => hg (s.ι j)) b Finset.univ).2
    have h6 := characterDifferential_unique_atEveryPrime h.h.gal h.h.om T M'.ex.1 hwV hgV (characterDifferential_congr_atEveryPrime _ h5 fun u hu => by
      rw [hb u (Cm.cm_le_atEveryPrime s hu)]
      exact Finset.sum_congr rfl fun j _ => by rw [s.hc, ← s.hπ _ hu])
    exact b3 (h6.trans (Finset.sum_eq_zero fun j _ => by rw [hcon, mul_zero]))
  obtain ⟨l, hl⟩ : ∃ l, form (z'.c l) (M'.ab y) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy (h.perf X A M' hn hf y hyV hyc (Cm.cm_beta_inj_atEveryPrime h.h.cl z' (by simp [PtAtEveryPrime.β, hcon])))
  have hsh : Shr (hyperfilter ℕ) (Finset.univ.map s.ι : Finset _) (Cm.cm_ex (Set.range s.ι)) :=
    fun j => ⟨fun e N => if_pos (by simpa using e), fun e => by
      simp only [Cm.cm_ex, if_neg (show j ∉ Set.range s.ι by simpa using e)]; exact hU⟩
  obtain ⟨j0, hj0⟩ := hne
  obtain ⟨io, b1, b2, b3⟩ := N2.n2_one_atEveryPrime h (Set.range s.ι) (Finset.univ.map s.ι : Finset _) (by simp) X A T M'.V z'.G g O M'.ex.1
    (fun j => characterDifferential_mem_atEveryPrime h.h.gal h.h.om T M'.ex.1 (hw j) (hg j))
    ⟨_, Finset.mem_map_of_mem s.ι (Finset.mem_univ j0), hj0⟩ ⟨l, fun j hj => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
      refine hP M'.V M'.ex.1 y ⟨hyI, hyV⟩ _ (hw _) _ (hw l) _ _ (hg _) (hg l) ((hfm i y hyV).trans ?_) hl
      simp [fmAtEveryPrime, hY.2.2.2.2, form]⟩
  obtain ⟨B, U, hd⟩ := Cm.cm_dat_ex_atEveryPrime h T hz' hg fun e => hj0 (congrFun e _)
  obtain ⟨x, hx⟩ := Eventually.choice (β := z'.G.CC) (b3.mono fun N c =>
    Cm.exists_isZeroWithClass_scaled₂_atEveryPrime h (BranchPointDeduction.pointClassEigensectionValues_of_hypotheses_atEveryPrime h) T hd (s.pt N) _ (Cm.cm_scale_c_atEveryPrime z' _ N) (io N) (b1 N) c)
  obtain ⟨q, hq⟩ := Eventually.choice (β := z'.G.De → X.F) hx
  obtain ⟨κ, -, k2, k3⟩ := Cm.exists_limit_class_eventually_clu_atEveryPrime h.h.cl s h0 (hyperfilter ℕ) id hF x (hq.mono fun N a => a.2.1)
  have := Subgroup.quotient_finite_of_isOpen (H ⊓ U) (hα.1.inter hd.2.2.2.1.1)
  have k4 : κ = linAtEveryPrime z α := s.φ.injective (((hls X A T M' z' s.pt _ _ _ g B U io x q (s.φ κ) O
      (Function.extend s.ι α 0) hd (Cm.cm_scale_c_atEveryPrime z' _ · ·) hsh b2 k2 hq).2 (H ⊓ U)
      Subgroup.finiteIndex_of_finite_quotient fun u hu f d1 d2 d3 j hj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
        let σ : X.H0 := ⟨u, hd.2.2.2.2.1.2.1 hu.2⟩
        have e1 := hno X A c t T O hn hP f d3 y hyI
        rw [W77.cjAtEveryPrime, A.res σ _ d2] at e1
        rw [s.ι.injective.extend_apply]
        refine (hfm i _ d1).trans (hα.2 σ hu.1 _ (hV ▸ d1) ?_ i)
        rw [hY.2.2.1]
        exact ⟨e1, hY.2.1 (Cm.cm_le_atEveryPrime s (M'.V.mul_mem (M'.V.mul_mem d1 ((hd.2.2.2.2.1.2.2.1 σ hu.2 y).mpr hyV))
          (M'.V.inv_mem d1)))⟩).trans (by
      rw [Finset.sum_map, linAtEveryPrime, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [s.ι.injective.extend_apply, map_mul, s.φ_θ, s.mapCompEmbedding]))
  refine ⟨io, q, ?_, b2⟩
  filter_upwards [hq, k3, hy1, hF μ0 h0 le_rfl] with i a1 a2 a3 a4
  have e := (Cm.cm_one_atEveryPrime h.h.cl (s.scale i) hk a4 hm a3.1 a1.2.1 a3.2 (k4 ▸ a2)).1
  exact ⟨a1.2.2.1, neg_eq_iff_eq_neg.mp (a1.2.2.2.1.symm.trans (Cm.cm_m_atEveryPrime h.h.cl (s.pt i) e).2.symm)⟩

end

end AbsoluteGrothendieck.W82.NearCuspidalPlace
