import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.ExponentialIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Completeness

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open Filter Topology AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem c1_prod_single (r : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (n : ℕ) :
    ∏ j, r j ^ (Finsupp.single i n) j = r i ^ n := by
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp

theorem polydiscBound_inVariable_iff (r : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (f : PowerSeries CC) (K : ℝ) :
    HasGaussNormLe r (inV i f) K ↔ BoundedOnClosedDisc (r i) f K := by
  have e : ∀ n, ‖MvPowerSeries.coeff (Finsupp.single i n) (inV i f : PS m CC)‖ * ∏ j, r j ^ (Finsupp.single i n) j =
      ‖PowerSeries.coeff n f‖ * r i ^ n := fun n => by
    rw [coeff_inVariable₂, c1_prod_single]; simp
  have e0 : ∀ I, I ∉ Set.range (Finsupp.single i) → MvPowerSeries.coeff I (inV i f : PS m CC) = 0 := fun I hI => by
    rw [coeff_inVariable₂, if_neg fun h => hI ⟨_, h.symm⟩]
  refine and_congr ?_ ⟨fun h n => e n ▸ h _, fun h I => ?_⟩
  · unfold MvPowerSeries.IsRestricted
    simp only [Finsupp.prod_pow, ← Nat.cofinite_eq_atTop, ← e]
    refine ⟨fun h => h.comp (Finsupp.single_injective i).tendsto_cofinite, fun h => ?_⟩
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    rw [eventually_cofinite]
    refine ((eventually_cofinite.1 (h ε hε)).image (Finsupp.single i)).subset fun I hI => ?_
    by_cases hr : I ∈ Set.range (Finsupp.single i)
    · obtain ⟨n, rfl⟩ := hr
      exact ⟨n, hI, rfl⟩
    · exact absurd (by simpa [e0 I hr] using hε) hI
  · by_cases hr : I ∈ Set.range (Finsupp.single i)
    · obtain ⟨n, rfl⟩ := hr
      rw [e]; exact h n
    · rw [e0 I hr, norm_zero, zero_mul]; exact c1_bd_nn h

def substCoordinateAlgHom (i : Fin (m + 1)) : PowerSeries CC →ₐ[CC] PS m CC := PowerSeries.substAlgHom (PowerSeries.HasSubst.X i)

theorem substCoordinateAlgHom_eq_inVariable (i : Fin (m + 1)) (f : PowerSeries CC) : substCoordinateAlgHom i f = inV i f := by
  rw [substCoordinateAlgHom, PowerSeries.coe_substAlgHom, inV]

theorem c1_hasSum {a : Fin (m + 1) → PS m CC} (ha : MvPowerSeries.HasSubst a) (f : PS m CC)
    (I : Fin (m + 1) →₀ ℕ) : HasSum (fun d : Fin (m + 1) →₀ ℕ => MvPowerSeries.coeff I
      (MvPowerSeries.C (MvPowerSeries.coeff d f) * ∏ i, a i ^ d i)) (MvPowerSeries.coeff I (MvPowerSeries.subst a f)) := by
  have e := MvPowerSeries.coeff_subst ha f I
  have hf := MvPowerSeries.coeff_subst_finite ha f I
  simp only [smul_eq_mul, Finsupp.prod_pow] at e hf
  simp only [MvPowerSeries.coeff_C_mul]
  rw [e, finsum_eq_sum _ hf]
  exact hasSum_sum_of_ne_finset_zero fun d hd => by simpa [← or_iff_not_imp_left] using hd

theorem c1_ex_single [CharZero CC] (i : Fin (m + 1)) (c : CC) : (ex (Pi.single i c) : PS m CC) = inV i (es c) := by
  ext I
  rw [coeff_inVariable₂, OpenSubgroupModule.GaussPointLeaf.coeff_expSeries]
  split_ifs with h
  · rw [Finset.prod_eq_single i (fun j _ hj => by rw [h]; simp [hj]) (by simp), coeff_expSeries_eq_pow_div_factorial₃]; simp
  · obtain ⟨j, hj⟩ := DFunLike.ne_iff.1 h
    have hji : j ≠ i := by rintro rfl; simp at hj
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have : I j ≠ 0 := by simpa [hji] using hj
    simp [hji, this]

theorem c1_ex_prod [CharZero CC] (y : Fin (m + 1) → CC) : (ex y : PS m CC) = ∏ i, inV i (es (y i)) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [OpenSubgroupModule.GaussPointLeaf.expSeries_sum]
  exact Finset.prod_congr rfl fun i _ => c1_ex_single i _

variable [IsUltrametricDist CC] {r ρ : Fin (m + 1) → ℝ}

theorem c1_Le_prod (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → PS m CC) (K : ι → ℝ)
    (h : ∀ i ∈ s, HasGaussNormLe r (F i) (K i)) : HasGaussNormLe r (∏ i ∈ s, F i) (∏ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussLe_one₂ r
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact gaussLe_mul hr (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem c1_Le_pow (hr : ∀ i, 0 ≤ r i) {f : PS m CC} {K : ℝ} (h : HasGaussNormLe r f K) (n : ℕ) : HasGaussNormLe r (f ^ n) (K ^ n) := by
  simpa using c1_Le_prod hr (Finset.range n) (fun _ => f) (fun _ => K) fun _ _ => h

variable [CompleteSpace CC] [CharZero CC]

theorem polydiscBound_subst_coordinates (hρ : ∀ i, 0 < ρ i) {l : Fin (m + 1) → PowerSeries CC}
    (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (hl : ∀ i, BoundedOnClosedDisc (ρ i) (l i) (r i)) {f : PS m CC} {K : ℝ}
    (hK : 0 ≤ K) (hf : HasGaussNormLe r f K) : HasGaussNormLe ρ (sb l f) K := by
  have hn := fun i => (hρ i).le
  obtain ⟨G, hG, hs⟩ := exists_gaussLe_hasSum_coeff hρ
    (fun d : Fin (m + 1) →₀ ℕ => MvPowerSeries.C (MvPowerSeries.coeff d f) * ∏ i, nuZ l i ^ d i) _
    (fun d => gaussLe_mul hn (gaussLe_C _) (c1_Le_prod hn _ _ _ fun i _ =>
      c1_Le_pow hn ((polydiscBound_inVariable_iff ρ i _ _).2 (hl i)) (d i)))
    (by simpa [MvPowerSeries.IsRestricted, Finsupp.prod_pow] using hf.1) hK hf.2
  rwa [show sb l f = G from MvPowerSeries.ext fun I => (c1_hasSum (nu_hasSubst h0) f I).unique (hs I)]

variable {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}

omit [CompleteSpace CC] in
theorem holomorphicBound_prod (hL : Lin io β) (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → PS m CC) (K : ι → ℝ)
    (h : ∀ i ∈ s, HLe β r (F i) (K i)) : HLe β r (∏ i ∈ s, F i) (∏ i ∈ s, K i) := by
  classical
  have ha := beta_add_of_lin io fun i => (hL.2 i).2
  induction s using Finset.induction_on with
  | empty => simpa using HLe_of_Le (additiveForm_apply_zero ha) (gaussLe_one₂ r)
  | insert a s hs ih =>
    rw [Finset.prod_insert hs, Finset.prod_insert hs]
    exact HLe_mul hr ha (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace CC] in
theorem holomorphicBound_inVariable (hL : Lin io β) (hr : ∀ i, 0 ≤ r i) (i : Fin (m + 1)) {f : PowerSeries CC} {K : ℝ}
    (hf : oneVariableExpSumBound (fun _ => β i) (r i) f K) : HLe β r (inV i f) K := by
  obtain ⟨T, g, rfl, hg⟩ := oneVariableExpSumBound_decomposition hf
  rw [← substCoordinateAlgHom_eq_inVariable, map_sum]
  refine HLe_sum_le hr _ _ fun a ha => ?_
  have := HLe_ex (β := β) (Pi.single i (a 0)) ((polydiscBound_inVariable_iff r i _ _).2 (hg a ha))
  rw [map_mul, substCoordinateAlgHom_eq_inVariable, substCoordinateAlgHom_eq_inVariable, ← c1_ex_single]
  convert this using 3
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, additiveForm_apply_zero (beta_add_of_lin io fun i => (hL.2 i).2)]

omit [CompleteSpace CC] [IsUltrametricDist CC] in
theorem c1_Q_up {β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC} (Q : DiscCoordinates β) {r K : ℝ} (hr : Gen1 (β 0) r)
    {f : PowerSeries CC} (hK : 0 ≤ K) (hf : oneVariableExpSumBound β r f K) : BoundedOnClosedDisc (Q.ρ 0 r) (f.subst (Q.l 0)) K := by
  have := Q.up _ (fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; exact hr) _ K hK hf
  rwa [coordinateSubst_substFirstVariableAlgHom (Q.l_zero 0), polydiscBound_substFirstVariableAlgHom_iff] at this

omit [CompleteSpace CC] in
theorem c1_Q_pow {β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC} (Q : DiscCoordinates β) {r : ℝ} (hr : Gen1 (β 0) r)
    {li : PowerSeries CC} (h0 : PowerSeries.constantCoeff li = 0) (e : (Q.l 0).subst li = PowerSeries.X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, oneVariableExpSumBound β r (li ^ n) (C * Q.ρ 0 r ^ n) := by
  obtain ⟨C, hC⟩ := Q.down _ (c1_gen hr)
  have hp := (Q.ρ_pos 0 r hr).1
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  obtain ⟨F, hF, hH⟩ := hC _ _ ((polydiscBound_substFirstVariableAlgHom_iff _ _ _).2 (c1_le_pow hp.le (c1_le_X hp.le) n))
  obtain ⟨f, rfl⟩ := exists_substFirstVariableAlgHom_eq F
  rw [coordinateSubst_substFirstVariableAlgHom (Q.l_zero 0)] at hF
  have := congrArg (PowerSeries.subst li) (substFirstVariableAlgHom_inj hF)
  rw [c1_cancel (Q.l_zero 0) h0 e, PowerSeries.subst_pow (.of_constantCoeff_zero' h0),
    PowerSeries.subst_X (.of_constantCoeff_zero' h0)] at this
  rw [← this]
  exact HLe_mono hH (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end

theorem productCoordinatesExist_of_lineCoordinatesExist (p : ℕ) [Fact p.Prime] (h1 : LineCoordinatesExist p) : ProductCoordinatesExist p := by
  intro CC _ _ _ _ _ io m h β hL
  have hLi : ∀ i, Lin io (fun _ : Fin (0 + 1) => β i) := fun i => ⟨hL.1, fun _ => hL.2 i⟩
  have Q := fun i => (h1 CC io h (fun _ => β i) (hLi i)).some
  choose li li0 e1' e2 using fun i => c1_inv ((Q i).l_zero 0) ((Q i).l_one 0)
  have l0 : ∀ i, PowerSeries.constantCoeff ((Q i).l 0) = 0 := fun i => (Q i).l_zero 0
  refine ⟨{
    l := fun i => (Q i).l 0
    l_zero := l0
    l_one := fun i => (Q i).l_one 0
    l_conv := fun i => (Q i).l_conv 0
    l_big := fun i => (Q i).l_big 0
    dd := fun i => (Q i).dd 0
    invDerivMul := fun i => (Q i).invDerivMul 0
    invDerivLe := fun i => (Q i).invDerivLe 0
    coordSeriesIntegral := fun i => (Q i).coordSeriesIntegral 0
    cl := fun i => (Q i).cl 0
    pp := fun i => (Q i).pp 0
    discMulBySeriesIntegral := fun i => (Q i).discMulBySeriesIntegral 0
    discMulBySeriesLog := fun i => (Q i).discMulBySeriesLog 0
    ρ := fun i => (Q i).ρ 0
    ρ_pos := fun i => (Q i).ρ_pos 0
    ρ_mono := fun i => (Q i).ρ_mono 0
    ρ_one := fun i => (Q i).ρ_one 0
    ρ_zero := fun i => (Q i).ρ_zero 0
    discMulBySeriesLe := fun i => (Q i).discMulBySeriesLe 0
    up := fun r hr f K hK hf => ?_
    down := fun r hr => ?_ }⟩
  · have hρ := fun i => (Q i).ρ_pos 0 (r i) (hr i)
    have hn := fun i => (hρ i).1.le
    obtain ⟨T, g, rfl, hg⟩ := hf
    rw [← coordSubstHom_apply l0, map_sum]
    refine gaussLe_sum hn _ _ hK fun a ha => ?_
    rw [map_mul, c1_ex_prod, map_prod, coordSubstHom_apply, show K = (∏ _i : Fin (m + 1), (1 : ℝ)) * K by simp]
    refine gaussLe_mul hn (c1_Le_prod hn _ _ _ fun i _ => ?_) (polydiscBound_subst_coordinates (fun i => (hρ i).1) l0 (fun i => ?_) hK (hg a ha))
    · rw [coordSubstHom_apply, coordSubst_inVariable l0, polydiscBound_inVariable_iff]
      have : coeffBoundedAtRadius 1 ((es (β i (a i))).subst ((Q i).l 0)) 1 := fun n => by simpa [e1] using (Q i).coordSeriesIntegral 0 (a i) n
      exact c1_le_iff.2 ⟨isRestricted_of_coeffBoundedAtRadius this (hn i) (hρ i).2.1, c1_bd_mono_r this (hn i) (hρ i).2.1.le⟩
    · have := c1_Q_up (Q i) (hr i) (hr i).1.le (oneVariableExpSumBound_of_boundedOnClosedDisc (hLi i) (c1_le_X (hr i).1.le))
      rwa [PowerSeries.subst_X (.of_constantCoeff_zero' (l0 i))] at this
  · have hn := fun i => (hr i).1.le
    have hρ := fun i => ((Q i).ρ_pos 0 (r i) (hr i)).1.le
    choose C hC0 hC using fun i => c1_Q_pow (Q i) (hr i) (li0 i) (e1' i)
    have hP : 0 ≤ ∏ i, C i := Finset.prod_nonneg fun i _ => hC0 i
    obtain ⟨Ξ, S⟩ := Set_exists (β := β) (r := r) hL.1 (fun i => (hL.2 i).2) fun i => (hr i).1
    refine ⟨∏ i, C i, fun g K hg => ⟨sb li g, ?_, ?_⟩⟩
    · rw [coordSubst_eq_subst, coordSubst_eq_subst, MvPowerSeries.subst_comp_subst_apply (nu_hasSubst li0) (nu_hasSubst l0)]
      have : (fun i => MvPowerSeries.subst (nuZ fun i => (Q i).l 0) (nuZ li i)) = MvPowerSeries.X := by
        funext i
        rw [← coordSubst_eq_subst, nuZ, coordSubst_inVariable l0, e2, inV, PowerSeries.subst_X (.X i)]
      rw [this, MvPowerSeries.subst_self]; rfl
    · refine HLe_of_hasSum S _ (fun d => (∏ i, C i) * (‖MvPowerSeries.coeff d g‖ * ∏ i, (Q i).ρ 0 (r i) ^ d i))
        (fun d => mul_nonneg hP (mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hρ d))) (fun d => ?_) ?_
        (mul_nonneg hP (Le_nonneg hρ hg)) (fun d => mul_le_mul_of_nonneg_left (hg.2 d) hP)
        (c1_hasSum (nu_hasSubst li0) g)
      · rw [mul_left_comm, ← Finset.prod_mul_distrib]
        refine HLe_C_mul hn _ (holomorphicBound_prod hL hn _ _ _ fun i _ => ?_)
        rw [nuZ, ← substCoordinateAlgHom_eq_inVariable, ← map_pow, substCoordinateAlgHom_eq_inVariable]
        exact holomorphicBound_inVariable hL hn i (hC i _)
      · have := Tendsto.const_mul (∏ i, C i) hg.1
        simpa [Finsupp.prod_pow] using this

theorem exists_line_coordinates (p : ℕ) [Fact p.Prime] : LineCoordinatesExist p := c1_main p (ClosedDiscInduction.oneVariableClosedDisc_holds p) (ClosedDiscInduction.functionsDirectSumDecomposition_holds₃ p)

theorem productCoordinatesExist_holds (p : ℕ) [Fact p.Prime] : ProductCoordinatesExist p := productCoordinatesExist_of_lineCoordinatesExist p (exists_line_coordinates p)

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
