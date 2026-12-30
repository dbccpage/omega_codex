import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.IntegralRepresentationProducts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
section
open NumberField Matrix Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ComplexArchimedeanExponents
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl DirichletSeriesPositivity
theorem exists_induction_data_small_exponents {k : Fld} [NumberField k] [IsTotallyComplex k] {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) :
    ∃ l z, RankinSelbergTheory.Ind π 0 0 l z ∧ (∀ w, π.parC w = CyclicBaseChange.C.prC (l w) (z w)) ∧ ∃ α : ℝ, 0 ≤ α ∧ α < 1 / 2 ∧ ∀ w, CyclicBaseChange.I.Sm α (CyclicBaseChange.I.rl (z w)) n := by
  have hE : IsEmpty (RP k) := AutomorphicTensorProduct.Sl.empty_case
  have hp : ∀ w, HasComplexParameter (jC w) π.1 (π.parC w) := fun w => (((LocalHarmonicAnalysis.locAll.2.1 k n π).2 w).1 _).2 rfl
  choose A hanti hA hM using hp
  have bd : ∀ (w : CP k) (i : Fin n), |(A w i).2.re| < 1 / 2 := fun w i =>
    (_root_.RankinSelbergTheory.Main.ms k n π hn u).2 w _ (by
      refine ⟨A w, hanti w, rfl, hM w⟩) _ (Multiset.mem_map.2 ⟨i, by simp, rfl⟩)
  obtain ⟨α, a0, a1, a2⟩ := fin_sup (fun p : CP k × Fin n => |(A p.1 p.2).2.re|) fun p => bd p.1 p.2
  refine ⟨fun w i => (A w i).1, fun w i => (A w i).2, ⟨fun w => isEmptyElim w, fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hM w⟩⟩,
    fun w => ?_, α, a0, a1, fun w => ⟨a0, a1, fun a ha => ?_⟩⟩
  · rw [hA, CyclicBaseChange.C.prC]
  · simp only [CyclicBaseChange.I.rl, ha, dif_pos]
    exact a2 (w, _)
theorem invArchL_complex_eq {n m : ℕ} (l : Fin n → ℤ) (z : Fin n → ℂ) (l' : Fin m → ℤ) (z' : Fin m → ℂ) (s : ℂ) :
    CyclicBaseChange.C.iLC (CyclicBaseChange.C.prC l z) (CyclicBaseChange.C.prC l' z') s = CyclicBaseChange.I.iL (CyclicBaseChange.I.rl l) (CyclicBaseChange.I.rl z) n (CyclicBaseChange.I.rl l') (CyclicBaseChange.I.rl z') m s := by
  have hL : CyclicBaseChange.C.iLC (CyclicBaseChange.C.prC l z) (CyclicBaseChange.C.prC l' z') s = ∏ i : Fin n, ∏ j : Fin m, RankinSelbergTheory.iC (l i + l' j) (s + (z i + z' j)) := by
    simp only [CyclicBaseChange.C.iLC, CyclicBaseChange.C.prC, Multiset.prod_bind, Multiset.map_map, Function.comp_def]
    rfl
  rw [hL, Finset.prod_comm, ← Equiv.prod_comp Fin.revPerm, CyclicBaseChange.I.iL, Finset.prod_range]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Equiv.prod_comp Fin.revPerm, CyclicBaseChange.I.iZ, Finset.prod_range]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [CyclicBaseChange.I.rl, Fin.is_lt, dif_pos, Fin.revPerm_apply, Fin.eta]
  rw [add_comm (l _), show s + (z (Fin.rev a) + z' (Fin.rev c)) = s + z' (Fin.rev c) + z (Fin.rev a) by ring, add_comm (l' _)]
theorem differentiable_invArchL (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (m : ℕ) : Differentiable ℂ (CyclicBaseChange.I.iL l μ n l' μ' m) := by
  unfold CyclicBaseChange.I.iL CyclicBaseChange.I.iZ
  exact dprod _ fun c => dprod _ fun a => (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.differentiable_invGammaFactor _).comp ((differentiable_id.add_const _).add_const _)
theorem invArchRankinSelbergL_eq_prod {k : Fld} [NumberField k] [IsTotallyComplex k] {n m : ℕ} {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)}
    {l : CP k → Fin n → ℤ} {z : CP k → Fin n → ℂ} {l' : CP k → Fin m → ℤ} {z' : CP k → Fin m → ℂ}
    (pz : ∀ w, π.parC w = CyclicBaseChange.C.prC (l w) (z w)) (pz' : ∀ w, π'.parC w = CyclicBaseChange.C.prC (l' w) (z' w)) (s : ℂ) :
    CyclicBaseChange.C.invArchRankinSelbergL π π' s = ∏ v, CyclicBaseChange.I.iL (CyclicBaseChange.I.rl (l v)) (CyclicBaseChange.I.rl (z v)) n (CyclicBaseChange.I.rl (l' v)) (CyclicBaseChange.I.rl (z' v)) m s := by
  have hE : IsEmpty (RP k) := AutomorphicTensorProduct.Sl.empty_case
  simp only [CyclicBaseChange.C.invArchRankinSelbergL, CyclicBaseChange.C.invArchLFactorOfParameters]
  rw [Fintype.prod_empty, one_mul]
  exact Finset.prod_congr rfl fun v _ => by rw [pz, pz', invArchL_complex_eq]
end CyclicBaseChange.I.ComplexArchimedeanExponents
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ComplexArchimedeanExponents
open AutomorphicRepresentationsGL hiding ev WBC
open LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
theorem one_le_height₂ {n : ℕ} (g : Gc n) : 1 ≤ hM g := by
  unfold hM
  have a : 0 ≤ ∑ i, ∑ j, ‖g.val i j‖ := by positivity
  have b : 0 ≤ ∑ i, ∑ j, ‖g⁻¹.val i j‖ := by positivity
  linarith
theorem re_uT_eq (τ : ℝ) (j : ℕ) : (uT τ j).re = τ * ((j : ℝ) + 1) := by
  simp [uT]
theorem norm_uT_eq {τ : ℝ} (h : 0 ≤ τ) (j : ℕ) : ‖uT τ j‖ = τ * ((j : ℝ) + 1) := by
  rw [uT, norm_mul, Complex.norm_real, Real.norm_of_nonneg h]
  congr 1
  rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
theorem rho_bd {γ η a τ : ℝ} {d : ℕ} (γ0 : 0 < γ) (η0 : 0 ≤ η) (ha : a ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ γ * η + 2) :
    γ * (1 + a + η + ∑ j ∈ Finset.range d, ‖uT τ j‖) ≤ γ * (3 + ((d : ℝ) * ((d : ℝ) + 1)) * (γ + 2)) * (1 + η) := by
  have s1 : ∑ j ∈ Finset.range d, ‖uT τ j‖ ≤ ((d : ℝ) * ((d : ℝ) + 1)) * (γ * η + 2) := by
    have := Finset.sum_le_card_nsmul (Finset.range d) (fun j => ‖uT τ j‖) ((γ * η + 2) * ((d : ℝ) + 1)) fun j hj => by
      have hj' : (j : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hj).le
      show ‖uT τ j‖ ≤ _
      rw [norm_uT_eq t0]
      gcongr
    simp only [Finset.card_range, nsmul_eq_mul] at this
    linarith
  have D0 : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) := by positivity
  generalize (d : ℝ) * ((d : ℝ) + 1) = Dd at D0 s1 ⊢
  have e1 : (3 + Dd * (γ + 2)) * (1 + η) = 3 + 3 * η + Dd * γ + 2 * Dd + Dd * γ * η + 2 * Dd * η := by ring
  have e2 : Dd * (γ * η + 2) = Dd * γ * η + 2 * Dd := by ring
  have p1 := mul_nonneg D0 γ0.le
  have p2 := mul_nonneg D0 η0
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ γ0.le
  rw [e1]
  rw [e2] at s1
  linarith
theorem totallyComplex_exponent_statement (hI : IwasawaMeasureFormula) (hP : PGF) (hB : SB) (hL : Loc) (hG : PaddingLargeGaps) (hH : PaddingHolomorphy) (hHar : HartogsExtension₃) (hT : ThreeCirclesContinuation) (hK : Link) (hR : GlobalIntegralDiscBound) :
    ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k], CyclicBaseChange.C.CriticalStripHolomorphy k := by
  intro k _ _ n m π π' P Pd' ε f hmn hm u u' JF hf lf s₀ h0 h1
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨l, z, iz, pz, α, a0, a1, a2⟩ := exists_induction_data_small_exponents π (by omega) u
  obtain ⟨l', z', iz', pz', α', b0, b1, b2⟩ := exists_induction_data_small_exponents π' hm u'
  have ld := fun v => loc_data (l := rl (l v)) (μ := rl (z v)) (l' := rl (l' v)) (μ' := rl (z' v)) hI hP hB hL (a2 v) (b2 v) s₀
  choose W hW w hw Φ hΦ G₀ hG₀ hG₀' using ld
  have wh : ∀ v, WhittakerWithSharpGauge true α (W v).2 ∧ WhittakerWithSharpGauge false α' (w v).2 := fun v =>
    ⟨(hB true _ _ α _ (a2 v) _ (hW v)).2.1, (hB false _ _ α' _ (b2 v) _ (hw v)).2.1⟩
  have F1 := hK k (m + d + 1) π 0 0 l z true α (by omega) u iz a2 W hW
  have F2 := hK k m π' 0 0 l' z' false α' hm u' iz' b2 w hw
  have hlt : m < m + d + 1 := by omega
  obtain ⟨I, c, c0, Im, Ib, Id⟩ := hR k (m + d + 1) m hlt π π' f α α' (fun v => (W v).2) (fun v => (w v).2) hm u u' ⟨P, Pd', ε, JF, hf, lf⟩
    a0 b0 wh F1 F2
  obtain ⟨γ, γ0, hγ⟩ := hG m d
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = (s₀.im : ℂ) * Complex.I := ⟨_, rfl⟩
  have hzZeroRe : z₀.re = 0 := by simp [hz₀]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = γ * (3 + ((d : ℝ) * ((d : ℝ) + 1)) * (γ + 2)) := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ := hT c₀
  obtain ⟨C, r, hC⟩ := Ib (R₀ + ‖(((α + α' : ℝ) : ℂ) + 1) + z₀‖)
  obtain ⟨η₀, hη₀⟩ := hR₀ r
  obtain ⟨η, hη⟩ : ∃ η, η = max η₀ 2 := ⟨_, rfl⟩
  have η2 : 2 ≤ η := hη ▸ le_max_right _ _
  have hTη : TCη c₀ R₀ r η := hη₀ η (hη ▸ le_max_left _ _)
  have hT0 : 0 ≤ γ * η + 1 := by positivity
  have hr1 : 1 ≤ γ * η + 1 + 2 := by linarith
  have hd := fun v => exists_hartogs_continuation hI hB hL hH hHar (a2 v) (b2 v) (hW v) (hw v) (Φ v) (hΦ v) hr1
  choose G x₁ Gd Gh using hd
  have zb : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (γ * η + 1 + 2) := Metric.mem_ball_self (by linarith)
  have nz : ∀ v, G v s₀ 0 ≠ 0 := fun v => by
    have e := id_ent (Gh v 0 zb).1 (hG₀ v).1 (a := max (α + α') (x₁ v)) fun s hs => by
      rw [(Gh v 0 zb).2.2 s ((le_max_right _ _).trans_lt hs), (hG₀ v).2 s ((le_max_left _ _).trans_lt hs)]
    have e' := congrFun e s₀
    rw [e']
    exact hG₀' v
  obtain ⟨τ, τ1, τ2, τ3⟩ := ex_tau (G := fun v => G v s₀) hT0 (by linarith) (fun v => Gd v s₀) nz
  have t0 : 0 ≤ τ := hT0.trans τ1
  have τb : (τ : ℂ) ∈ Metric.ball (0 : ℂ) (γ * η + 1 + 2) := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg t0]; linarith
  have u0 : (uT τ 0).re = τ := by rw [re_uT_eq]; simp
  have u1 : ∀ j, (uT τ j).re + γ * η < (uT τ (j + 1)).re := fun j => by
    rw [re_uT_eq, re_uT_eq]; push_cast
    have : τ * ((j : ℝ) + 1 + 1) = τ * ((j : ℝ) + 1) + τ := by ring
    linarith
  have ηp : 0 < η := by linarith
  have u2 : α' + γ * η < (uT τ 0).re := by rw [u0]; linarith
  have pg := fun v => hγ α α' η (uT τ) (W v).2 (w v).2 (Φ v) a0 b0 ηp u2 u1 (wh v).1 (wh v).2
  have hρ0 : 0 ≤ c₀ * (1 + η) := by rw [hc₀]; positivity
  have hle : m ≤ m + d + 1 := hlt.le
  have pd : ∀ v, Pd (α + α') η (c₀ * (1 + η)) (fun s => AdjacentRankRankinSelbergIntegral s (W v).2 (unramifiedPadding (uT τ) (w v).2 (fun j => Φ v j) d))
      (TranslatedZetaIntegral hle (W v).2 (w v).2) (TranslatedZetaMajorant hle (α + α') (W v).2 (w v).2) hM := fun v => by
    refine integralRepresentation_translatedZetaIntegral hI (wh v).1.cont (wh v).2.cont (by linarith) ?_
    obtain ⟨Y, mY, ν, X, κ, D, Hh, ρ', sf, mX, mκ, mD, mH, r0, r1, rest⟩ := (pg v).2
    refine ⟨Y, mY, ν, X, κ, D, Hh, ρ', sf, mX, mκ, mD, mH, r0, r1.trans ?_, rest⟩
    rw [hc₀]
    have := rho_bd (a := α + α') (d := d) (η := η) (τ := τ) γ0 (by linarith) (by linarith) t0 (by linarith)
    rw [← add_assoc] at this
    exact this
  have rm : ∀ v σ, Measurable (TranslatedZetaMajorant hle (α + α') (W v).2 (w v).2 σ) := fun v σ => measurable_translatedZetaMajorant hI hle _ σ (wh v).1.cont (wh v).2.cont
  obtain ⟨Y, mY, ν, X, κ, D, Hh, sf, mX, mκ, mD, mH, pp, pe, pb⟩ :=
    productRepr_all (P := fun v s => AdjacentRankRankinSelbergIntegral s (W v).2 (unramifiedPadding (uT τ) (w v).2 (fun j => Φ v j) d)) (Q := fun v => TranslatedZetaIntegral hle (W v).2 (w v).2)
      (R := fun v => TranslatedZetaMajorant hle (α + α') (W v).2 (w v).2) (h := fun _ => hM) (1 : Gc (m + d + 1)) Finset.univ (fun _ z => one_le_height₂ z) rm pd
  have cF : Continuous fun s => c * f s := continuous_const.mul hf.continuous
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall ((((α + α' : ℝ) : ℂ) + 1) + z₀) (1 / 2)).exists_bound_of_continuousOn cF.continuousOn
  have crt : ∀ v (g : Gc (m + d + 1)), Continuous (rt g (W v).2) := fun v g => (wh v).1.cont.comp (continuous_id.mul continuous_const)
  have B1 : ∀ y s, ‖s - ((((α + α' : ℝ) : ℂ) + 1) + z₀)‖ ≤ R₀ → ‖I (X y) s‖ ≤ |C| * Hh y ^ r := fun y s hs => by
    have n1 : ‖s‖ ≤ R₀ + ‖(((α + α' : ℝ) : ℂ) + 1) + z₀‖ := by
      have := norm_add_le (s - ((((α + α' : ℝ) : ℂ) + 1) + z₀)) ((((α + α' : ℝ) : ℂ) + 1) + z₀)
      rw [sub_add_cancel] at this
      linarith
    have n0 : 0 ≤ ∏ v, hM (X y v) := Finset.prod_nonneg fun v _ => zero_le_one.trans (one_le_height₂ _)
    calc _ ≤ C * (∏ v, hM (X y v)) ^ r := hC (X y) s n1
      _ ≤ |C| * (∏ v, hM (X y v)) ^ r := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr; exact (pp y).2.2
  have B2 : ∀ y (s : ℂ), α + α' < s.re → I (X y) s = (c * f s) * ∏ v, TranslatedZetaIntegral hle (W v).2 (w v).2 s (X y v) := fun y s hs =>
    (Id (X y)).2 s hs
  have B3 : ∀ y (s : ℂ), α + α' + 1 / 2 ≤ s.re → s.re ≤ α + α' + 3 / 2 →
      ‖∏ v, TranslatedZetaIntegral hle (W v).2 (w v).2 s (X y v)‖ₑ ≤ ∏ v, TranslatedZetaMajorant hle (α + α') (W v).2 (w v).2 (α + α' + 3 / 2) (X y v) := fun y s l1 l2 => by
    rw [enorm_fprod]
    refine Finset.prod_le_prod' fun v _ => ?_
    exact (enorm_zetaIntegral_le_majorant_add hle l1 l2 (crt v _) (wh v).2.cont).trans_eq (add_comm _ _)
  obtain ⟨J, Jd, Je⟩ := weighted_kernel_moment_consequence hTη z₀ hzZeroRe (C := |C|) (C₁ := C₁) hρ0 le_rfl mκ mD mH
    (Ip := fun y s => I (X y) s) (Fc := fun s => c * f s) (Mq := fun s y => ∏ v, TranslatedZetaIntegral hle (W v).2 (w v).2 s (X y v))
    (Bb := fun σ y => ∏ v, TranslatedZetaMajorant hle (α + α') (W v).2 (w v).2 σ (X y v))
    (fun σ => Finset.measurable_fun_prod _ fun v _ => (rm v σ).comp (mX v))
    (fun s => (Im s).comp (CompatibilityTheory.measurable_pi_lambda _ mX))
    (fun y => ⟨(pp y).1, (pp y).2.1⟩) (fun y => (Id (X y)).1) B1 B2
    (fun s hs => hC₁ s (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hs))) B3 pb
  choose Ev Ed Ee using fun v => exists_entire_iL_eq_iL_mul (rl (l v)) (rl (z v)) (m + d + 1) (rl (l' v)) (rl (z' v)) m d (uT τ)
  have Ad : Differentiable ℂ (CyclicBaseChange.C.invArchRankinSelbergL π π') := by
    have : CyclicBaseChange.C.invArchRankinSelbergL π π' = fun s => ∏ v, iL (rl (l v)) (rl (z v)) (m + d + 1) (rl (l' v)) (rl (z' v)) m s := funext (invArchRankinSelbergL_eq_prod pz pz')
    rw [this]
    exact dprod _ fun v => differentiable_invArchL _ _ _ _ _ _
  have Ep : Differentiable ℂ (fun s => ∏ v, Ev v s) := dprod _ Ed
  have Gp : Differentiable ℂ (fun s => c * ∏ v, G v s τ) := (differentiable_const _).mul (dprod _ fun v => (Gh v τ τb).1)
  have gF : ∀ v (s : ℂ), α + α' < s.re → G v s τ = iL (rl (l v)) (rl (z v)) (m + d + 1) (extendWeights (rl (l' v)) m) (extendExponents (rl (z' v)) m (uT τ)) (m + d) s *
      AdjacentRankRankinSelbergIntegral s (W v).2 (unramifiedPadding (uT τ) (w v).2 (fun j => Φ v j) d) := fun v s hs => by
    have dI : Differentiable ℂ fun s => iL (rl (l v)) (rl (z v)) (m + d + 1) (extendWeights (rl (l' v)) m) (extendExponents (rl (z' v)) m (uT τ)) (m + d) s :=
      sl2 (differentiable_invArchL_extend _ _ _ _ _ _ _) τ
    exact (id_two (dI.differentiableOn.mul (pg v).1) (Gh v τ τb).1 (fun s hs => ((Gh v τ τb).2.2 s hs).symm) s hs).symm
  have key : ∀ s : ℂ, α + α' < s.re → s.re ≤ α + α' + η →
      J s * (CyclicBaseChange.C.invArchRankinSelbergL π π' s * ∏ v, Ev v s) = f s * (c * ∏ v, G v s τ) := fun s l1 l2 => by
    have p : ∏ v, AdjacentRankRankinSelbergIntegral s (W v).2 (unramifiedPadding (uT τ) (w v).2 (fun j => Φ v j) d) =
        ∫ y, κ y * (D y : ℂ) ^ s * ∏ v, TranslatedZetaIntegral hle (W v).2 (w v).2 s (X y v) ∂ν := pe s l1 l2
    have j : J s = (c * f s) * ∏ v, AdjacentRankRankinSelbergIntegral s (W v).2 (unramifiedPadding (uT τ) (w v).2 (fun j => Φ v j) d) := by rw [p]; exact Je s l1
    have a : CyclicBaseChange.C.invArchRankinSelbergL π π' s * ∏ v, Ev v s =
        ∏ v, iL (rl (l v)) (rl (z v)) (m + d + 1) (extendWeights (rl (l' v)) m) (extendExponents (rl (z' v)) m (uT τ)) (m + d) s := by
      rw [invArchRankinSelbergL_eq_prod pz pz', ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => (Ee v s).symm
    rw [j, a, Finset.prod_congr rfl fun v _ => gF v s l1, Finset.prod_mul_distrib]
    ring
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, z₁ = (((α + α' : ℝ) : ℂ) + 1) + z₀ := ⟨_, rfl⟩
  rw [← hz₁] at Jd
  have hzOneRe : z₁.re = α + α' + 1 := by simp [hz₁, hzZeroRe]
  have ev : (fun s => J s * (CyclicBaseChange.C.invArchRankinSelbergL π π' s * ∏ v, Ev v s)) =ᶠ[𝓝 z₁] fun s => f s * (c * ∏ v, G v s τ) := by
    have : ∀ᶠ s : ℂ in 𝓝 z₁, s.re ∈ Ioo (α + α') (α + α' + η) :=
      (Complex.continuous_re.tendsto z₁).eventually (Ioo_mem_nhds (by rw [hzOneRe]; linarith) (by rw [hzOneRe]; linarith))
    filter_upwards [this] with s hs using key s hs.1 hs.2.le
  have eU := id_open Metric.isOpen_ball (convex_ball z₁ 2).isPreconnected (Jd.mul (Ad.mul Ep).differentiableOn)
    (hf.mul Gp).differentiableOn (Metric.mem_ball_self (by norm_num)) ev
  have hs₀ : s₀ ∈ Metric.ball z₁ 2 := by
    have e : s₀ - z₁ = ((s₀.re - (α + α') - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hz₁, hz₀] <;> ring
    rw [Metric.mem_ball, dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  exact ord_fin (A := CyclicBaseChange.C.invArchRankinSelbergL π π') (E := fun s => ∏ v, Ev v s) (J := J) (f := f) (Gp := fun s => c * ∏ v, G v s τ)
    (Ad.analyticAt _) (Ep.analyticAt _) (Jd.analyticAt (Metric.isOpen_ball.mem_nhds hs₀)) (hf.analyticAt _) (Gp.analyticAt _)
    (mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun v _ => τ3 v))
    (by filter_upwards [Metric.isOpen_ball.mem_nhds hs₀] with s hs using eU hs)
end CyclicBaseChange.I.ComplexArchimedeanExponents
namespace CyclicBaseChange.I
theorem totallyComplex_exponent_statement_of_bounds (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hP : PGF) (hB : SB) (hL : Loc) (hG : PaddingLargeGaps) (hH : PaddingHolomorphy) (hHar : HartogsExtension₃) (hT : ThreeCirclesContinuation) (hK : Link) (hR : GlobalIntegralDiscBound) :
    ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k], CyclicBaseChange.C.CriticalStripHolomorphy k := ComplexArchimedeanExponents.totallyComplex_exponent_statement hI hP hB hL hG hH hHar hT hK hR
end CyclicBaseChange.I
end
end
