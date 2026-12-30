import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicParseval
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence (ps_of psi_zero mirabolic_zs cont_col rat_col rat_up E_one E_neg conj_mul_psi)
open GeneralLinearForms.Proofs₂.MirabolicParsevalIdentity (co_cont logNormDet_eq_zero_of_unipotent)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n r : ℕ}

theorem qm_lnd_mem_Icc_lt_top (hn : 0 < n) (x : ℝ) : qm k n n {g | lnd g ∈ Set.Icc x (x + 1)} < ⊤ := by
  have ho := reduction_theory_aux_two k n
  obtain ⟨B, -, hB⟩ := Proofs₂.DeterminantSlices.fin_vol (k := k) (n := n) reduction_theory_aux_seven hn
  have ms : ∀ a b : ℝ, MeasurableSet {g : G k n | lnd g ∈ Set.Icc a b} := fun a b => ho.lnd.1.measurable measurableSet_Icc
  have := Proofs₂.DeterminantSlices.lintegral_central_mul_invariant reduction_theory_right_statement x ({g : G k n | lnd g ∈ Set.Icc x (x + 1)}.indicator 1) (measurable_one.indicator (ms _ _))
    (fun γ g => by simp only [Set.indicator_apply, Set.mem_ofPred_eq, ho.lnd.2.1, ho.lnd.2.2, zero_add, Pi.one_apply])
  rw [lintegral_indicator_one (ms _ _)] at this
  rw [← this]
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) hB) ENNReal.ofReal_lt_top
  refine Eq.trans (lintegral_congr fun g => ?_) (lintegral_indicator_one (ms 0 1))
  simp [Set.indicator_apply, ho.lnd.2.1, Proofs₂.DeterminantSlices.lnd_zz_eq_self (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ n) hn]

theorem column (φ : AdelicBoundedContinuous k n) (hφ : IsCuspidalFunction₂ φ) {p : ℕ} (h0 : 0 < p) (hp : p < n) (g : G k n) (F : (Fin p → Ad k) → ℂ)
    (hF : F = fun x => co 1 p φ (RankinSelbergDefinitions.col p x * g)) : Continuous F ∧ Per F ∧ cf F 0 = 0 ∧
      ∀ ξ : NonzeroVector k p, cf F ξ.1 = co 1 (p - 1) φ (rat (up hp.le (rep ξ.1)) * g) := by
  have hm := reductionTheory_matrix_holds (Ad k) n
  have hk := reductionTheory_matrix_holds k n
  have i2 := s_Rw_St_co2 k n 1 φ hφ.1
  subst hF
  refine ⟨(co_cont s_Rw_St_co1 1 p φ).comp (cont_col.mul continuous_const), fun ξ x => ?_, ?_, fun ξ => ?_⟩
  · show co 1 p φ (RankinSelbergDefinitions.col p (ra ξ + x) * g) = co 1 p φ (RankinSelbergDefinitions.col p x * g)
    rw [(hm.col p (ra ξ) x).2.1, ← rat_col hk, mul_assoc]
    exact (i2 p).1 _ _ (mirabolic_zs hk (hk.col p ξ ξ).1)
  · have : ∀ x : Fin p → Ad k, ra (0 : Fin p → k) ⬝ᵥ x = 0 := fun x => by simp [ra, dotProduct]
    unfold cf
    simp only [this, psi_zero (ps_of adelic_analysis_additive_character), map_one, mul_one]
    exact s_Rw_St_co3 k n 1 φ hφ p g h0 hp
  · have := (i2 p).2.2 hp (rep ξ.1) g h0
    rw [(reduction_theory_aux_six k n p hp.le h0).1 ξ.1 ξ.2] at this
    rw [← this]
    simp only [cf, map_one, one_mul]

theorem parseval_hasSum_mul_conj {p : ℕ} (F F' : (Fin p → Ad k) → ℂ) (hF : Continuous F) (hF' : Continuous F') (pF : Per F) (z : cf F 0 = 0)
    (hs : Summable fun ξ : NonzeroVector k p => ‖cf F ξ.1 * conj (cf F' ξ.1)‖) :
    HasSum (fun ξ : NonzeroVector k p => cf F ξ.1 * conj (cf F' ξ.1)) (avg fun x => F x * conj (F' x)) := by
  have e1 (ξ : Fin p → k) : avg (fun x => F x * Proofs₂.MirabolicTowerConvergence.E 1 ξ x) = cf F ξ := by simp only [cf, E_one]
  have e2 (ξ : Fin p → k) : avg (fun x => conj (F' x) * Proofs₂.MirabolicTowerConvergence.E (-1) ξ x) = conj (cf F' ξ) := by
    unfold cf avg
    rw [← integral_conj]
    simp only [E_neg (ps_of adelic_analysis_additive_character), map_mul, conj_conj]
  have := Proofs₂.MirabolicTowerConvergence.conv (ps_of adelic_analysis_additive_character) (adelicAnalysis_average_holds k _) adelic_analysis_fourier_statement F (fun x => conj (F' x)) hF (continuous_conj.comp hF') pF
  simp only [e1, e2] at this
  refine (Function.Injective.hasSum_iff Subtype.val_injective fun ξ hξ => ?_).2
    (this ((Set.finite_singleton (0 : Fin p → k)).summable_compl_iff.1 hs))
  have : ξ = 0 := by
    by_contra hne; exact hξ ⟨⟨ξ, hne⟩, rfl⟩
  rw [this, z, zero_mul]

def aa (p : ℕ) (φ : AdelicBoundedContinuous k (r + 1)) (h : G k r) : ℂ := co 1 p φ (up r.le_succ h)

theorem continuous_parsevalTerm (p : ℕ) (φ : AdelicBoundedContinuous k (r + 1)) : Continuous (aa p φ) :=
  (co_cont s_Rw_St_co1 1 p φ).comp ((reduction_theory_aux_five k (r + 1) r).2.1 _)
theorem InvQ_aa_of_Cu {p : ℕ} (hp : p ≤ r) (φ : AdelicBoundedContinuous k (r + 1)) (hφ : IsCuspidalFunction₂ φ) : IsInvariantRationalUnipotentFromRow p (aa p φ) := fun γ g hγ => by
  have hk := reductionTheory_matrix_holds k (r + 1)
  rw [aa, map_mul, ← rat_up hk]
  exact (s_Rw_St_co2 k _ 1 φ hφ.1 p).1 _ _ (((hk.up r _ γ).2.1 p hp).2 hγ)
theorem exists_aa_mul_eq_psi_mul (p : ℕ) (y : G k r) (hy : IsUnipotentTrivialColumns₂ (p + 1) y) : ∃ x : Ad k, ∀ φ : AdelicBoundedContinuous k (r + 1), IsCuspidalFunction₂ φ → ∀ g, aa p φ (y * g) = psi x * aa p φ g :=
  ⟨_, fun φ hφ g => by
    rw [aa, map_mul]
    exact (s_Rw_St_co2 k _ 1 φ hφ.1 p).2.1 _ _ (((reductionTheory_matrix_holds (Ad k) (r + 1)).up r _ y).2.2.1 _ hy)⟩
theorem aa_rat_up_mul_eq_co (q : ℕ) {p : ℕ} (hp : p ≤ r) (φ : AdelicBoundedContinuous k (r + 1)) (γ : GL (Fin p) k) (g : G k r) :
    aa q φ (rat (up hp γ) * g) = co 1 q φ (rat (up (Nat.lt_succ_of_le hp).le γ) * up r.le_succ g) := by
  have hk := reductionTheory_matrix_holds k (r + 1)
  rw [aa, map_mul, ← rat_up hk, (hk.reductionTheoryField1.2 p r hp r.le_succ).1]
theorem aa_col_mul_eq_co (q : ℕ) {p : ℕ} (hp : p < r) (φ : AdelicBoundedContinuous k (r + 1)) (x : Fin p → Ad k) (g : G k r) :
    aa q φ (RankinSelbergDefinitions.col p x * g) = co 1 q φ (RankinSelbergDefinitions.col p x * up r.le_succ g) := by
  rw [aa, map_mul, ((reductionTheory_matrix_holds (Ad k) (r + 1)).reductionTheoryField1.2 p r hp.le r.le_succ).2 hp]

section
variable (φ : AdelicBoundedContinuous k (r + 1)) (hφ : IsCuspidalFunction₂ φ) (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ)
include hρ
theorem sq_meas (p : ℕ) : Measurable fun h => ‖aa p φ h‖ₑ ^ 2 * ρ (lnd h) :=
  ((continuous_parsevalTerm p φ).enorm.measurable.pow_const 2).mul (hρ.comp (reduction_theory_aux_two k r).lnd.1.measurable)
include hφ
theorem lintegral_enorm_sq_unfolding {p : ℕ} (h0 : 0 < p) (hp : p ≤ r) : ∫⁻ h, ‖aa (p - 1) φ h‖ₑ ^ 2 * ρ (lnd h) ∂qm k r (p - 1) =
    ∫⁻ h, (∫⁻ x in Set.univ.pi fun _ => D0 k, ‖co 1 p φ (RankinSelbergDefinitions.col p x * up r.le_succ h)‖ₑ ^ 2 ∂muP k (Fin p)) * ρ (lnd h) ∂qm k r p := by
  have ho := reduction_theory_aux_two k r
  rw [(everyPlace_unf_holds k r p hp h0).1 _ (sq_meas φ ρ hρ _) fun γ g hγ => by
    simp only [InvQ_aa_of_Cu (show p - 1 ≤ r by omega) φ hφ γ g hγ, ho.lnd.2.1, ho.lnd.2.2, zero_add]]
  refine lintegral_congr fun g => ?_
  obtain ⟨c, pF, z, e⟩ := column φ hφ h0 (Nat.lt_succ_of_le hp) (up r.le_succ g) _ rfl
  simp only [aa_rat_up_mul_eq_co, ho.lnd.2.1, ho.lnd.2.2, zero_add, ← e]
  rw [ENNReal.tsum_mul_right, Proofs₂.MirabolicParsevalIdentity.extended_parseval jacquetShalikaBound_pars_holds adelicAnalysis_average_holds _ c pF z]
theorem lintegral_sq_eq_lintegral_average {p : ℕ} (hp : p < r) : ∫⁻ h, ‖aa p φ h‖ₑ ^ 2 * ρ (lnd h) ∂qm k r p =
    ∫⁻ h, (∫⁻ x in Set.univ.pi fun _ => D0 k, ‖co 1 p φ (RankinSelbergDefinitions.col p x * up r.le_succ h)‖ₑ ^ 2 ∂muP k (Fin p)) * ρ (lnd h) ∂qm k r p := by
  have ho := reduction_theory_aux_two k r
  have hm := reductionTheory_matrix_holds (Ad k) r
  rw [s_JacquetShalikaBound_St_avE k r p _ hp (sq_meas φ ρ hρ _) (fun γ g hγ => by
    simp only [InvQ_aa_of_Cu hp.le φ hφ γ g hγ, ho.lnd.2.1, ho.lnd.2.2, zero_add]) fun y g hy => ?_]
  · refine lintegral_congr fun g => ?_
    have (x : Fin p → Ad k) : lnd (RankinSelbergDefinitions.col p x * g) = lnd g := by rw [ho.lnd.2.1, logNormDet_eq_zero_of_unipotent ho hm _ (hm.col p x x).1.1, zero_add]
    simp only [aa_col_mul_eq_co _ hp, this]
    exact lintegral_mul_const _ (((co_cont s_Rw_St_co1 1 p φ).comp (cont_col.mul continuous_const)).enorm.measurable.pow_const 2)
  · obtain ⟨x, hx⟩ := exists_aa_mul_eq_psi_mul p y hy
    have : ‖psi x‖ₑ = 1 := by rw [← ofReal_norm, (adelic_analysis_additive_character k).2.1, ENNReal.ofReal_one]
    simp only [hx φ hφ, enorm_mul, this, one_mul, ho.lnd.2.1, logNormDet_eq_zero_of_unipotent ho hm y hy.1, zero_add]
theorem sq_fin (hf : ∫⁻ h, ρ (lnd h) ∂qm k r r < ⊤) {p : ℕ} (hp : p < r) : ∫⁻ h, ‖aa p φ h‖ₑ ^ 2 * ρ (lnd h) ∂qm k r p < ⊤ := by
  have chain : ∀ j, j < r → ∫⁻ h, ‖aa j φ h‖ₑ ^ 2 * ρ (lnd h) ∂qm k r j = ∫⁻ h, ‖aa 0 φ h‖ₑ ^ 2 * ρ (lnd h) ∂qm k r 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [lintegral_sq_eq_lintegral_average φ hφ ρ hρ hj, ← lintegral_enorm_sq_unfolding φ hφ ρ hρ j.succ_pos hj.le]
      exact ih (by omega)
  rw [chain p hp, ← chain (r - 1) (by omega), lintegral_enorm_sq_unfolding φ hφ ρ hρ (by omega) le_rfl, (s_Rw_St_co1 k (r + 1) 1).top r φ le_rfl]
  have := (adelicAnalysis_average_holds k (Fin r)).prob
  refine lt_of_le_of_lt (lintegral_mono fun h => mul_le_mul' (?_ : _ ≤ ‖φ‖ₑ ^ 2) le_rfl) ?_
  · refine (lintegral_mono fun x => (?_ : _ ≤ ‖φ‖ₑ ^ 2)).trans (by simp)
    refine pow_le_pow_left' ?_ 2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (φ.norm_coe_le_norm _)
  · rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp [lt_top_iff_ne_top]) hf
end

theorem mul_le_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · exact le_add_left (by rw [sq]; exact mul_le_mul' h le_rfl)
  · exact le_add_right (by rw [sq]; exact mul_le_mul' le_rfl h)

theorem main (hr : 0 < r) (φ φ' : AdelicBoundedContinuous k (r + 1)) (hφ : IsCuspidalFunction₂ φ) (hφ' : IsCuspidalFunction₂ φ') (ρ : ℝ → ℂ) (hρ : Measurable ρ) (hf : ∫⁻ h, ‖ρ (lnd h)‖ₑ ∂qm k r r < ⊤) :
    Integrable (fun h => aa 0 φ h * conj (aa 0 φ' h) * ρ (lnd h)) (qm k r 0) ∧
    ∫ h, avg (fun y : Fin r → Ad k => φ (RankinSelbergDefinitions.col r y * up r.le_succ h) * conj (φ' (RankinSelbergDefinitions.col r y * up r.le_succ h))) * ρ (lnd h) ∂qm k r r =
      ∫ h, aa 0 φ h * conj (aa 0 φ' h) * ρ (lnd h) ∂qm k r 0 := by
  have ho := reduction_theory_aux_two k r
  have mA (p) : Measurable fun h => aa p φ h * conj (aa p φ' h) := ((continuous_parsevalTerm p φ).mul (continuous_conj.comp (continuous_parsevalTerm p φ'))).measurable
  have mF (p) : Measurable fun h => aa p φ h * conj (aa p φ' h) * ρ (lnd h) := (mA p).mul (hρ.comp ho.lnd.1.measurable)
  have hI : ∀ p < r, Integrable (fun h => aa p φ h * conj (aa p φ' h) * ρ (lnd h)) (qm k r p) := fun p hp => by
    refine ⟨(mF p).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 (lt_of_le_of_lt (lintegral_mono fun h =>
      (?_ : _ ≤ ‖aa p φ h‖ₑ ^ 2 * ‖ρ (lnd h)‖ₑ + ‖aa p φ' h‖ₑ ^ 2 * ‖ρ (lnd h)‖ₑ)) ?_)⟩
    · rw [← add_mul, enorm_mul, enorm_mul, RCLike.enorm_conj]
      exact mul_le_mul' (mul_le_sq _ _) le_rfl
    · rw [lintegral_add_left (sq_meas φ _ hρ.enorm p)]
      exact ENNReal.add_lt_top.2 ⟨sq_fin φ hφ _ hρ.enorm hf hp, sq_fin φ' hφ' _ hρ.enorm hf hp⟩
  have rel (p) (hp : p ≤ r) (h0 : 0 < p) : RankinSelbergDefinitions.Rel p hp (fun h => avg fun x : Fin p → Ad k =>
      co 1 p φ (RankinSelbergDefinitions.col p x * up r.le_succ h) * conj (co 1 p φ' (RankinSelbergDefinitions.col p x * up r.le_succ h))) fun h => aa (p - 1) φ h * conj (aa (p - 1) φ' h) := by
    intro g hs
    obtain ⟨c, pF, z, e⟩ := column φ hφ h0 (Nat.lt_succ_of_le hp) (up r.le_succ g) _ rfl
    obtain ⟨c', -, -, e'⟩ := column φ' hφ' h0 (Nat.lt_succ_of_le hp) (up r.le_succ g) _ rfl
    simp only [aa_rat_up_mul_eq_co, ← e, ← e'] at hs ⊢
    exact parseval_hasSum_mul_conj _ _ c c' pF z hs
  have tow : Tow fun p h => aa p φ h * conj (aa p φ' h) := by
    refine ⟨fun p _ => mA p, fun p hp γ g hγ => ?_, fun p _ y g hy => ?_, fun p hp h0 => ?_⟩
    · simp only [InvQ_aa_of_Cu hp.le φ hφ γ g hγ, InvQ_aa_of_Cu hp.le φ' hφ' γ g hγ]
    · obtain ⟨x, hx⟩ := exists_aa_mul_eq_psi_mul p y hy
      simp only [hx φ hφ, hx φ' hφ', map_mul]
      linear_combination (aa p φ g * conj (aa p φ' g)) * conj_mul_psi (ps_of adelic_analysis_additive_character) x
    · simpa only [aa_col_mul_eq_co _ hp] using rel p hp.le h0
  refine ⟨hI 0 hr, Eq.trans ?_ (s_Rw_St_chain k r _ ρ tow hρ hI)⟩
  have R := rel r le_rfl hr
  rw [(s_Rw_St_co1 k (r + 1) 1).top r φ le_rfl, (s_Rw_St_co1 k (r + 1) 1).top r φ' le_rfl] at R
  refine ((everyPlace_unf_holds k r r le_rfl hr).2 _ _ (mF (r - 1)) (fun γ g hγ => ?_) (hI _ (by omega))
    (Proofs₂.MirabolicUnfoldingChain.rel_mul le_rfl _ _ (fun g => ρ (lnd g)) (fun ξ g => ?_) R)).2
  · simp only [InvQ_aa_of_Cu (Nat.sub_le r 1) φ hφ γ g hγ, InvQ_aa_of_Cu (Nat.sub_le r 1) φ' hφ' γ g hγ, ho.lnd.2.1, ho.lnd.2.2, zero_add]
  · simp only [ho.lnd.2.1, ho.lnd.2.2, zero_add]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicParseval
