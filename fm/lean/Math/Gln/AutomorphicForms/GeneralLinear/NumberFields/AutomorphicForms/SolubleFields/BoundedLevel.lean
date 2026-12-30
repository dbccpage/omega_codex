import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InducedProductSatake
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.LevelSubgroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.TruncatedIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.LeadingCoefficient
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.FromLastSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Level
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble GeneralLinearForms.Descent GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Cuspidal.Mem
open GeneralLinearForms.Local (lr Has)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass IsUnramifiedCharacterOff)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank)
open GeneralLinearForms.ProductsFromTransfers (tn)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k]
open GeneralLinearForms.EpsilonFactors₂ (HasFunctionalEquation HasRationalFunctionalEquation down eqnApi)
open GeneralLinearForms.Proofs₂.WhittakerLevelInvariance (disc pi_lt)
open GeneralLinearForms.Proofs₂.WhittakerRayIdentity (exUnif)
open GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation (level_mono_of_norm_le)

theorem eigen {f : Form k} {S α} (h : Par f S α) : Eigen f := (ev_notMem S).mono fun v hv => ⟨_, h v hv⟩
theorem one_le_q (v : Pl k) : 1 ≤ q v := one_le_two.trans ((numberFieldPlaces_residueCard_holds k).1 v)
theorem unS [AdeleTopologyProperties k] (T : Finset (Pl k)) : ∃ S : Finset (Pl k), T ⊆ S ∧ IsUnramifiedCharacterOff (1 : k) S :=
  Proofs₂.GlobalArchimedeanVectors_pkg.unS s_GammaMultiplicativity_St_unS s_converseTheoremPreliminaries_St_base T

theorem eqn_up {β : Sys k} {μ N ε} (h : HasFunctionalEquation q (inductionToRat β) μ N ε) : HasFunctionalEquation q β μ N ε := by
  obtain ⟨D, hD⟩ := h.roots
  refine (eqnApi.down k β _ _ _ ⟨D, fun w => ⟨(B.growthK.down hD w).1, fun z hz => ⟨?_, (B.growthK.down hD w).2 z hz⟩⟩⟩).2 ?_
  · rintro rfl
    refine ((hD (w.under (𝓞 ℚ))).2 0 (Multiset.mem_of_le (ai_eq_sum_bind_nthRoots β _).ge ?_)).1 rfl
    exact Multiset.mem_sum.2 ⟨w, mem_fib.2 rfl, Multiset.mem_bind.2 ⟨0, hz, (Polynomial.mem_nthRoots (deg_pos w)).2 (zero_pow (deg_pos w).ne')⟩⟩
  · have := (eqnApi.down ℚ _ _ _ _ h.roots).1 h
    rwa [show down (inductionToRat β) = down β from funext fun p => by rw [down, NoTransfers.ind_rat]; rfl] at this

theorem test_bound [IsTotallyComplex k] [AdeleTopologyProperties k] (E : Setting k) {r : ℕ} (hr : 2 ≤ r) :
    ∃ K : ℝ, ∀ (f : Form k) τ N, f.n = r → E.Test f τ → IsWeaklyAutomorphic (inductionToRat τ) → HasCond k τ N → N ≤ K := by
  obtain ⟨S, uS, un⟩ := unS {E.u}
  obtain ⟨X, ξ, L⟩ := s_type E r hr
  obtain ⟨M, hM, -, nr⟩ := L.near
  choose ϖ hϖ using exUnif (k := k)
  have lt (v) := pi_lt adelic_analysis_basis_statement numberFieldPlaces_residueCard_holds (hϖ v)
  choose B hB using fun v => s_order k r v (pv v M.val * ϖ v) (mul_ne_zero (M.isUnit.map (pv v)).ne_zero (ϖ v).ne_zero)
    (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hM.2.1 v)).trans_lt (lt v))
  obtain ⟨C, hC⟩ := s_size k r hr S ⟨_, uS (Finset.mem_singleton_self _)⟩ un
  refine ⟨|C| * ∏ v ∈ S, q v ^ B v, ?_⟩
  rintro f τ N rfl h wa ⟨μ, ε, e⟩
  obtain ⟨o, l, c⟩ := (Growth.s_cond k (Growth.s_lie k)).ex f S (eigen h.2.2)
  have lev : Lev Set.univ M f.φ := fun y g hy => star_injective (by simpa [(nr y hy).2] using (L.typed _).1 h.2.1 y (nr y hy).1 g)
  have cl : InCuspidalClass f f.φ := ⟨f.cusp, (eigen h.2.2).mono fun v ⟨a, s⟩ => ⟨a, s, s⟩, M, ⟨hM.1, hM.2.1, by simp⟩, lev⟩
  rw [show lr (inductionToRat τ) = inductionToRat (lr τ) from GoodFieldModel.s_lrInd ℚ k f _ τ h.2.2 wa] at e
  refine (hC f τ o l μ N ε rfl (fun v hv => h.2.2 v fun c => hv (uS c)) c (eqn_up e)).1.trans (mul_le_mul (le_abs_self C) (Finset.prod_le_prod₀
    (fun v _ => pow_nonneg (zero_le_one.trans (one_le_q v)) _) fun v hv => pow_le_pow_right₀ (one_le_q v) (hB v f S o l _ rfl c hv cl ?_))
    (Finset.prod_nonneg fun v _ => pow_nonneg (zero_le_one.trans (one_le_q v)) _) (abs_nonneg C))
  exact level_mono_of_norm_le _ (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (lt v).le) (Proofs₂.EigenfunctionalExtension.level (adelicAnalysis_aux_three_holds k _) lev).2

theorem cond_sum {ι : Type} [Fintype ι] {c : ι → Sys ℚ} {μ : ι → _} {N : ι → ℝ} {ε : ι → ℂ} {μ' N' ε'} (h : ∀ i, HasFunctionalEquation q (c i) (μ i) (N i) (ε i)) (h' : HasFunctionalEquation q (∑ i, c i) μ' N' ε') : N' = ∏ i, N i := by
  obtain ⟨e, -, Q⟩ := EpsilonFactors₂.EpsQ.primes
  have sum (t : Finset ι) : HasRationalFunctionalEquation ((∑ i ∈ t, c i) ∘ e) (∑ i ∈ t, μ i) (∏ i ∈ t, N i) (∏ i ∈ t, ε i) := by
    induction t using Finset.induction_on with
    | empty => exact eqnApi.zero
    | insert i t n ih => simp only [Finset.sum_insert n, Finset.prod_insert n]; exact eqnApi.add ((Q ..).1 (h i)) ih
  exact (eqnApi.uniq ((Q ..).1 h') (sum _) .rfl).2.2.1

theorem level_bound [Footing] {T : Finset (Pl ℚ)} (ne : T.Nonempty) (un : IsUnramifiedCharacterOff (1 : ℚ) T) (D : ℕ) (K : ℝ) : ∃ j ≥ 2, ∀ (Y : RealIsobaricSum ℚ) γ μ N ε, Has Y γ → Y.rank = D →
    (∀ p ∉ T, Y.HasIsobaricSatakeParameters p (γ p)) → (∀ i, 2 ≤ (Y.f i).n) → HasFunctionalEquation q (lr γ) μ N ε → N ≤ K →
    ∀ i, ∀ p ∈ T, ∀ t : p.adicCompletion ℚ, ‖t‖ < 1 → ∃ φ, InCuspidalClass (Y.f i) φ ∧ HasLevelAlong p (finitePlaceEmbedding p) (t ^ j) φ := by
  have := s_Ra_adelesLocallyCompact ℚ
  choose! C hC using fun m h => s_size ℚ m h T ne un
  obtain ⟨A, A1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ m ≤ D, C m ≤ A := by
    obtain ⟨A, hA⟩ := ((Set.finite_le_nat D).image C).bddAbove
    exact ⟨max 1 A, le_max_left .., fun m h => (hA ⟨m, h, rfl⟩).trans (le_max_right ..)⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A ^ D * K) (one_lt_two (α := ℝ))
  refine ⟨j + 2, by omega, ?_⟩
  rintro Y γ μ' N' ε' hY rfl sat two e le i p hp t ht
  have par (i) : Par (Y.f i) T (FunctorialLifts₂.sat (Y.f i)) := fun v hv => (members hY.1 (sat v hv)).1 i
  have wa (i) : IsWeaklyAutomorphic (FunctorialLifts₂.sat (Y.f i)) := (IsCuspidalSystemOfRank.cuspCondition₂ ⟨_, rfl, par i⟩).wa
  choose μ N ε eq using fun i => epsilonFactors_base_rat.2.2 _ (wa i)
  choose o l c using fun i => (Growth.s_cond ℚ (Growth.s_lie ℚ)).ex (Y.f i) T (eigen (par i))
  rw [(api ℚ).congr γ (∑ i, FunctorialLifts₂.sat (Y.f i)) (hY.2.mono fun v h => by rw [Finset.sum_apply]; exact (members hY.1 h).2), RootPowerSums.lr_sum (api ℚ) _ _ wa] at e
  have sz (i) : ∏ v ∈ T, q v ^ o i v ≤ A * N i := (hC _ (two i) _ _ _ _ _ _ _ rfl (par i) (c i) (eq i)).2.trans
    (mul_le_mul_of_nonneg_right (hA _ (Finset.single_le_sum (f := fun i => (Y.f i).n) (fun _ _ => zero_le) (Finset.mem_univ i))) (eq i).pos.le)
  have q1 (i v) : 1 ≤ q v ^ o i v := one_le_pow₀ (one_le_q v)
  have rk : Y.r ≤ Y.rank := by simpa [RealIsobaricSum.rank] using Finset.card_nsmul_le_sum Finset.univ (fun i => (Y.f i).n) 1 fun i _ => (Y.f i).pos
  have bd : (2 : ℝ) ^ o i p < 2 ^ j :=
    calc (2 : ℝ) ^ o i p ≤ q p ^ o i p := pow_le_pow_left₀ zero_le_two ((numberFieldPlaces_residueCard_holds ℚ).1 p) _
      _ ≤ ∏ v ∈ T, q v ^ o i v := by
        simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.2 hp) (fun v _ => zero_le_one.trans (q1 i v)) fun v _ _ => q1 i v
      _ ≤ ∏ i, A * N i := (sz i).trans (by
        have g (i) : 1 ≤ A * N i := (Finset.one_le_prod₀ fun v _ => q1 i v).trans (sz i)
        simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {i}) (fun i _ => zero_le_one.trans (g i)) fun i _ _ => g i)
      _ ≤ A ^ Y.rank * K := by
        rw [Finset.prod_mul_distrib, ← cond_sum eq e, Finset.prod_const, Finset.card_fin]
        exact mul_le_mul (pow_le_pow_right₀ A1 rk) le e.pos.le (by positivity)
      _ < _ := hj
  obtain ⟨ν, _, s, gs, od⟩ := (c i).fin p hp
  obtain ⟨ϖ, hϖ⟩ := exUnif p
  obtain ⟨a, oa, ⟨φ, cl, lj⟩, -⟩ := order_bounds_level ℚ p ν _ s ϖ (eigen (par i)) gs hϖ
  obtain rfl : a = o i p := Nat.cast_injective (Proofs₂.LocalLevelBoundSimpleVector.ord_uniq oa od)
  have := (pow_lt_pow_iff_right₀ one_lt_two).1 bd
  refine ⟨φ, cl, level_mono_of_norm_le _ ?_ lj⟩
  rw [norm_pow, norm_pow]
  exact (pow_le_pow_of_le_one (norm_nonneg _) ht.le (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) (disc adelic_analysis_basis_statement hϖ ht) _)

end GeneralLinearForms.OneLevel.Level
