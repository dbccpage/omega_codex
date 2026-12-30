import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.AnalyticGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.UniversalCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h n : ℕ} {x : Ix h → Y.Q} {l : Y.Q → ℂ_[p]}
variable (l n) in
def isValueSeriesSum (F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]) : Prop := ∃ (I : Type) (_ : Fintype I) (a : I → O) (f : I → ℂ_[p]⟦X⟧), (∀ k, MpB (p ^ n) (f k)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → F z ψ = ∑ k, ψ.1 (a k) * sv (f k) z
theorem exists_series_sum_of_isValueSeriesSum (hb : IsBoundedHom O l) {I : Type} [Fintype I] {A : I → O} (hA : ∀ u : O, ∃ (b : _) (v : O), ∀ ψ : CharacterSpace₂ p O, ψ.1 u = ψ.1 (A b) * ψ.1 v ^ p ^ (n + 2)) {F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]} (H : isValueSeriesSum n l F) :
    ∃ g : I → ℂ_[p]⟦X⟧, (∀ b, MpB (p ^ n) (g b)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → F z ψ = ∑ b, ψ.1 (A b) * sv (g b) z := by
  classical
  obtain ⟨s, _, a, f, bd, e⟩ := H
  choose b v hv using fun k => hA (a k)
  have p1 := rw_p1 (p := p)
  have m : ∀ k, MpB (p ^ n) (ex ((p : ℂ_[p]) ^ (n + 2) * l (v k))) := fun k => boundedBeyondRadius_expSeries (R := p ^ (n + 1)) (by positivity) (pow_lt_pow_right₀ p1 n.lt_succ_self) (by
    rw [norm_mul, norm_pow, padicComplex_norm_prime₆]
    calc _ = ‖l (v k)‖ := by rw [inv_pow]; field_simp; ring
      _ ≤ 1 := hb.2 _ (v k).2)
  have m' := fun k => boundedBeyondRadius_mul (by positivity) (m k) (bd k)
  refine ⟨fun c => ∑ k with b k = c, ex ((p : ℂ_[p]) ^ (n + 2) * l (v k)) * f k, fun c => boundedBeyondRadius_sum (by positivity) _ fun k _ => m' k, fun z ψ o => ?_⟩
  rw [e z ψ o, ← Finset.sum_fiberwise Finset.univ b]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [seriesValue_sum o.1 _ fun k _ => m' k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [seriesValue_mul₂ o.1 (m k) (bd k), mp_ex, hv, o.2 _ (v k).2, (Finset.mem_filter.1 hk).2, mul_assoc, mul_left_comm z, mul_assoc _ z]
theorem valueSeriesSum_uniform_limit (sy : Y.IsSurfaceSystemOf O x) (hb : IsBoundedHom O l) (e1 : ∀ d : Ix h → ℂ_[p], (∀ i, ‖d i - 1‖ < 1) ↔ ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d) (ch : SubgroupLayerCondition O) {F : ℕ → ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]} {φ : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]}
    (H : ∀ k, isValueSeriesSum n l (F k)) {ε : ℕ → ℝ} (an : Antitone ε) (t : Tendsto ε atTop (nhds 0)) (B : ∀ k z ψ, IsExponentialOnLine l n z ψ → ‖F k z ψ - φ z ψ‖ ≤ ε k) :
    ∃ (I : Type) (_ : Fintype I) (A : I → O) (g : I → ℂ_[p]⟦X⟧), (∀ b, ∃ M, Bd (p ^ n) M (g b)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z‖ < p ^ n → φ z ψ = ∑ b, ψ.1 (A b) * sv (g b) z := by
  have p0 : (0 : ℝ) < p ^ n := pow_pos (one_pos.trans rw_p1) n
  obtain ⟨A, a1, a2⟩ := exists_digit_expansion_characters sy ch (n + 2)
  choose g bd e using fun k => exists_series_sum_of_isValueSeriesSum hb a2 (H k)
  obtain ⟨C, hC⟩ : ∃ C, C = ((p : ℝ) ^ (n + 2)) ^ Fintype.card (Ix h) := ⟨_, rfl⟩
  have nr : ‖((p : ℂ_[p]) ^ n)⁻¹‖ = p ^ n := by rw [norm_inv, norm_pow, padicComplex_norm_prime₆, inv_pow, inv_inv]
  have c : ∀ b k j, k ≤ j → Bd (p ^ n) (C * ε k) (g k b - g j b) := fun b k j le => by
    obtain ⟨R, hR, N, w⟩ := boundedBeyondRadius_sub p0.le (bd k b) (bd j b)
    have := mp_max w (nr.trans_lt hR) fun y hy => p1_inv sy hb e1 (hy.trans nr.le) (fun b => sv (g k b - g j b) y) (M := ε k) (fun χ o => by
      have := SurfaceGroupOuterActions.A.padicComplex_norm_sub_le_of_le₂ (B k y χ o) ((B j y χ o).trans (an le))
      rw [sub_sub_sub_cancel_right, e k y χ o, e j y χ o, ← Finset.sum_sub_distrib] at this
      simpa only [seriesValue_sub o.1 (bd k _) (bd j _), mul_sub, a1] using this) b
    rwa [nr, ← hC] at this
  have t' : Tendsto (fun k => C * ε k) atTop (nhds 0) := by simpa using t.const_mul C
  choose G hG using fun b i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => coeff i (g k b)) (fun k => C * ε k / (p ^ n) ^ i)
    (fun k j le => by rw [dist_eq_norm, ← map_sub, le_div_iff₀ (by positivity)]; exact c b k j le i) (by simpa using t'.div_const _))
  have d : ∀ b k, Bd (p ^ n) (C * ε k) (g k b - .mk (G b)) := fun b k i => by
    rw [map_sub, coeff_mk]
    exact le_of_tendsto (((hG b i).const_sub _).norm.mul_const _) ((eventually_ge_atTop k).mono fun j le => by simpa only [map_sub] using c b k j le i)
  have f : ∀ b, ∃ M, Bd (p ^ n) M (.mk (G b)) := fun b => by
    obtain ⟨R, hR, N, w⟩ := bd 0 b
    exact ⟨_, by simpa using series_bounded_sub p0.le (series_bounded_mono w p0.le hR.le (le_max_left N (C * ε 0))) (series_bounded_mono (d b 0) p0.le le_rfl (le_max_right _ _))⟩
  refine ⟨_, inferInstance, A, _, f, fun z ψ o hz => tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => B k z ψ o) t)) ?_⟩
  simp only [fun k => e k z ψ o]
  refine tendsto_finsetSum _ fun b _ => (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t')).const_mul _
  rw [← seriesValue_sub le_rfl (boundedBeyondRadius_mono (bd k b) o.1) (overconvergent_of_bound (f b).choose_spec hz)]
  exact mp_le (d b k) o.1
theorem exists_bounded_germ_at_one (hl : IsBoundedHom O l) {φ : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]}
    (h : ∀ n : ℕ, ∃ (I : Type) (_ : Fintype I) (A : I → O) (g : I → ℂ_[p]⟦X⟧), (∀ b, ∃ M, Bd (p ^ n) M (g b)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z‖ < p ^ n → φ z ψ = ∑ b, ψ.1 (A b) * sv (g b) z) :
    ∃ f ∈ ExponentialSumRing (Set.range l), (∃ M, Bd (p : ℝ)⁻¹ M f) ∧ ∀ z (ψ : CharacterSpace₂ p O), ‖z‖ < (p : ℝ)⁻¹ → (∀ u ∈ O, ψ.1 u = exp (z * l u)) → φ z ψ = sv f z := by
  have p1 := rw_p1 (p := p)
  have G : ∀ R : ℝ, ∃ (s : ℕ) (a : Fin s → Set.range l) (f : Fin s → ℂ_[p]⟦X⟧) (M : ℝ), (∀ k, Bd R M (f k)) ∧ (∃ M, Bd (p : ℝ)⁻¹ M (∑ k, ex (a k).1 * f k)) ∧
      ∀ z (ψ : CharacterSpace₂ p O), ‖z‖ < (p : ℝ)⁻¹ → (∀ u ∈ O, ψ.1 u = exp (z * l u)) → φ z ψ = sv (∑ k, ex (a k).1 * f k) z := fun R => by
    obtain ⟨n, n2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop |R|).exists
    obtain ⟨I, _, a, f, b, h⟩ := h n
    choose M b using b
    let ι := (Fintype.equivFin I).symm
    have r2 : (p : ℝ)⁻¹ ≤ p ^ n := (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
    obtain ⟨N, hN⟩ := Finite.exists_le M
    have b' : ∀ k (ρ : ℝ), 0 ≤ ρ → ρ ≤ p ^ n → Bd ρ |N| (f k) := fun k ρ a b'' => series_bounded_mono (b k) a b'' ((hN k).trans (le_abs_self _))
    have b2 : ∀ k, Bd (p : ℝ)⁻¹ |N| (ex (l (a k)) * f k) := fun k => bd_one_mul (by positivity) (coeff_bound_exp_of_isBoundedHom hl (a k).2) (b' k _ (by positivity) r2)
    refine ⟨_, fun k => ⟨l (a (ι k)), _, rfl⟩, fun k => f (ι k), |N|, fun k i => le_trans (by rw [← abs_pow]; gcongr; exact le_abs_self _) (b' (ι k) _ (abs_nonneg R) n2 i),
      ⟨_, series_bounded_sum _ _ (by positivity) (abs_nonneg N) fun k _ => b2 (ι k)⟩, fun z ψ hz e => ?_⟩
    rw [h z ψ ⟨hz.le.trans r2, fun u hu => ?_⟩ (hz.trans_le r2), seriesValue_sum le_rfl _ fun k _ => overconvergent_of_bound (b2 (ι k)) hz, ← ι.sum_comp]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mp_mul (coeff_bound_exp_of_isBoundedHom hl (a _).2) (b' _ _ (by positivity) r2) hz, mp_ex, e _ (a _).2]
    · rw [e u hu, (map_pow_and_exp_pow_of_isBoundedHom hl hz hu _).2, (map_pow_and_exp_pow_of_isBoundedHom hl hz hu _).1]
      congr 1; push_cast; ring
  obtain ⟨_, _, _, _, -, g⟩ := G 0
  refine ⟨_, Subring.subset_closure fun R => ?_, g⟩
  obtain ⟨s, a, f', M, b, ⟨_, b'⟩, g'⟩ := G R
  refine ⟨s, a, f', M, b, mp_ident g.1.choose_spec b' (by positivity) (ε := (p : ℝ)⁻¹) (by positivity) fun z hz => ?_⟩
  obtain ⟨ψ, e⟩ := exists_character_eq_exp_mul_boundedHom hl hz
  rw [← g.2 z ψ hz e, g' z ψ hz e]
theorem isValueSeriesSum_bz_kc (qe : CharacterDiscOfFreeGroup) (S : NodalCurveWithGroup p Y.Q Y.g) (hx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (hl : IsBoundedHom O l) {X : ClosedCurveField p} (A : Cu X Y.Q) (i j) (V : A.P) : isValueSeriesSum n l fun _ (ψ : CharacterSpace₂ p O) => A.bz ψ.1 (kc O x i ψ.1 j) V := by
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  let U : OpenSubgroup Y.Q := ⟨O, hx.1⟩
  let O' : OpenNormalSubgroup Y.Q := ⟨U, ⟨fun n m g => (ch (MulAut.conj g) (show Continuous fun x => g * x * g⁻¹ by fun_prop) n).2 m⟩⟩
  have m' : IsUnramifiedContinuousMap X A.t A.B (co_sub A.mp O) A.π := co_mp A.mp U (q := id) continuousOn_id fun _ _ _ _ => rfl
  have k := fun ψ : CharacterSpace₂ p O => kc_cocycle_and_comp_eq_kv qe S hx ch ψ.2.1 i j
  obtain ⟨F, φ, a1, a2⟩ := pullbackFamilyExists_of_formRules co_holds p X _ _ _ Y S _ m' O' h x hx (fun s hs => hs.2) _ i j V (norm_comp_generators_le_one_of_hb hx hl)
  obtain ⟨a', c, ei⟩ := exists_iv_eq_sum_character_values (p := p) (generator_mem_subgroup₄ hx) n
  refine ⟨_, inferInstance, a', fun k => c • tr p (l ∘ x) n (k ·) F, fun k => boundedBeyondRadius_smul c ((a1 n).1 _), fun z ψ ov => ?_⟩
  refine (a2 _ _ (k ψ).1 (k ψ).2).symm.trans (((a1 n).2 z _ (ov_comp_of_ow hx ov)).trans ((ei _ _ ψ.2.1).trans ?_))
  simp only [mp_smul, mul_assoc]
theorem isValueSeriesSum_difference_quotient {B : (Y.Q → ℂ_[p]) → ℂ_[p]} (H : ∀ l, IsBoundedHom O l → isValueSeriesSum n l fun _ (ψ : CharacterSpace₂ p O) => B ψ.1) (hl : IsBoundedHom O l) {μ : Y.Q → ℂ_[p]} (hm : IsBoundedHom O μ) {ε : ℂ_[p]} (he : ‖ε‖ * p ^ (n + 2) ≤ 1) (c : ℂ_[p]) :
    isValueSeriesSum n l fun z (ψ : CharacterSpace₂ p O) => c * (B (fun u => ψ.1 u * exp (ε * z * μ u)) - B ψ.1) := by
  have p1 := rw_p1 (p := p)
  have e1 : ‖ε‖ ≤ 1 := (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ p1.le)).trans he
  have n1 : ∀ u ∈ O, ‖ε * μ u‖ ≤ ‖ε‖ := fun u hu => (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (hm.2 u hu))
  obtain ⟨I, _, a, f, b, e⟩ := H l hl
  obtain ⟨I', _, a', f', b', e'⟩ := H _ ⟨twistedCocycle_mul_add hm.1 hl.1 ε, fun u hu => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((n1 u hu).trans e1) (hl.2 u hu))⟩
  have m : ∀ k, MpB (p ^ n) (ex (ε * μ (a' k))) := fun k => boundedBeyondRadius_expSeries (R := p ^ (n + 1)) (by positivity) (pow_lt_pow_right₀ p1 n.lt_succ_self) (by
    rw [mul_assoc, ← pow_succ]; exact le_trans (by gcongr; exact n1 _ (a' k).2) he)
  refine ⟨_, inferInstance, Sum.elim a a', Sum.elim (fun k => (-c) • f k) fun k => c • (ex (ε * μ (a' k)) * f' k), by
    rintro (k | k)
    exacts [boundedBeyondRadius_smul _ (b k), boundedBeyondRadius_smul _ (boundedBeyondRadius_mul (by positivity) (m k) (b' k))], fun z ψ o => ?_⟩
  have hz : ‖ε * z‖ < (p : ℝ)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (by positivity), norm_mul]
    have : ‖ε‖ * ‖z‖ * p * p ≤ 1 := le_trans (by have := o.1; rw [pow_add, pow_two, ← mul_assoc, ← mul_assoc]; gcongr) he
    by_contra c
    nlinarith
  obtain ⟨χ, hχ⟩ := exists_character_eq_mul_exp hm ψ hz
  have := e' z χ ⟨o.1, fun u hu => by
    rw [hχ, mul_pow, o.2 u hu, (map_pow_and_exp_pow_of_isBoundedHom hm hz hu _).2, (map_pow_and_exp_pow_of_isBoundedHom hm hz hu _).1, mul_add, ((ex_holds₂ p ℂ_[p] Y.odd norm_one.le).1 _ _ (norm_prime_pow_mul_mul_le_inv o.1 ((n1 u hu).trans e1)) (norm_prime_pow_mul_mul_le_inv o.1 (hl.2 u hu))).2.2 (Commute.all _ _), mul_comm]
    congr 2; push_cast; ring⟩
  dsimp only at this e ⊢
  rw [← funext hχ, this, e z ψ o, Fintype.sum_sum_type, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr, mp_smul, seriesValue_mul₂ o.1 (m _) (b' _), mp_ex, hχ]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> ring_nf
end ProPGrothendieck.HyperbolicCurves
