import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.LevelRingComplete

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} {φ : CharacterSpace₂ p O → ℂ_[p]} {ζ : CharacterSpace₂ p O}
theorem p1_germ (hl : IsBoundedHom O l) (h : ∀ n : ℕ, ∃ (I : Type) (_ : Fintype I) (A : I → O) (g : I → ℂ_[p]⟦X⟧), (∀ b, ∃ M, Bd (p ^ n) M (g b)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z‖ < p ^ n → φ ψ = ∑ b, ψ.1 (A b) * sv (g b) z)
    (t : Tr ζ) (R : ℝ) : ∃ (s : ℕ) (a : Fin s → l '' O) (f : Fin s → ℂ_[p]⟦X⟧) (M : ℝ), (∀ k, Bd R M (f k)) ∧ IsGermAt l ζ φ (∑ k, ex (a k).1 * f k) := by
  have p1 := rw_p1 (p := p)
  obtain ⟨m, t⟩ := t
  obtain ⟨n, n1, n2⟩ := ((eventually_ge_atTop m).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop |R|)).exists
  obtain ⟨I, _, a, f, b, h⟩ := h n
  choose M b using b
  let ι := (Fintype.equivFin I).symm
  have r2 : (p : ℝ)⁻¹ ≤ p ^ n := (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
  obtain ⟨N, hN⟩ := Finite.exists_le fun k => ‖ζ.1 (a k)‖ * M k
  have b' : ∀ k (ρ : ℝ), 0 ≤ ρ → ρ ≤ p ^ n → Bd ρ |N| (ζ.1 (a k) • f k) := fun k ρ a b'' => series_bounded_mono (series_bounded_smul _ (b k)) a b'' ((hN k).trans (le_abs_self _))
  have b2 : ∀ k, Bd (p : ℝ)⁻¹ |N| (ex (l (a k)) * ζ.1 (a k) • f k) := fun k => bd_one_mul (by positivity) (coeff_bound_exp_of_isBoundedHom hl (a k).2) (b' k _ (by positivity) r2)
  refine ⟨_, fun k => ⟨l (a (ι k)), _, (a (ι k)).2, rfl⟩, fun k => ζ.1 (a (ι k)) • f (ι k), |N|, fun k i => le_trans (by rw [← abs_pow]; gcongr; exact le_abs_self _) (b' (ι k) _ (abs_nonneg R) n2 i),
    ⟨_, series_bounded_sum _ _ (by positivity) (abs_nonneg N) fun k _ => b2 (ι k)⟩, fun z ψ hz e => ?_⟩
  rw [h z ψ ⟨hz.le.trans r2, fun u hu => ?_⟩ (hz.trans_le r2), seriesValue_sum le_rfl _ fun k _ => overconvergent_of_bound (b2 (ι k)) hz, ← ι.sum_comp]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mp_mul (coeff_bound_exp_of_isBoundedHom hl (a _).2) (b' _ _ (by positivity) r2) hz, mp_smul, mp_ex, e _ (a _).2]; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le n1
    rw [e u hu, mul_pow, (map_pow_and_exp_pow_of_isBoundedHom hl hz hu _).2, (map_pow_and_exp_pow_of_isBoundedHom hl hz hu _).1, add_assoc, pow_add p, pow_mul, t u hu, one_pow, one_mul]
    congr 1; push_cast; ring
theorem p1_root (m : ℕ) : ∃ δ < (1 : ℝ), ∀ u : ℂ_[p], ‖u ^ p ^ m - 1‖ ≤ (p : ℝ)⁻¹ → ‖u - 1‖ ≤ δ := by
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ rw_p1
  have q := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  have d := Real.rpow_inv_natCast_pow (x := (p : ℝ)⁻¹) (by positivity) q
  have d0 : 0 ≤ (p : ℝ)⁻¹ ^ ((p ^ m : ℕ) : ℝ)⁻¹ := by positivity
  generalize (p : ℝ)⁻¹ ^ ((p ^ m : ℕ) : ℝ)⁻¹ = δ at d d0
  refine ⟨δ, lt_of_pow_lt_pow_left₀ (p ^ m) zero_le_one (by rwa [d, one_pow]), fun u H => le_of_pow_le_pow_left₀ q d0 ?_⟩
  let R : Subring ℂ_[p] := (NormedField.valuation (K := ℂ_[p])).integer
  have h1 : ‖u - 1‖ ≤ 1 := (rw_root m (H.trans_lt p1)).le
  obtain ⟨y, rfl⟩ : ∃ y, u = y + 1 := ⟨u - 1, by ring⟩
  rw [add_sub_cancel_right] at h1 ⊢
  have hu : y ∈ R := h1
  obtain ⟨r, hr⟩ := (Commute.all (⟨_, hu⟩ : R) 1).exists_add_pow_prime_pow_eq (Fact.out : p.Prime) m
  have e : y ^ p ^ m = ((y + 1) ^ p ^ m - 1) - p * ((⟨y, hu⟩ * r : R) : ℂ_[p]) := by
    have := congrArg R.subtype hr
    simp at this
    simp [this]; ring
  have b : ‖((⟨y, hu⟩ * r : R) : ℂ_[p])‖ ≤ 1 := (show ∀ w : R, ‖(w : ℂ_[p])‖ ≤ 1 from fun w => w.2) _
  rw [d, ← norm_pow, e]
  refine SurfaceGroupOuterActions.A.padicComplex_norm_sub_le_of_le₂ H ?_
  rw [norm_mul, padicComplex_norm_prime₆]
  exact mul_le_of_le_one_right (by positivity) b
end
theorem p1_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (rj : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows) : ProPGrothendieck.HyperbolicCurves.P1 := by
  intro p _ Y S O h x sy ch κ sm
  have p1 := rw_p1 (p := p)
  have p0 := (SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).1
  refine ⟨fun l i j hb u m ζ t => ?_, fun δ d => (differenceQuotient_sub_log_rate_le sy ch δ d).imp fun M H κ' s ψ c z w u m k => (H κ κ' sm s ψ c z w u m k).imp_left fun a => Eq.trans_le ?_ a⟩
  swap
  · rw [← mul_inv_cancel_left₀ (pow_ne_zero k p0) (_ - c u), ← mul_sub, norm_mul, norm_pow, padicComplex_norm_prime₆, inv_mul_cancel_left₀ (pow_ne_zero k p0), two_mul, pow_add, inv_pow]
    field_simp
  obtain ⟨e1, -, e3⟩ := hB.1 p Y S O h x sy ch
  have la := (rj p Y S O h x sy ch S.X ⟨S.t, S.B, S.X.PointwiseFixingSubgroup (insert S.t S.X.ConstantField₃), 1, ⟨S.tr, S.fin.1, Fx_le_Fx_of_subset (Set.subset_insert _ _), rfl, fun _ _ _ _ => (mul_one _).symm,
    fun _ _ => ⟨{S.t}, Set.finite_singleton _, fun _ a => ⟨a, fun i => i.elim0⟩⟩, fun _ _ _ a _ => ⟨a, rfl⟩⟩, Fx_le_Fx_of_subset (by simp), S.fin.2, fun _ _ _ _ => (mul_one _).symm,
    fun N => ⟨∅, Set.finite_empty, fun _ _ => N.one_mem⟩, fun _ _ _ _ _ => rfl⟩ i j).1
  have kz : ∀ ψ : CharacterSpace₂ p O, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 (kc O x i ψ.1 j) ∧ ∀ u ∈ O, ‖kc O x i ψ.1 j u‖ ≤ 1 := fun ψ => by
    obtain ⟨c, c1, c2, c3⟩ := (e3 ψ.1 (kv i j (ψ.1 ∘ x - 1)) ψ.2.1).2 ((symplecticForm_koszulVector _ _ i j).trans (by ring))
    have k := Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c ∧ c ∘ x = kv i j (ψ.1 ∘ x - 1)) ⟨c, c1, c2⟩
    refine ⟨k.1, fun u m => (congrArg _ ((((systemsCocyclesSecondHomology_holds p Y O).2 h x sy).2.2.1 _ _ _ _ k.1 c1 rfl).2 (k.2.trans c2.symm) m)).trans_le ((c3 u m).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_))⟩
    have : ∀ i j, ‖(ψ.1 (x i) - 1) * standardSymplecticMatrix₃ j a‖ ≤ 1 := fun i j => (norm_mul _ _).trans_le (mul_le_one₀ ((e1 _).2 ⟨ψ, rfl⟩ i).le (norm_nonneg _) (by
      rcases j with j | j <;> simp only [standardSymplecticMatrix₃, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, norm_neg, Pi.single_apply] <;> split_ifs <;> simp))
    exact SurfaceGroupOuterActions.A.padicComplex_norm_sub_le_of_le₂ (this i j) (this j i)
  have km : ∀ k : ℕ, (κ ^ k) u ∈ O := fun k => by
    induction k with
    | zero => exact m
    | succ k a => rw [pow_succ']; exact (sm.2.1 _).2 a
  have G := p1_germ (φ := fun ψ : CharacterSpace₂ p O => lg κ (kc O x i ψ.1 j) u) hb (fun n => by
    obtain ⟨δ, d, hδ⟩ := p1_root (p := p) (n + 2)
    obtain ⟨M, H⟩ := differenceQuotient_sub_log_rate_le sy ch δ d
    refine levelRing_limit_eq_sum_character_mul_series sy hb e1 ch (fun k => (AnalyticFunctionAlgebra₂ p O).smul_mem (sub_mem (la _ (km (p ^ k))) (la u m)) ((p : ℂ_[p]) ^ k)⁻¹) (ε := fun k => |M| * (p : ℝ)⁻¹ ^ k)
      (fun a b c => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ p1.le) c) (abs_nonneg M))
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).const_mul |M|) fun k z ψ o => ?_
    rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
    refine (H κ κ sm sm _ _ (kz ψ).1 (fun v a => ⟨hδ _ ?_, (kz ψ).2 v a⟩) u m k).1.trans (le_abs_self M)
    rw [o.2 v a, exp_norm ex_holds₂ Y.odd norm_one.le (norm_prime_pow_mul_mul_le_inv o.1 (hb.2 v a))]
    exact norm_prime_pow_mul_mul_le_inv o.1 (hb.2 v a)) t
  obtain ⟨_, _, _, _, -, g⟩ := G 0
  refine ⟨_, Subring.subset_closure fun R => ?_, g⟩
  obtain ⟨s, a, f', M, b, g'⟩ := G R
  exact ⟨s, a, f', M, b, gj_unique hb g g'⟩
end ProPGrothendieck.HyperbolicCurves
