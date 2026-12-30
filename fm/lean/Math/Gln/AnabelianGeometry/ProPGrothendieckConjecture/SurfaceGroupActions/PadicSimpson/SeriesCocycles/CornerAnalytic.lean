import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.SeriesCocycleStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.CharacterInversion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem norm_prime_eq_inv₂ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by simpa using norm_zC₂ (p : ℤ_[p])
theorem automorphismCondition_mono {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (h : ∀ s, P s → Q s) : AutomorphismCondition X Q := a.imp fun _ b => ⟨b.1, fun s hs => h s (b.2 s hs)⟩
theorem automorphismCondition_and {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (b : AutomorphismCondition X Q) : AutomorphismCondition X fun s => P s ∧ Q s := by
  obtain ⟨S, f, a⟩ := a
  obtain ⟨T, g, b⟩ := b
  exact ⟨S ∪ T, f.union g, fun s hs => ⟨a s (Fx_antitone (Set.union_subset_union_left _ Set.subset_union_left) hs), b s (Fx_antitone (Set.union_subset_union_left _ Set.subset_union_right) hs)⟩⟩
theorem series_bound_rescale {r M : ℝ} {a : ℂ_[p]} {f : PowerSeries ℂ_[p]} (h : Bd (‖a‖ * r) M f) : Bd r M (PowerSeries.rescale a f) := fun k => by
  rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, mul_comm (‖a‖ ^ k), mul_assoc, ← mul_pow]; exact h k
theorem sv_rescale (a z : ℂ_[p]) (f : PowerSeries ℂ_[p]) : sv (PowerSeries.rescale a f) z = sv f (a * z) := by
  simp only [sv, PowerSeries.coeff_rescale, mul_pow]; exact tsum_congr fun k => by ring
theorem sv_zero_eq_coeff_zero (f : PowerSeries ℂ_[p]) : sv f 0 = f.coeff 0 := by
  rw [sv, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero], pow_zero, mul_one]
theorem coeff_zero_expSeries_mul (u : ℂ_[p]) (f : PowerSeries ℂ_[p]) : (ex u * f).coeff 0 = f.coeff 0 := by simp [PowerSeries.coeff_mul, coeff_expSeries₂]
theorem coeff_one_expSeries_mul (u : ℂ_[p]) (f : PowerSeries ℂ_[p]) : (ex u * f).coeff 1 = f.coeff 1 + u * f.coeff 0 := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_expSeries₂, -PowerSeries.coeff_zero_eq_constantCoeff]
variable {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {l : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1])
include h
theorem additive_character_small_and_unramified : l 1 = 0 ∧ (∀ s ∈ J, ∀ s' ∈ J, l (s * s') = l s + l s') ∧ (∀ δ > 0, AutomorphismCondition X fun s => s ∈ J ∧ ‖l s‖ ≤ δ) ∧
    ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J ∧ l s = 0 := by
  obtain ⟨-, -, -, a, b, c, d⟩ := h
  refine ⟨by simpa using congrFun (congrFun a 0) 1, fun s u s' v => ?_, fun δ e => automorphismCondition_mono (c δ e) fun s u => ⟨u.1, by simpa using u.2 0 1⟩,
    fun V u s v w => ⟨(d V u s v w).1, by simpa using congrFun (congrFun (d V u s v w).2 0) 1⟩⟩
  simpa [add_comm] using congrFun (congrFun (b s u s' v) 0) 1
theorem isUnramifiedContinuousRep_unipotent_two {J' : Subgroup X.Au} (le : J' ≤ J) (g : AutomorphismCondition X (· ∈ J')) (i : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J') (a : ℂ_[p]) :
    IsUnramifiedContinuousRep X t B J' fun s => !![1, a * l s; 0, 1] := by
  obtain ⟨l1, ad, sm, un⟩ := additive_character_small_and_unramified h
  refine ⟨h.1, h.2.1, le.trans h.2.2.1, by simp [l1, Matrix.one_fin_two], fun s u s' v => by simp [ad s (le u) s' (le v), mul_add, add_comm], fun ε e =>
    automorphismCondition_mono (automorphismCondition_and g (sm (ε / (‖a‖ + 1)) (by positivity))) fun s u => ⟨u.1, fun i j => ?_⟩, fun V u s v w => ⟨i V u s v w, by simp [(un V u s v w).2, Matrix.one_fin_two]⟩⟩
  have : ‖a‖ * ‖l s‖ ≤ ε := by
    have := (le_div_iff₀' (by positivity)).1 u.2.2
    nlinarith [norm_nonneg (l s)]
  fin_cases i <;> fin_cases j <;> simp [e.le, this]
variable {c : X.Au → PowerSeries ℂ_[p]} (co : ∀ s ∈ J, ∀ s' ∈ J, c (s * s') = c s + ex (l s) * c s')
include co
theorem seriesCocycle_one_eq_zero : c 1 = 0 := by simpa [(additive_character_small_and_unramified h).1, expSeries_zero₃] using co 1 (one_mem _) 1 (one_mem _)
theorem isUnramifiedContinuousRep_unipotent_three {r : ℝ} (hr : 0 < r) (g : ∀ δ > 0, AutomorphismCondition X fun s => Bd r δ (c s)) (i : ∀ W ∈ X.PP t Bᶜ, ∀ s ∈ J, s • W = W → c s = 0) :
    IsUnramifiedContinuousRep X t B J fun s => !![1, 0, (c s).coeff 0; l s, 1, (c s).coeff 1; 0, 0, 1] := by
  obtain ⟨l1, ad, sm, un⟩ := additive_character_small_and_unramified h
  refine ⟨h.1, h.2.1, h.2.2.1, by simp [l1, seriesCocycle_one_eq_zero h co, Matrix.one_fin_three], fun s u s' v => ?_, fun ε e =>
    automorphismCondition_mono (automorphismCondition_and (sm ε e) (automorphismCondition_and (g ε e) (g (ε * r) (by positivity)))) fun s u => ⟨u.1.1, fun i j => ?_⟩,
    fun V u s v w => ⟨(un V u s v w).1, by simp [(un V u s v w).2, i V u s (un V u s v w).1 w, Matrix.one_fin_three]⟩⟩
  · simp only [ad s u s' v, co s u s' v, map_add, coeff_zero_expSeries_mul, coeff_one_expSeries_mul, Matrix.mul_fin_three]
    congr 1; simp [add_comm, add_left_comm]
  · have a := u.2.1 0
    have b := u.2.2 1
    rw [pow_zero, mul_one] at a
    rw [pow_one, mul_le_mul_iff_left₀ hr] at b
    fin_cases i <;> fin_cases j <;> simp [e.le, a, b, u.1.2, -PowerSeries.coeff_zero_eq_constantCoeff]
theorem corner_analytic_on_disc (hf : FieldNaturality) (an : CornerAnalyticAlongLine) (hp : p ≠ 2) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) {a : ℂ_[p]} (a0 : a ≠ 0) (g : ∀ δ > 0, AutomorphismCondition X fun s => Bd ‖a‖ δ (c s))
    (i : ∀ W ∈ X.PP t Bᶜ, ∀ s ∈ J, s • W = W → c s = 0) {V : X.ValuationRings} (hV : V ∈ X.PP t Bᶜ) : ∃ E M, Bd ‖a‖ M E ∧
    (∀ z : ℂ_[p], ‖z‖ < ‖a‖ → cr X t (fun s => exp (z * l s)) (fun s => sv (c s) z) V = sv E z) ∧
    E.coeff 1 = th X t (fun s => !![1, 0, (c s).coeff 0; l s, 1, (c s).coeff 1; 0, 0, 1]) V 1 2 := by
  obtain ⟨l1, ad, sm, un⟩ := additive_character_small_and_unramified h
  have n0 := norm_pos_iff.2 a0
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have be : ∀ u : ℂ_[p], ‖u‖ * (‖a‖ * p) ≤ 1 → Bd ‖a‖ 1 (ex u) := fun u k => series_bounded_expSeries Fact.out norm_prime_eq_inv₂ n0.le (by rwa [mul_assoc])
  let J' : Subgroup X.Au := ⟨⟨⟨{s | s ∈ J ∧ ‖l s‖ * (‖a‖ * p) ≤ 1 ∧ Bd ‖a‖ 1 (c s)}, fun u v => ⟨mul_mem u.1 v.1, ad _ u.1 _ v.1 ▸ norm_add_mul_le_ultrametric (by positivity) u.2.1 v.2.1,
    co _ u.1 _ v.1 ▸ series_bounded_add n0.le u.2.2 (bd_one_mul n0.le (be _ u.2.1) v.2.2)⟩⟩, one_mem _, by simp [l1], seriesCocycle_one_eq_zero h co ▸ series_bounded_zero zero_le_one⟩, fun {s} u => by
      have e1 := ad _ (inv_mem u.1) _ u.1
      have e2 := co _ (inv_mem u.1) _ u.1
      rw [inv_mul_cancel, l1, eq_comm, add_eq_zero_iff_eq_neg] at e1
      rw [inv_mul_cancel, seriesCocycle_one_eq_zero h co, eq_comm, add_eq_zero_iff_eq_neg] at e2
      have k : ‖l s⁻¹‖ * (‖a‖ * p) ≤ 1 := by rw [e1, norm_neg]; exact u.2.1
      exact ⟨inv_mem u.1, k, e2 ▸ series_bounded_neg (bd_one_mul n0.le (be _ k) u.2.2)⟩⟩
  have h' := isUnramifiedContinuousRep_unipotent_two h (J' := J') (fun _ u => u.1) (automorphismCondition_mono (automorphismCondition_and (sm (1 / (‖a‖ * p)) (by positivity)) (g 1 one_pos)) fun s u =>
    ⟨u.1.1, (le_div_iff₀ (by positivity)).1 u.1.2, u.2⟩) (fun W u s v w => ⟨(un W u s v w).1, by simp [(un W u s v w).2],
      i W u s (un W u s v w).1 w ▸ series_bounded_zero zero_le_one⟩) a
  have co' : ∀ s ∈ J', ∀ s' ∈ J', PowerSeries.rescale a (c (s * s')) = PowerSeries.rescale a (c s) + ex (a * l s) * PowerSeries.rescale a (c s') := fun s u s' v => by
    rw [co s u.1 s' v.1, map_add, map_mul, growth_rescale_ex, mul_comm a]
  have g' : ∀ δ > 0, AutomorphismCondition X fun s => Bd 1 δ (PowerSeries.rescale a (c s)) := fun δ e => automorphismCondition_mono (g δ e) fun s u => series_bound_rescale (by rwa [mul_one])
  have i' : ∀ W ∈ X.PP t Bᶜ, ∀ s ∈ J', s • W = W → PowerSeries.rescale a (c s) = 0 := fun W u s v w => by rw [i W u s v.1 w, map_zero]
  obtain ⟨E, M, b, v, e⟩ := an p X hp t B J' _ h' (fun _ u => hJ u.1) (fun s u => by rw [norm_mul, mul_comm ‖a‖, mul_assoc]; exact u.2.1) V hV
    (fun s => PowerSeries.rescale a (c s)) (fun s u => ⟨series_bound_rescale (by rw [mul_one]; exact u.2.2), co' s u⟩) g' i'
  refine ⟨PowerSeries.rescale a⁻¹ E, M, series_bound_rescale (by rwa [norm_inv, inv_mul_cancel₀ n0.ne']), fun z hz => ?_, ?_⟩
  · rw [sv_rescale]
    refine Eq.trans ?_ (v (a⁻¹ * z) (by rwa [norm_mul, norm_inv, inv_mul_lt_one₀ n0]))
    congr 1 <;> ext s
    · congr 1; field_simp
    · exact ((sv_rescale a _ _).trans (by rw [mul_inv_cancel_left₀ a0])).symm
  · have := (hf p X hp t B J 3 _ (isUnramifiedContinuousRep_unipotent_three h co n0 g i) V hV).1 J' 3 _ !![1, 0, 0; 0, a, 0; 0, 0, 1] (isUnramifiedContinuousRep_unipotent_three h' co' one_pos g' i')
      ⟨∅, Set.finite_empty, fun s _ => by simp [PowerSeries.coeff_rescale, -PowerSeries.coeff_zero_eq_constantCoeff]⟩
    have := congrFun (congrFun this 1) 2
    rw [PowerSeries.coeff_rescale, e, pow_one, inv_mul_eq_iff_eq_mul₀ a0]
    simpa [Matrix.mul_apply, Fin.sum_univ_three, -PowerSeries.coeff_zero_eq_constantCoeff, -PowerSeries.coeff_rescale] using this.symm
end
end ProPGrothendieck.PadicSimpsonCocycles
