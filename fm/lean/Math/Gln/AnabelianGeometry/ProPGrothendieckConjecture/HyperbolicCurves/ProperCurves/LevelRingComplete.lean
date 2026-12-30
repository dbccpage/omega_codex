import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Digits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.AnalyticCharacterSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.LinePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h n : ℕ} {x : Ix h → Y.Q} {l : Y.Q → ℂ_[p]} (sy : Y.IsSurfaceSystemOf O x) (hb : IsBoundedHom O l)
  (e1 : ∀ d : Ix h → ℂ_[p], (∀ i, ‖d i - 1‖ < 1) ↔ ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d)
include sy hb e1
theorem p1_ex {z : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (d : Ix h → ℂ_[p]) (hd : ∀ i, d i ^ p ^ (n + 2) = exp (p ^ (n + 2) * z * l (x i))) : ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d ∧ IsExponentialOnLine l n z ψ := by
  have hp := Y.odd
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, w, e, -⟩ := sy; rw [e]; exact (w i).2
  have b := fun u hu => norm_prime_pow_mul_mul_le_inv hz (hb.2 u hu)
  have w := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  obtain ⟨ψ, e⟩ := (e1 d).1 fun i => rw_root (n + 2) (by
    rw [hd, exp_norm ex_holds₂ hp norm_one.le (b _ (xO i))]; exact (b _ (xO i)).trans_lt (inv_lt_one_of_one_lt₀ rw_p1))
  have c : ContinuousOn (exp : ℂ_[p] → ℂ_[p]) {y | ‖y‖ ≤ (p : ℝ)⁻¹} :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by simp [dist_eq_norm, (w s t hs ht).2.1]).continuousOn
  refine ⟨ψ, e, hz, (((systemsCocyclesSecondHomology_holds p Y O).2 h x sy).2.2.1 (fun u => ψ.1 u ^ p ^ (n + 2)) 0 (fun u => exp (p ^ (n + 2) * z * l u)) 0 ⟨ψ.2.1.1.pow _, continuousOn_const, by simp [ψ.2.1.2.2.1],
    fun u hu v hv => ⟨by simp only [(ψ.2.1.2.2.2 u hu v hv).1, mul_pow], by simp⟩⟩ ⟨c.comp (continuousOn_const.mul hb.1.2.1) b, continuousOn_const, by simp [twistedCocycle_apply_one₂ hb.1],
    fun u hu v hv => ⟨?_, by simp⟩⟩ (funext fun i => ?_)).1⟩
  · dsimp only
    rw [(hb.1.2.2.2 u hu v hv).2, Pi.one_apply, one_mul, mul_add, (w _ _ (b u hu) (b v hv)).2.2 (Commute.all _ _)]
  · exact (congrArg (· ^ _) (congrFun e i)).trans (hd i)
theorem p1_inv {z : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (c : (Ix h → Fin (p ^ (n + 2))) → ℂ_[p]) {M : ℝ}
    (H : ∀ ψ : CharacterSpace₂ p O, IsExponentialOnLine l n z ψ → ‖∑ b, (∏ i, ψ.1 (x i) ^ (b i : ℕ)) * c b‖ ≤ M) (a) : ‖c a‖ ≤ ((p : ℝ) ^ (n + 2)) ^ Fintype.card (Ix h) * M := by
  have q0 : 0 < p ^ (n + 2) := pow_pos (Fact.out : p.Prime).pos _
  have p1 := rw_p1 (p := p)
  have : NeZero ((p ^ (n + 2) : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 q0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (n + 2))
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (exp (p ^ (n + 2) * z * l (x i))) q0
  obtain ⟨ψ, e, -⟩ := p1_ex sy hb e1 hz d hd
  have d1 : ∀ i, ‖d i‖ = 1 := fun i => by
    have := (e1 d).2 ⟨ψ, e⟩ i
    rw [← sub_add_cancel (d i) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using this.ne), norm_one, max_eq_right this.le]
  have := norm_coeff_le_of_fourier_sum_le (M := M) q0 hω (fun b => (∏ i, d i ^ (b i : ℕ)) * c b) (fun j => by
    obtain ⟨χ, e, o⟩ := p1_ex sy hb e1 hz (fun i => ω ^ (j i : ℕ) * d i) fun i => by
      rw [mul_pow, pow_right_comm, hω.pow_eq_one, one_pow, one_mul, hd]
    have e' : ∀ i, χ.1 (x i) = ω ^ (j i : ℕ) * d i := congrFun e
    simpa only [e', mul_pow, Finset.prod_mul_distrib, mul_assoc] using H χ o) a
  simp only [norm_mul, norm_prod, norm_pow, d1, one_pow, Finset.prod_const_one, one_mul, Nat.cast_pow, padicComplex_norm_prime₆, inv_pow] at this
  rwa [inv_mul_le_iff₀ (by positivity)] at this
omit sy e1 in
theorem p1_nf {I : Type} [Fintype I] {A : I → O} (hA : ∀ u : O, ∃ (b : _) (v : O), ∀ ψ : CharacterSpace₂ p O, ψ.1 u = ψ.1 (A b) * ψ.1 v ^ p ^ (n + 2)) {F : CharacterSpace₂ p O → ℂ_[p]} (H : F ∈ AnalyticFunctionAlgebra₂ p O) :
    ∃ g : I → ℂ_[p]⟦X⟧, (∀ b, MpB (p ^ n) (g b)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → F ψ = ∑ b, ψ.1 (A b) * sv (g b) z := by
  classical
  obtain ⟨_, W⟩ := wt_zero_of_mem_la hb H
  obtain ⟨s, a, f, R, M, hR, bd, e⟩ := W n
  replace bd := fun k => overconvergent_of_bound (bd k) hR
  choose b v hv using fun k => hA (a k)
  have p1 := rw_p1 (p := p)
  have m : ∀ k, MpB (p ^ n) (ex ((p : ℂ_[p]) ^ (n + 2) * l (v k))) := fun k => boundedBeyondRadius_expSeries (R := p ^ (n + 1)) (by positivity) (pow_lt_pow_right₀ p1 n.lt_succ_self) (by
    rw [norm_mul, norm_pow, padicComplex_norm_prime₆]
    calc _ = ‖l (v k)‖ := by rw [inv_pow]; field_simp; ring
      _ ≤ 1 := hb.2 _ (v k).2)
  have m' := fun k => boundedBeyondRadius_mul (by positivity) (m k) (bd k)
  refine ⟨fun c => ∑ k with b k = c, ex ((p : ℂ_[p]) ^ (n + 2) * l (v k)) * f k, fun c => boundedBeyondRadius_sum (by positivity) _ fun k _ => m' k, fun z ψ o => ?_⟩
  rw [(e z ψ o).1, ← Finset.sum_fiberwise Finset.univ b]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [seriesValue_sum o.1 _ fun k _ => m' k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [seriesValue_mul₂ o.1 (m k) (bd k), mp_ex, hv, o.2 _ (v k).2, (Finset.mem_filter.1 hk).2, mul_assoc, mul_left_comm z, mul_assoc _ z]
theorem levelRing_limit_eq_sum_character_mul_series (ch : SubgroupLayerCondition O) {F : ℕ → CharacterSpace₂ p O → ℂ_[p]} {φ : CharacterSpace₂ p O → ℂ_[p]} (H : ∀ k, F k ∈ AnalyticFunctionAlgebra₂ p O) {ε : ℕ → ℝ} (an : Antitone ε) (t : Tendsto ε atTop (nhds 0))
    (B : ∀ k z ψ, IsExponentialOnLine l n z ψ → ‖F k ψ - φ ψ‖ ≤ ε k) : ∃ (I : Type) (_ : Fintype I) (A : I → O) (g : I → ℂ_[p]⟦X⟧), (∀ b, ∃ M, Bd (p ^ n) M (g b)) ∧
      ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z‖ < p ^ n → φ ψ = ∑ b, ψ.1 (A b) * sv (g b) z := by
  have p0 : (0 : ℝ) < p ^ n := pow_pos (one_pos.trans rw_p1) n
  obtain ⟨A, a1, a2⟩ := exists_digit_expansion_characters sy ch (n + 2)
  choose g bd e using fun k => p1_nf hb a2 (H k)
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
end ProPGrothendieck.HyperbolicCurves
