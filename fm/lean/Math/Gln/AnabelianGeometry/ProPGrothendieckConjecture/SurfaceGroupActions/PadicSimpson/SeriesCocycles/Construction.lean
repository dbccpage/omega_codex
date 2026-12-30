import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.SeriesCocycleStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Growth

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SeriesGrowthTranscendence Filter PowerSeries
open scoped Topology
section
variable (C : Type) [NormedField C] [IsUltrametricDist C] (R : ℝ) (hR : 0 < R)
def boundedSeriesSubring : Subring C⟦X⟧ where
  carrier := {f | ∃ M, Bd R M f}
  one_mem' := ⟨1, series_bounded_one⟩
  zero_mem' := ⟨0, series_bounded_zero le_rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, series_bounded_mul hR.le a b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, series_bounded_add hR.le (series_bounded_mono a hR.le le_rfl (le_max_left _ _)) (series_bounded_mono b hR.le le_rfl (le_max_right _ _))⟩
  neg_mem' := fun ⟨_, a⟩ => ⟨_, series_bounded_neg a⟩
def boundedSeriesRing : Type := boundedSeriesSubring C R hR
instance series_commRing : CommRing (boundedSeriesRing C R hR) := inferInstanceAs (CommRing (boundedSeriesSubring C R hR))
variable {C R hR}
def boundedSeriesInclusion : boundedSeriesRing C R hR →+* C⟦X⟧ := (boundedSeriesSubring C R hR).subtype
def boundedSeriesNorm (f : boundedSeriesRing C R hR) : ℝ := ⨆ k, ‖coeff k (boundedSeriesInclusion f)‖ * R ^ k
theorem boundedSeriesNorm_le_iff (f : boundedSeriesRing C R hR) (M : ℝ) : boundedSeriesNorm f ≤ M ↔ Bd R M (boundedSeriesInclusion f) := by
  obtain ⟨N, hN⟩ := (show boundedSeriesSubring C R hR from f).2
  exact ciSup_le_iff ⟨N, by rintro _ ⟨k, rfl⟩; exact hN k⟩
theorem coeff_bounded_by_boundedSeriesNorm (f : boundedSeriesRing C R hR) : Bd R (boundedSeriesNorm f) (boundedSeriesInclusion f) := (boundedSeriesNorm_le_iff f _).1 le_rfl
theorem boundedSeriesNorm_add_le_max (f g : boundedSeriesRing C R hR) : boundedSeriesNorm (f + g) ≤ max (boundedSeriesNorm f) (boundedSeriesNorm g) := by
  rw [boundedSeriesNorm_le_iff, map_add]
  exact series_bounded_add hR.le ((boundedSeriesNorm_le_iff _ _).1 (le_max_left _ _)) ((boundedSeriesNorm_le_iff _ _).1 (le_max_right _ _))
theorem boundedSeriesInclusion_injective : Function.Injective (boundedSeriesInclusion (C := C) (hR := hR)) := Subtype.val_injective
def seriesRingNorm : RingNorm (boundedSeriesRing C R hR) where
  toFun := boundedSeriesNorm
  map_zero' := by simp [boundedSeriesNorm]
  add_le' f g := (boundedSeriesNorm_add_le_max f g).trans (max_le_add_of_nonneg (nonneg_of_series_bounded (coeff_bounded_by_boundedSeriesNorm f)) (nonneg_of_series_bounded (coeff_bounded_by_boundedSeriesNorm g)))
  neg' f := by simp [boundedSeriesNorm]
  mul_le' f g := by rw [boundedSeriesNorm_le_iff, map_mul]; exact series_bounded_mul hR.le (coeff_bounded_by_boundedSeriesNorm f) (coeff_bounded_by_boundedSeriesNorm g)
  eq_zero_of_map_eq_zero' f h := boundedSeriesInclusion_injective (by
    ext k
    have := (boundedSeriesNorm_le_iff f 0).1 h.le k
    simpa using (nonpos_of_mul_nonpos_left this (pow_pos hR k)))
instance series_normedCommRing : NormedCommRing (boundedSeriesRing C R hR) := { seriesRingNorm.toNormedRing with mul_comm := mul_comm }
theorem boundedSeriesRing_norm_le_iff (f : boundedSeriesRing C R hR) (M : ℝ) : ‖f‖ ≤ M ↔ Bd R M (boundedSeriesInclusion f) := boundedSeriesNorm_le_iff f M
instance series_isUltrametricDist : IsUltrametricDist (boundedSeriesRing C R hR) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm boundedSeriesNorm_add_le_max
theorem lipschitzWith_coeff_boundedSeriesInclusion (k : ℕ) : LipschitzWith ⟨(R ^ k)⁻¹, by positivity⟩ fun f : boundedSeriesRing C R hR => coeff k (boundedSeriesInclusion f) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  change _ ≤ (R ^ k)⁻¹ * _
  rw [le_inv_mul_iff₀' (pow_pos hR k)]
  exact (boundedSeriesRing_norm_le_iff _ _).1 le_rfl k
instance series_completeSpace [CompleteSpace C] : CompleteSpace (boundedSeriesRing C R hR) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose l hl using fun k => cauchySeq_tendsto_of_complete ((lipschitzWith_coeff_boundedSeriesInclusion k).uniformContinuous.comp_cauchySeq hu)
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N, Bd R ε (boundedSeriesInclusion (u n) - mk l) := fun ε e => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε e
    refine ⟨N, fun n hn k => ?_⟩
    rw [map_sub, coeff_mk]
    refine le_of_tendsto (((hl k).const_sub _).norm.mul_const _) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have := (hN n hn m hm).le
    rw [dist_eq_norm, boundedSeriesRing_norm_le_iff, map_sub] at this
    simpa using this k
  obtain ⟨N, hN⟩ := key 1 one_pos
  have : mk l ∈ boundedSeriesSubring C R hR := by
    simpa using sub_mem (show boundedSeriesInclusion (u N) ∈ boundedSeriesSubring C R hR from ⟨_, coeff_bounded_by_boundedSeriesNorm _⟩) ⟨_, hN N le_rfl⟩
  let L : boundedSeriesRing C R hR := ⟨_, this⟩
  refine ⟨L, Metric.tendsto_atTop.2 fun ε e => ?_⟩
  obtain ⟨N, hN⟩ := key _ (half_pos e)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self e)⟩
  rw [dist_eq_norm, boundedSeriesRing_norm_le_iff, map_sub]
  exact hN n hn
end

theorem ringHom_map_sy_comp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {h : ℕ} (u v : Ix h → A) : f (sy u v) = sy (f ∘ u) (f ∘ v) := by
  simp [sy]

theorem padicComplex_norm_prime₂ (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem expSeries_sub_one_bounded {p : ℕ} [hp : Fact p.Prime] {u : ℂ_[p]} {r : ℝ} (hr : 0 ≤ r) (hu : ‖u‖ * r * p ≤ 1) : Bd r (p : ℝ)⁻¹ (ex u - 1) := fun k => by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  rw [map_sub, coeff_expSeries₂, coeff_one]
  rcases k with _ | k
  · simp
  rw [if_neg k.succ_ne_zero, sub_zero, norm_mul, norm_pow, norm_inv, norm_natCast_eq_inv_pow_padicValNat₄ hp.out (padicComplex_norm_prime₂ p) (Nat.factorial_ne_zero _), inv_pow, inv_inv]
  have := Nat.lt_succ_iff.1 (padicValNat_factorial_lt_of_ne_zero p k.succ_ne_zero)
  calc _ ≤ ‖u‖ ^ (k + 1) * (p : ℝ) ^ k * r ^ (k + 1) := by gcongr
    _ = (‖u‖ * r * p) ^ (k + 1) * (p : ℝ)⁻¹ := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hu)

section
variable {p h : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {x : Ix h → G} (hi : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
include hi hs
theorem dense_submonoid_closure_generators : Dense (Submonoid.closure (Set.range x) : Set G) := dense_submonoidClosure_iff_subgroupClosure.2 (dense_closure_of_isProPSurfaceGroup x hi hs)
theorem closed_induction_on_positive_words {P T : G → Prop} (c : IsClosed {a | P a}) (h0 : ∀ a, T a → P a) (h1 : T 1) (h2 : ∀ i a, T a → T (x i * a)) (a : G) : P a :=
  (dense_submonoid_closure_generators hi hs).induction (fun a ha => h0 a (by
    induction ha using Submonoid.closure_induction_left with
    | one => exact h1
    | mul_left _ hy _ _ ih => obtain ⟨i, rfl⟩ := hy; exact h2 i _ ih)) c a
theorem exists_bounded_series_cocycle (α ζ : Ix h → ℂ_[p]) (l : G → ℂ_[p]) (R M : ℝ) (w : Ix h → ℂ_[p]⟦X⟧) (hR : 0 < R) (hM : 0 ≤ M) (hα : ‖α‖ * R * p ≤ 1) (hζ : ∀ i, ‖ζ i - 1‖ < 1)
    (hw : ∀ i, Bd R M (w i)) (hy : sy (fun i => ζ i • ex (α i) - 1) w = 0) (l1 : Continuous l) (l2 : ∀ a b, l (a * b) = l a + l b) (l3 : ∀ i, l (x i) = α i) :
    ∃ (χ : G → ℂ_[p]) (c : G → ℂ_[p]⟦X⟧), Continuous χ ∧ (∀ k, Continuous fun a => coeff k (c a)) ∧ χ 1 = 1 ∧ (∀ i, χ (x i) = ζ i ∧ c (x i) = w i) ∧ ∀ a, Bd R M (c a) ∧
      (∀ b, χ (a * b) = χ a * χ b ∧ c (a * b) = c a + χ a • ex (l a) * c b) ∧ ∀ δ > 0, ∀ᶠ b in 𝓝 a, Bd R δ (c b - c a) := by
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hd : ∀ i, Bd R (max (p : ℝ)⁻¹ ‖ζ i - 1‖) (ζ i • ex (α i) - 1) := fun i => by
    have : ζ i • ex (α i) - 1 = ζ i • (ex (α i) - 1) + (ζ i - 1) • 1 := by simp [smul_sub, sub_smul]
    rw [this]
    refine series_bounded_add hR.le (series_bounded_mono (bd_smul_le (norm_le_one_of_norm_sub_one_lt_one norm_one.le (hζ i)) (expSeries_sub_one_bounded hR.le (le_trans ?_ hα))) hR.le le_rfl (le_max_left _ _))
      (series_bounded_mono (series_bounded_smul _ series_bounded_one) hR.le le_rfl (by simp))
    gcongr; exact norm_le_pi_norm α i
  let d : Ix h → boundedSeriesRing ℂ_[p] R hR := fun i => ⟨_, _, hd i⟩
  let v : Ix h → boundedSeriesRing ℂ_[p] R hR := fun i => ⟨_, _, hw i⟩
  have d1 : ‖d‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => ((boundedSeriesRing_norm_le_iff _ _).2 (hd i)).trans_lt (max_lt p1 (hζ i))
  obtain ⟨-, ψ, c, ψ1, c1, ψ2, c2, H⟩ := cocyclesWithGivenValues_holds p h G (boundedSeriesRing ℂ_[p] R hR) x d v hi hs ((boundedSeriesRing_norm_le_iff _ _).2 (by rw [map_one]; exact series_bounded_one))
    (lt_of_le_of_lt ((boundedSeriesRing_norm_le_iff _ _).2 (by
      have := series_bounded_smul (r := R) (p : ℂ_[p]) series_bounded_one
      rwa [padicComplex_norm_prime₂, mul_one, Nat.cast_smul_eq_nsmul, nsmul_one, ← map_natCast (boundedSeriesInclusion (hR := hR))] at this)) p1) d1 (boundedSeriesInclusion_injective (by rw [ringHom_map_sy_comp, map_zero]; exact hy))
  have ψx : ∀ i, boundedSeriesInclusion (ψ (x i)) = ζ i • ex (α i) := fun i => by
    rw [show ψ (x i) = d i + 1 from congrFun ψ2 i, map_add, map_one]; exact sub_add_cancel _ _
  have e0 : ∀ u : ℂ_[p], constantCoeff (ex u) = 1 := fun u => by simpa using coeff_expSeries₂ u 0
  have ψ0 : ψ 1 = 1 := by
    have u : IsUnit (ψ 1) := by
      exact ⟨Units.oneSub (1 - ψ 1) (by rw [norm_sub_rev]; exact (H 1).1.trans_lt d1), by simp⟩
    exact u.mul_left_cancel (by rw [← ((H 1).2.2 1).1, mul_one, mul_one])
  have l0 : l 1 = 0 := by simpa using l2 1 1
  have co : ∀ k, Continuous fun a => coeff k (boundedSeriesInclusion (ψ a)) := fun k => (lipschitzWith_coeff_boundedSeriesInclusion k).continuous.comp ψ1
  have key : ∀ a, boundedSeriesInclusion (ψ a) = constantCoeff (boundedSeriesInclusion (ψ a)) • ex (l a) := by
    refine closed_induction_on_positive_words hi hs ?_ (fun _ => id) (by simp [ψ0, l0, expSeries_zero₃]) fun i a ih => ?_
    · simp only [PowerSeries.ext_iff, Set.ofPred_forall, coeff_smul, coeff_expSeries₂, ← coeff_zero_eq_constantCoeff_apply]
      exact isClosed_iInter fun k => isClosed_eq (co k) ((co 0).smul (by fun_prop))
    · rw [((H _).2.2 _).1, map_mul, map_mul, l2, l3, expSeries_add₂, ψx]
      nth_rw 1 [ih]
      simp [e0, smul_smul, mul_comm]
  refine ⟨fun a => constantCoeff (boundedSeriesInclusion (ψ a)), fun a => boundedSeriesInclusion (c a), by simpa using co 0, fun k => (lipschitzWith_coeff_boundedSeriesInclusion k).continuous.comp c1, by simp [ψ0],
    fun i => ⟨by simp [ψx, e0], congrArg boundedSeriesInclusion (congrFun c2 i)⟩, fun a => ⟨(boundedSeriesRing_norm_le_iff _ _).1 ((H a).2.1.trans ?_), fun b => ⟨?_, ?_⟩, fun δ e => ?_⟩⟩
  · exact (pi_norm_le_iff_of_nonneg hM).2 fun i => (boundedSeriesRing_norm_le_iff _ _).2 (hw i)
  · simp only [((H a).2.2 b).1, map_mul]
  · simp only [((H a).2.2 b).2, map_mul, map_add, ← key]
  · filter_upwards [Metric.tendsto_nhds.1 c1.continuousAt δ e] with b hb
    rw [← map_sub, ← boundedSeriesRing_norm_le_iff, ← dist_eq_norm]; exact hb.le
end
end ProPGrothendieck.PadicSimpsonCocycles
