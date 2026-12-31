import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.SeriesCocycleStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.DominantCoefficient

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence PowerSeries
section
variable {R : Type} [CommRing R] {h : ℕ}
theorem symplecticForm_dualVector (u : Ix h → R) (j : Ix h) : sy u (standardSymplecticMatrix₃ j) = u j := by
  rcases j with k | k <;> simp [sy, standardSymplecticMatrix₃, Pi.single_apply]
theorem symplecticForm_add_right₂ (u v w : Ix h → R) : sy u (v + w) = sy u v + sy u w := by
  simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplecticForm_smul_right₂ (a : R) (u v : Ix h → R) : sy u (a • v) = a * sy u v := by
  simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplecticForm_sub_right (u v w : Ix h → R) : sy u (v - w) = sy u v - sy u w := by
  simp only [sy, Pi.sub_apply, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplecticForm_koszulVector (u d : Ix h → R) (i j : Ix h) : sy u (kv i j d) = d i * u j - d j * u i := by
  rw [kv, symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, symplecticForm_dualVector, symplecticForm_dualVector]
theorem symplecticForm_row (a : R) (d Y w : Ix h → R) (i : Ix h) : sy (fun j => a * (d i * Y j - d j * Y i)) w = a * (d i * sy Y w - Y i * sy d w) := by
  simp only [sy, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplecticForm_self₃ (d : Ix h → R) : sy d d = 0 := Finset.sum_eq_zero fun _ _ => by ring
theorem symplecticForm_linearMap_dualVector (L : (Ix h → R) →ₗ[R] R) (w : Ix h → R) : sy (fun j => L (standardSymplecticMatrix₃ j)) w = L w := by
  have : w = ∑ k : Fin h, (w (.inr k) • standardSymplecticMatrix₃ (.inl k) - w (.inl k) • standardSymplecticMatrix₃ (.inr k)) := by
    funext j
    rcases j with j | j <;> simp [standardSymplecticMatrix₃, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [this]
  simp only [map_sum, map_sub, map_smul, smul_eq_mul, sy]
  exact Finset.sum_congr rfl fun _ _ => by ring
end
theorem rw_ext {C : Type} [Field C] {h : ℕ} (d : Ix h → C) (Λ : (Ix h → C) → C)
    (H : ∀ a v w, sy d v = 0 → sy d w = 0 → Λ (a • v + w) = a * Λ v + Λ w) : ∃ Y, ∀ w, sy d w = 0 → Λ w = sy Y w := by
  have z0 : sy d 0 = 0 := by simp [sy]
  have h0 : Λ 0 = 0 := by simpa using H 1 0 0 z0 z0
  let K : Submodule C (Ix h → C) :=
    { carrier := {w | sy d w = 0}
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at *; rw [symplecticForm_add_right₂, ha, hb, add_zero]
      zero_mem' := z0
      smul_mem' := fun a v hv => by simp only [Set.mem_ofPred_eq] at *; rw [symplecticForm_smul_right₂, hv, mul_zero] }
  let l : K →ₗ[C] C :=
    { toFun := fun w => Λ w
      map_add' := fun a b => by simpa using H 1 a b a.2 b.2
      map_smul' := fun a v => by simpa [h0] using H a v 0 v.2 z0 }
  obtain ⟨L, hL⟩ := l.exists_extend
  refine ⟨fun j => L (standardSymplecticMatrix₃ j), fun w hw => ?_⟩
  rw [symplecticForm_linearMap_dualVector]
  exact (LinearMap.congr_fun hL ⟨w, hw⟩).symm
section
variable {p : ℕ} [Fact p.Prime]
def HasSeriesValuesNearZero (f : ℂ_[p]⟦X⟧) (g : ℂ_[p] → ℂ_[p]) : Prop := (∃ M, Bd (p : ℝ)⁻¹ M f) ∧ ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → sv f z = g z
theorem padicComplex_norm_prime₆ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p
theorem rw_p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem seriesValue_zero_eq_coeff_zero (f : ℂ_[p]⟦X⟧) : sv f 0 = coeff 0 f := by
  rw [sv, tsum_eq_single 0] <;> simp +contextual
theorem HasSeriesValuesNearZero.zero {f : ℂ_[p]⟦X⟧} {g} (H : HasSeriesValuesNearZero f g) : coeff 0 f = g 0 := by
  rw [← seriesValue_zero_eq_coeff_zero]; exact H.2 0 (by simpa using zero_lt_one.trans (rw_p1 (p := p)))
theorem HasSeriesValuesNearZero.congr {f : ℂ_[p]⟦X⟧} {g g'} (H : HasSeriesValuesNearZero f g) (e : ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → g z = g' z) : HasSeriesValuesNearZero f g' := ⟨H.1, fun z hz => (H.2 z hz).trans (e z hz)⟩
theorem rw_C (a : ℂ_[p]) : HasSeriesValuesNearZero (C a) fun _ => a := by
  refine ⟨⟨_, by simpa [smul_eq_C_mul] using series_bounded_smul a (series_bounded_one (C := ℂ_[p]) (r := (p : ℝ)⁻¹))⟩, fun z _ => ?_⟩
  rw [sv, tsum_eq_single 0] <;> simp +contextual [coeff_C]
theorem rw_X : HasSeriesValuesNearZero (p := p) X fun z => z := by
  refine ⟨⟨1, fun k => ?_⟩, fun z _ => ?_⟩
  · rw [coeff_X]; split_ifs with e
    · simpa [e] using inv_le_one_of_one_le₀ (rw_p1 (p := p)).le
    · simp
  · rw [sv, tsum_eq_single 1] <;> simp +contextual [coeff_X]
variable (mp : PowerSeriesValueBounds) (hp : p ≠ 2)
include mp hp
theorem HasSeriesValuesNearZero.add {f f' : ℂ_[p]⟦X⟧} {g g'} (H : HasSeriesValuesNearZero f g) (H' : HasSeriesValuesNearZero f' g') : HasSeriesValuesNearZero (f + f') fun z => g z + g' z := by
  obtain ⟨⟨M, a⟩, b⟩ := H; obtain ⟨⟨M', a'⟩, b'⟩ := H'
  refine ⟨⟨max M M', series_bounded_add (by positivity) (series_bounded_mono a (by positivity) le_rfl (le_max_left _ _)) (series_bounded_mono a' (by positivity) le_rfl (le_max_right _ _))⟩, fun z hz => ?_⟩
  rw [(((mp p f _ _ hp a).2 z hz).2.1 _ _ a').1, b z hz, b' z hz]
theorem HasSeriesValuesNearZero.mul {f f' : ℂ_[p]⟦X⟧} {g g'} (H : HasSeriesValuesNearZero f g) (H' : HasSeriesValuesNearZero f' g') : HasSeriesValuesNearZero (f * f') fun z => g z * g' z := by
  obtain ⟨⟨M, a⟩, b⟩ := H; obtain ⟨⟨M', a'⟩, b'⟩ := H'
  refine ⟨⟨_, series_bounded_mul (by positivity) a a'⟩, fun z hz => ?_⟩
  rw [(((mp p f _ _ hp a).2 z hz).2.1 _ _ a').2, b z hz, b' z hz]
theorem HasSeriesValuesNearZero.sub {f f' : ℂ_[p]⟦X⟧} {g g'} (H : HasSeriesValuesNearZero f g) (H' : HasSeriesValuesNearZero f' g') : HasSeriesValuesNearZero (f - f') fun z => g z - g' z := by
  have := H.add mp hp ((rw_C (-1)).mul mp hp H')
  simpa [sub_eq_add_neg] using this
theorem rw_sum {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]⟦X⟧) (g : ι → ℂ_[p] → ℂ_[p]) (H : ∀ i, HasSeriesValuesNearZero (f i) (g i)) : HasSeriesValuesNearZero (∑ i ∈ s, f i) fun z => ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rw_C (p := p) 0
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (H a).add mp hp ih
theorem hasSeriesValuesNearZero_symplecticForm {h : ℕ} {f f' : Ix h → ℂ_[p]⟦X⟧} {g g' : ℂ_[p] → Ix h → ℂ_[p]} (H : ∀ i, HasSeriesValuesNearZero (f i) (g · i)) (H' : ∀ i, HasSeriesValuesNearZero (f' i) (g' · i)) : HasSeriesValuesNearZero (sy f f') fun z => sy (g z) (g' z) :=
  rw_sum mp hp _ _ _ fun _ => ((H _).mul mp hp (H' _)).sub mp hp ((H _).mul mp hp (H' _))
theorem rw_ex {u : ℂ_[p]} (hu : ‖u‖ ≤ 1) : HasSeriesValuesNearZero (ex u) fun z => exp (z * u) := by
  have e : ‖u‖ * (p : ℝ)⁻¹ * p ≤ 1 := by rwa [inv_mul_cancel_right₀ (zero_lt_one.trans (rw_p1 (p := p))).ne']
  have := fun z hz => ((mp p 1 _ _ hp series_bounded_one).2 z hz).2.2 u e
  exact ⟨⟨1, (this 0 (by simpa using zero_lt_one.trans (rw_p1 (p := p)))).1⟩, fun z hz => (this z hz).2⟩
theorem hasSeriesValuesNearZero_mul_exp_sub_one {h : ℕ} [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {α : Ix h → ℂ_[p]} (hα : ‖α‖ ≤ 1) (ζ : Ix h → SeriesGrowthTranscendence.Ab) (i : Ix h) :
    HasSeriesValuesNearZero (dd α ζ i) fun z => algebraMap _ _ (ζ i) * exp (z * α i) - 1 := by
  have := ((rw_C (algebraMap _ ℂ_[p] (ζ i))).mul mp hp (rw_ex mp hp ((norm_le_pi_norm α i).trans hα))).sub mp hp (rw_C 1)
  rw [dd, smul_eq_C_mul]
  simpa using this
theorem HasSeriesValuesNearZero.eq {f f' : ℂ_[p]⟦X⟧} {g g'} (H : HasSeriesValuesNearZero f g) (H' : HasSeriesValuesNearZero f' g') (e : ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → g z = g' z) : f = f' := by
  obtain ⟨⟨M, a⟩, b⟩ := H.sub mp hp H'
  have p0 := zero_lt_one.trans (rw_p1 (p := p))
  have r : ‖(p : ℂ_[p]) ^ 2‖ < (p : ℝ)⁻¹ := by
    rw [norm_pow, padicComplex_norm_prime₆, pow_two]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ rw_p1)
  have := (mp p _ _ _ hp a).1 _ 0 r fun z hz => by simp [b z (hz.trans_lt r), e z (hz.trans_lt r)]
  rw [← sub_eq_zero]
  ext k
  have h2 : 0 < ‖(p : ℂ_[p]) ^ 2‖ ^ k := by rw [norm_pow, padicComplex_norm_prime₆]; positivity
  simpa using norm_le_zero_iff.1 (le_of_mul_le_mul_right ((this k).trans_eq (zero_mul _).symm) h2)
end
end ProPGrothendieck.PadicSimpsonCocycles
