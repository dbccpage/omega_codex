import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence PowerSeries
variable {p h : ℕ} [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (mp : PowerSeriesValueBounds) (hp : p ≠ 2) {α : Ix h → ℂ_[p]} (hα : ‖α‖ ≤ 1)
def exponentialLinePoint (α : Ix h → ℂ_[p]) (ζ : Ix h → SeriesGrowthTranscendence.Ab) (z : ℂ_[p]) : Ix h → ℂ_[p] := fun i => algebraMap _ _ (ζ i) * NormedSpace.exp (z * α i)
include mp hp hα
theorem rw_e : ∃ e : Ix h → ℂ_[p]⟦X⟧, ∀ i, dd α 1 i = X * e i ∧ HasSeriesValuesNearZero (e i) (sv (e i)) ∧ coeff 0 (e i) = α i ∧ coeff 1 (e i) = α i ^ 2 / 2 := by
  have c : ∀ i k, coeff (k + 1) (dd α 1 i) = α i ^ (k + 1) * (((k + 1).factorial : ℕ) : ℂ_[p])⁻¹ := fun i k => by
    simp [dd, coeff_expSeries₂, coeff_one]
  have : ∀ i, X ∣ dd α 1 i := fun i => by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1 i).zero]; simp
  choose e he using this
  refine ⟨e, fun i => ⟨he i, ⟨?_, fun _ _ => rfl⟩, ?_, ?_⟩⟩
  · obtain ⟨M, hM⟩ := (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1 i).1
    exact ⟨_, series_bounded_of_X_pow_mul (by have := rw_p1 (p := p); positivity) 1 (by rwa [pow_one, ← he i])⟩
  · rw [← coeff_succ_X_mul, ← he, c]; simp
  · rw [← coeff_succ_X_mul, ← he, c]; simp [div_eq_mul_inv]
omit [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] mp hp hα in
theorem rw_unif {f : Ix h → ℂ_[p]⟦X⟧} {g : Ix h → _} (H : ∀ i, HasSeriesValuesNearZero (f i) (g i)) : ∃ M, ∀ i, Bd (p : ℝ)⁻¹ M (f i) := by
  choose M hM using fun i => (H i).1
  exact ⟨‖M‖, fun i => series_bounded_mono (hM i) (by positivity) le_rfl ((Real.le_norm_self _).trans (norm_le_pi_norm M i))⟩
omit [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] mp hp hα in
theorem hasSeriesValuesNearZero_dualVector (i j : Ix h) : HasSeriesValuesNearZero (p := p) (standardSymplecticMatrix₃ i j) fun _ => standardSymplecticMatrix₃ i j := by
  have : (standardSymplecticMatrix₃ i j : ℂ_[p]⟦X⟧) = C (standardSymplecticMatrix₃ i j) := by
    rcases i with i | i <;> simp only [standardSymplecticMatrix₃, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.single_apply] <;> split_ifs <;> simp
  rw [this]; exact rw_C _
theorem exists_rwA_add_X_sq_smul_of_sy_eq_zero (h0 : α ≠ 0) (v : Ix h → ℂ_[p]⟦X⟧) (hv : sy (dd α 1) v = 0) : ∃ w r : Ix h → ℂ_[p]⟦X⟧, (∀ i, HasSeriesValuesNearZero (w i) (sv (w i))) ∧ sy (dd α 1) w = 0 ∧ v = w + (X ^ 2 : ℂ_[p]⟦X⟧) • r := by
  obtain ⟨e, he⟩ := rw_e mp hp hα
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hs : ∀ v, sy (dd α 1) v = X * sy e v := fun v => by
    simp only [sy, fun i => (he i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have ev : sy e v = 0 := (mul_eq_zero.1 (hs v ▸ hv)).resolve_left X_ne_zero
  have u : e i * (e i)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [← coeff_zero_eq_constantCoeff_apply, (he i).2.2.1]; exact hi)
  let g := (e i)⁻¹ • v
  let g' : Ix h → ℂ_[p]⟦X⟧ := fun j => C (coeff 0 (g j)) + C (coeff 1 (g j)) * X
  have : ∀ j, X ^ 2 ∣ g j - g' j := fun j => X_pow_dvd_iff.2 fun m hm => by
    interval_cases m <;> simp [g', coeff_C]
  choose r hr using this
  have hg : g' = g - (X ^ 2 : ℂ_[p]⟦X⟧) • r := funext fun j => by simp [← hr]
  have a : ∀ j, HasSeriesValuesNearZero (g' j) fun z => coeff 0 (g j) + coeff 1 (g j) * z := fun j => (rw_C _).add mp hp ((rw_C _).mul mp hp rw_X)
  refine ⟨e i • g' - sy e g' • standardSymplecticMatrix₃ i, e i • r - sy e r • standardSymplecticMatrix₃ i, fun j => ⟨?_, fun _ _ => rfl⟩, ?_, ?_⟩
  · exact ((((he i).2.1).mul mp hp (a j)).sub mp hp ((hasSeriesValuesNearZero_symplecticForm mp hp (g := fun z i => sv (e i) z) (g' := fun z j => coeff 0 (g j) + coeff 1 (g j) * z)
      (fun i => (he i).2.1) a).mul mp hp (hasSeriesValuesNearZero_dualVector i j))).1
  · rw [hs, symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, symplecticForm_dualVector]; ring
  · rw [hg, symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, ev]
    funext j
    simp only [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (- v j) * u
variable {F : Ix h → Ix h → (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧} {Y : (Ix h → ℂ_[p]) → Ix h → ℂ_[p]}
  (hF : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ i j, HasSeriesValuesNearZero (F i j ζ) fun z => sy (Y (exponentialLinePoint α ζ z)) (kv i j (exponentialLinePoint α ζ z - 1)))
include hF
theorem rw_row {m ζ} (hζ : ζ ∈ PrimePowerTorsionTuples p m) (i) {w : Ix h → ℂ_[p]⟦X⟧} {g : ℂ_[p] → Ix h → ℂ_[p]} (hw : ∀ i, HasSeriesValuesNearZero (w i) (g · i)) (h0 : sy (dd α ζ) w = 0) :
    HasSeriesValuesNearZero (sy (F i · ζ) w) fun z => (exponentialLinePoint α ζ z i - 1) * sy (Y (exponentialLinePoint α ζ z)) (g z) := by
  refine (hasSeriesValuesNearZero_symplecticForm mp hp (g := fun z j => sy (Y (exponentialLinePoint α ζ z)) (kv i j (exponentialLinePoint α ζ z - 1))) (hF m ζ hζ i) hw).congr fun z hz => ?_
  have a := (hasSeriesValuesNearZero_symplecticForm mp hp (g := fun z => exponentialLinePoint α ζ z - 1) (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα ζ) hw).2 z hz
  simp only [h0] at a
  have b := symplecticForm_row 1 (exponentialLinePoint α ζ z - 1) (Y (exponentialLinePoint α ζ z)) (g z) i
  simp only [one_mul] at b
  simp only [symplecticForm_koszulVector]
  rw [b, ← a]; simp [sv]
theorem rw_zero (i j) : coeff 0 (F i j 1) = 0 := by
  rw [(hF 0 1 (fun _ => one_pow _) i j).zero, symplecticForm_koszulVector]; simp [exponentialLinePoint]
theorem rw_link (h0 : α ≠ 0) (T : (Ix h → ℂ_[p]⟦X⟧) → ℂ_[p]⟦X⟧ → Prop) (hE : ∀ w, (∀ i, HasSeriesValuesNearZero (w i) (sv (w i))) → sy (dd α 1) w = 0 → ∃ E, HasSeriesValuesNearZero E (fun z => sy (Y (exponentialLinePoint α 1 z)) fun i => sv (w i) z) ∧ T w E)
    (v) (hv : sy (dd α 1) v = 0) : ∃ w E, T w E ∧ ∀ i, (coeff 0 (w i) = coeff 0 (v i) ∧ coeff 1 (w i) = coeff 1 (v i)) ∧
      coeff 1 (sy (F i · 1) v) = α i * coeff 0 E ∧ coeff 2 (sy (F i · 1) v) = α i * coeff 1 E + α i ^ 2 / 2 * coeff 0 E := by
  obtain ⟨w, r, hw, h1, rfl⟩ := exists_rwA_add_X_sq_smul_of_sy_eq_zero mp hp hα h0 v hv
  obtain ⟨E, a, b⟩ := hE w hw h1
  obtain ⟨e, he⟩ := rw_e mp hp hα
  refine ⟨w, E, b, fun i => ⟨by simp [coeff_X_pow_mul'], ?_⟩⟩
  have c : sy (F i · 1) w = dd α 1 i * E :=
    (rw_row mp hp hα hF (m := 0) (fun _ => one_pow _) i (g := fun z i => sv (w i) z) hw h1).eq mp hp ((hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1 i).mul mp hp a) fun _ _ => rfl
  have d : coeff 0 (sy (F i · 1) r) = 0 := by
    have := rw_zero mp hp hα hF i
    simp only [coeff_zero_eq_constantCoeff_apply] at this
    simp [sy, this]
  rw [symplecticForm_add_right₂, symplecticForm_smul_right₂, c, (he i).1, mul_assoc, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_succ_X_mul, coeff_succ_X_mul]
  simp only [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.Nat.antidiagonal_succ, Finset.sum_singleton]
  simp [d, (he i).2.2.1, (he i).2.2.2, -coeff_zero_eq_constantCoeff]
theorem rw_rows {y Φ} {θ c : ℝ} (gr : ∀ i j (n : ℕ), GermsBoundedOnDisc p α 1 n (c * p ^ (n * θ)) (F i j)) (k : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ z, ‖z‖ < (p : ℝ)⁻¹ → sy (Y (exponentialLinePoint α ζ z)) (exponentialLinePoint α ζ z - 1) = 0)
    (t : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ v ∈ Φ ζ, sy (exponentialLinePoint α ζ 0 - 1) v = 0 ∧ sy (Y (exponentialLinePoint α ζ 0)) v = 0) (o : ∀ w, sy (Y (exponentialLinePoint α 1 0)) w = sy y w)
    (hE : ∀ w, (∀ i, HasSeriesValuesNearZero (w i) (sv (w i))) → sy (dd α 1) w = 0 → ∃ E, HasSeriesValuesNearZero E (fun z => sy (Y (exponentialLinePoint α 1 z)) fun i => sv (w i) z)) : Row p α y Φ θ c F := by
  have o1 : (1 : Ix h → SeriesGrowthTranscendence.Ab) ∈ PrimePowerTorsionTuples p 0 := fun _ => one_pow _
  refine ⟨gr, fun m ζ hζ i j => ?_, fun m ζ hζ i => ?_, fun m ζ hζ i v hv => ?_, fun i j k => ?_, fun i j => ⟨rw_zero mp hp hα hF i j, ?_⟩⟩
  · rw [← zero_sub, ← map_zero C]
    exact (hF m ζ hζ i j).eq mp hp ((rw_C 0).sub mp hp (hF m ζ hζ j i)) fun z _ => by simp only [symplecticForm_koszulVector]; ring
  · rw [← map_zero C]
    exact (rw_row mp hp hα hF hζ i (g := fun z => exponentialLinePoint α ζ z - 1) (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα ζ) (symplecticForm_self₃ _)).eq mp hp (rw_C 0) fun z hz => by rw [k m ζ hζ z hz, mul_zero]
  · have b := symplecticForm_row 1 (exponentialLinePoint α ζ 0 - 1) (Y (exponentialLinePoint α ζ 0)) v i
    simp only [one_mul] at b
    simp only [fun j => (hF m ζ hζ i j).zero, symplecticForm_koszulVector]
    rw [b, (t m ζ hζ v hv).1, (t m ζ hζ v hv).2]; ring
  · rw [← map_zero C]
    have a := fun i j k => (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1 i).mul mp hp (hF 0 1 o1 j k)
    exact (((a i j k).add mp hp (a j k i)).add mp hp (a k i j)).eq mp hp (rw_C 0) fun z _ => by simp only [symplecticForm_koszulVector, Pi.sub_apply, Pi.one_apply, exponentialLinePoint]; ring
  · obtain ⟨e, he⟩ := rw_e mp hp hα
    have a : ∀ l, HasSeriesValuesNearZero (kv i j e l) fun z => kv i j (fun i => sv (e i) z) l := fun l =>
      ((he i).2.1.mul mp hp (hasSeriesValuesNearZero_dualVector j l)).sub mp hp ((he j).2.1.mul mp hp (hasSeriesValuesNearZero_dualVector i l))
    obtain ⟨E, b⟩ := hE (kv i j e) (fun l => ⟨(a l).1, fun _ _ => rfl⟩) (by rw [symplecticForm_koszulVector, (he i).1, (he j).1]; ring)
    have b' := b.congr (g' := fun z => sy (Y (exponentialLinePoint α 1 z)) (kv i j fun i => sv (e i) z)) fun z hz => by rw [funext fun l => (a l).2 z hz]
    have d : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ l, (exponentialLinePoint α 1 z - 1) l = z * sv (e l) z := fun z hz l =>
      ((hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1 l).2 z hz).symm.trans (by rw [(he l).1]; exact (rw_X.mul mp hp (he l).2.1).2 z hz)
    have c : F i j 1 = X * E := (hF 0 1 o1 i j).eq mp hp (rw_X.mul mp hp b') fun z hz => by simp only [symplecticForm_koszulVector, d z hz]; ring
    rw [c, coeff_succ_X_mul, b'.zero, o, symplecticForm_koszulVector, seriesValue_zero_eq_coeff_zero, seriesValue_zero_eq_coeff_zero, (he i).2.2.1, (he j).2.2.1]
end ProPGrothendieck.PadicSimpsonCocycles
