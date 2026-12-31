import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Preliminaries

namespace AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 Matrix Filter Topology PowerSeries
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {ρ : ℝ} {m : ℕ}

theorem mem_tateAlgebra_iff_converges (hρ : 0 < ρ) (f : PowerSeries K) : f ∈ TT K ρ ↔ Conv ρ f := by
  rw [mem_TT, abs_of_pos hρ]

def tateAlgebraNegVariable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] (ρ : ℝ) :
    TT K ρ →+* TT K ρ :=
  ((PowerSeries.rescale (-1 : K)).comp (TT K ρ).subtype).codRestrict (TT K ρ) (fun f => by
    have h := (mem_TT (f : PowerSeries K)).mp f.2
    rw [mem_TT]
    unfold Conv at h ⊢
    simpa [PowerSeries.coeff_rescale] using h)

def tateAlgebraConstants (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (ρ : ℝ) : K →+* TT K ρ :=
  (PowerSeries.C (R := K)).codRestrict (TT K ρ) (fun a => PowerSeries.isRestricted_C ρ a)

theorem invariantFrame_TT_le {ρ' : ℝ} (h0 : 0 < ρ') (h : ρ' ≤ ρ) : TT K ρ ≤ TT K ρ' := by
  intro f hf
  rw [mem_tateAlgebra_iff_converges (h0.trans_le h)] at hf
  rw [mem_tateAlgebra_iff_converges h0]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hf
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h n) (norm_nonneg _)

def boundedCoefficientSubring (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (τ : ℝ) (hτ : 0 < τ) :
    Subring (PowerSeries K) where
  carrier := {f | ∀ j, ‖coeff j f‖ ≤ (τ ^ j)⁻¹}
  zero_mem' := fun j => by simp only [map_zero, norm_zero]; positivity
  one_mem' := fun j => by
    rw [coeff_one]; split_ifs with h
    · subst h; simp
    · simp only [norm_zero]; positivity
  add_mem' := fun {f g} hf hg j => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf j) (hg j))
  neg_mem' := fun {f} hf j => by rw [map_neg, norm_neg]; exact hf j
  mul_mem' := fun {f g} hf hg j => by
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [norm_mul, ← hq, pow_add, mul_inv]
    exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)

theorem exists_tateMatrix_isUnit_det [CompleteSpace K] {τ : ℝ} (hρ : 0 < ρ) (h : ρ < τ) (g : Matrix (Fin m) (Fin m) (PowerSeries K))
    (h0 : g.map constantCoeff = 1) (hb : ∀ i k j, ‖coeff j (g i k)‖ ≤ (τ ^ j)⁻¹) :
    ∃ G : Matrix (Fin m) (Fin m) (TT K ρ), IsUnit G.det ∧ ∀ i k, (G i k : PowerSeries K) = g i k := by
  have hτ : 0 < τ := hρ.trans h
  have hq : ρ / τ < 1 := (div_lt_one hτ).mpr h
  have hq0 : 0 ≤ ρ / τ := by positivity
  have hle : ∀ f ∈ boundedCoefficientSubring K τ hτ, ∀ j, ‖coeff j f‖ * ρ ^ j ≤ (ρ / τ) ^ j := by
    intro f hf j
    rw [div_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (hf j) (by positivity)
  have hsub : boundedCoefficientSubring K τ hτ ≤ TT K ρ := by
    intro f hf
    rw [mem_tateAlgebra_iff_converges hρ]
    exact squeeze_zero (fun n => by positivity) (hle f hf) (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq)
  let G0 : Matrix (Fin m) (Fin m) (boundedCoefficientSubring K τ hτ) := Matrix.of fun i k => ⟨g i k, hb i k⟩
  refine ⟨G0.map (Subring.inclusion hsub), ?_, fun i k => rfl⟩
  refine TT_unit hρ _ ?_
  have e : ((G0.map (Subring.inclusion hsub)).det : PowerSeries K) = (G0.det : PowerSeries K) := by
    have := (Subring.inclusion hsub).map_det G0
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]; rfl
  have e2 : (G0.det : PowerSeries K) = g.det := (boundedCoefficientSubring K τ hτ).subtype.map_det G0
  have e3 : constantCoeff g.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h0, Matrix.det_one]
  rw [e]
  refine lt_of_le_of_lt (ciSup_le fun j => ?_) hq
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [e2]; simp [e3, hq0]
  · rw [map_sub, coeff_one, if_neg hj.ne', sub_zero]
    refine (hle _ G0.det.2 j).trans ?_
    simpa using pow_le_pow_of_le_one hq0 hq.le hj

end
end AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
