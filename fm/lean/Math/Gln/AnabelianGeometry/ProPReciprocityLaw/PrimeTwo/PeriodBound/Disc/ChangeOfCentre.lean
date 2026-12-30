import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc

open Filter Topology MumfordTateTateForms.LG Finset.HasAntidiagonal
open LevelRing.C (fa multiFactorial_ne_zero)

variable {n : ℕ} {r M : ℝ}

section

variable {f : MvPowerSeries (Fin n) ℂ_[2]} {t x : Fin n → ℂ_[2]}

def hasseSeries (β : Fin n →₀ ℕ) (f : MvPowerSeries (Fin n) ℂ_[2]) : MvPowerSeries (Fin n) ℂ_[2] :=
  fun d => fa 2 (β + d) / (fa 2 β * fa 2 d) * f.coeff (β + d)

theorem coeff_hasseSeries (β d : Fin n →₀ ℕ) :
    (hasseSeries β f).coeff d = fa 2 (β + d) / (fa 2 β * fa 2 d) * f.coeff (β + d) := rfl

def recentre (t : Fin n → ℂ_[2]) (f : MvPowerSeries (Fin n) ℂ_[2]) : MvPowerSeries (Fin n) ℂ_[2] :=
  fun β => sm t (hasseSeries β f)

theorem coeff_recentre (β : Fin n →₀ ℕ) : (recentre t f).coeff β = sm t (hasseSeries β f) := rfl

theorem bound_hasseSeries (hr : 0 < r) (h : ∀ d, ‖f.coeff d‖ * r ^ d.degree ≤ M) (β d : Fin n →₀ ℕ) :
    ‖(hasseSeries β f).coeff d‖ * r ^ d.degree ≤ M / r ^ β.degree := by
  have e : fa 2 (β + d) = (∏ i, (β i + d i).choose (d i) : ℕ) * (fa 2 β * fa 2 d) := by
    simp only [← Nat.cast_mul, ← Finset.prod_mul_distrib, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
    rfl
  rw [le_div_iff₀ (by positivity), coeff_hasseSeries, e, mul_div_cancel_right₀ _ (mul_ne_zero (multiFactorial_ne_zero _) (multiFactorial_ne_zero _)),
    norm_mul, mul_assoc, ← pow_add, ← map_add, add_comm d, mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (h _)

theorem IsBounded.recentre (h : IsBounded r f) (ht : ‖t‖ < r) : IsBounded r (recentre t f) :=
  have hr := (norm_nonneg t).trans_lt ht
  h.imp fun _ h β => (le_div_iff₀ (by positivity)).1 (norm_seriesSum_le (bound_hasseSeries hr h β) ht)

theorem seriesSum_recentre_taylor (h : IsBounded r f) (ht : ‖t‖ < r) (hx : ‖x‖ < r) : sm x (recentre t f) = sm (x + t) f := by
  obtain ⟨M, h⟩ := h
  have hr := (norm_nonneg t).trans_lt ht
  have := bound_nonneg h
  have double : Summable fun a : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
      (hasseSeries a.1 f).coeff a.2 * (∏ i, t i ^ a.2 i) * ∏ i, x i ^ a.1 i := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun a => ?_)
      (mul_zero M ▸ (tendsto_mul_cofinite_nhds_zero (tendsto_ratio_pow hx) (tendsto_ratio_pow ht)).const_mul M))
    rw [norm_mul]
    exact (mul_le_mul (norm_term_le hr (bound_hasseSeries hr h _) _ _) (norm_monomial_le _ _) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  simp only [sm, coeff_recentre, ← tsum_mul_right]
  refine double.tsum_prod.symm.trans (HasSum.tsum_eq ?_).symm
  refine (sigmaAntidiagonalEquivProd.hasSum_iff.2 double.hasSum).sigma fun d => ?_
  convert hasSum_fintype _
  rw [(inv_mul_eq_iff_eq_mul₀ (multiFactorial_ne_zero d)).1 (LevelRing.C.bin x t d), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
  simp only [Function.comp, sigmaAntidiagonalEquivProd_apply, coeff_hasseSeries, mem_antidiagonal.1 ha]
  ring

end

variable {ι : ℂ ≃+* ℂ_[2]} {K₀ : IntermediateField ℚ ℂ} {g l : ℕ} {Φ : Raw K₀ n g} {w v : Fin n → ℂ} {f f' : BaseFunction Φ}

theorem map_baseDeriv_eq_factorial_mul_coeff (hw : w ∈ Φ.T) (β : Fin n →₀ ℕ) (f : BaseFunction Φ) :
    ι (dy Φ β f ⟨w, hw⟩) = fa 2 β * ((Φ.ser w (MumfordTateTateForms.LG.ext Φ f)).map ι.toRingHom).coeff β := by
  rw [dy, map_mul, map_natCast]
  rfl

theorem val_baseDeriv_eq_factorial_mul_coeff_recentre (hF : Φ.Fam l) (hw : w ∈ Φ.T) (hf : f ∈ AnalyticFunctionRing hF) (β : Fin n →₀ ℕ) (x : Fin n → ℂ_[2]) :
    Φ.val ι.toRingHom w x (MumfordTateTateForms.LG.ext Φ (dy Φ β f)) =
      fa 2 β * (recentre (x - ι ∘ Φ.y w) ((Φ.ser w (MumfordTateTateForms.LG.ext Φ f)).map ι.toRingHom)).coeff β := by
  rw [val_eq_seriesSum_taylorSeries, coeff_recentre, sm, sm, ← tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [coeff_hasseSeries, div_mul_eq_mul_div, ← map_baseDeriv_eq_factorial_mul_coeff hw, add_comm, ← coordinateDeriv_coordinateDeriv hF d β hf, map_baseDeriv_eq_factorial_mul_coeff, ← mul_assoc,
    mul_div_assoc', ← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero (multiFactorial_ne_zero _) (multiFactorial_ne_zero _))]

theorem continuation (hF : Φ.Fam l) (hw : w ∈ Φ.T) (hv : v ∈ Φ.T) (near : ‖ι ∘ Φ.y v - ι ∘ Φ.y w‖ < r)
    (hf : f ∈ AnalyticFunctionRing hF) (hf' : f' ∈ AnalyticFunctionRing hF) (h : Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ f))
    (e : ∀ β, Φ.val ι.toRingHom w (ι ∘ Φ.y v) (MumfordTateTateForms.LG.ext Φ (dy Φ β f)) = ι (dy Φ β f' ⟨v, hv⟩)) :
    Converges ι Φ v r (MumfordTateTateForms.LG.ext Φ f') ∧ ∀ x, ‖x - ι ∘ Φ.y v‖ < r →
      Φ.val ι.toRingHom v x (MumfordTateTateForms.LG.ext Φ f') = Φ.val ι.toRingHom w x (MumfordTateTateForms.LG.ext Φ f) := by
  have key : (Φ.ser v (MumfordTateTateForms.LG.ext Φ f')).map ι.toRingHom =
      recentre (ι ∘ Φ.y v - ι ∘ Φ.y w) ((Φ.ser w (MumfordTateTateForms.LG.ext Φ f)).map ι.toRingHom) :=
    MvPowerSeries.ext fun β => mul_left_cancel₀ (multiFactorial_ne_zero (p := 2) β) (by rw [← map_baseDeriv_eq_factorial_mul_coeff hv, ← e, val_baseDeriv_eq_factorial_mul_coeff_recentre hF hw hf])
  refine ⟨.of_isBounded (hf' v hv) (key ▸ h.isBounded.recentre near), fun x hx => ?_⟩
  rw [val_eq_seriesSum_taylorSeries, key, seriesSum_recentre_taylor h.isBounded near hx, sub_add_sub_cancel, val_eq_seriesSum_taylorSeries]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc
