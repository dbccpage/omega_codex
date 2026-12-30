import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.GrowthSubalgebra

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Filter Topology

section
variable {p : ℕ} [Fact p.Prime]

theorem hasSum_mul_polydiscEval {σ : Type} [Finite σ] {f g : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) (hg : ConvergesOnOpenPolydisc₄ g) {t : σ → ℂ_[p]}
    (ht : ∀ i, ‖t i‖ < 1) : HasSum (fun I => (f * g) I * monomialValue₂ t I) (polydiscEval₂ f t * polydiscEval₂ g t) := by
  classical
  obtain ⟨r, hr0, hr1, htr⟩ := exists_radius_lt_one_of_finite (fun i => ‖t i‖) ht
  have hb1 : r < (r + 1) / 2 := by linarith
  have hb2 : (r + 1) / 2 < 1 := by linarith
  obtain ⟨M, hM, hb⟩ := exists_norm_term_le_geometric hf hr0.le hb1 hb2 fun i => (htr i).le
  obtain ⟨M', hM', hb'⟩ := exists_norm_term_le_geometric hg hr0.le hb1 hb2 fun i => (htr i).le
  have hq0 : 0 ≤ r / ((r + 1) / 2) := div_nonneg hr0.le (by linarith)
  have hq1 : r / ((r + 1) / 2) < 1 := (div_lt_one (by linarith)).2 hb1
  have hsum : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => (f x.1 * monomialValue₂ t x.1) * (g x.2 * monomialValue₂ t x.2) := by
    refine summable_of_norm_le_geometric_height _ (fun x => x.1.degree + x.2.degree) (fun N => ?_) (mul_nonneg hM hM') hq0 hq1 fun x => ?_
    · refine ((Finsupp.finite_of_degree_lt N).prod (Finsupp.finite_of_degree_lt N)).subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_prod] at hx ⊢
      omega
    · rw [norm_mul, pow_add]
      calc _ ≤ (M * (r / ((r + 1) / 2)) ^ x.1.degree) * (M' * (r / ((r + 1) / 2)) ^ x.2.degree) :=
            mul_le_mul (hb _) (hb' _) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hP := (hasSum_polydiscEval hf ht).mul (hasSum_polydiscEval hg ht) hsum
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff] at hP
  have key : ∀ I, (f * g) I * monomialValue₂ t I = ∑ c : Finset.HasAntidiagonal.antidiagonal I,
      (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => (f x.1 * monomialValue₂ t x.1) * (g x.2 * monomialValue₂ t x.2)) c.1 := by
    intro I
    have e : (f * g) I = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, f x.1 * g x.2 :=
      MvPowerSeries.coeff_mul I f g
    rw [e, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : monomialValue₂ t I = monomialValue₂ t c.1.1 * monomialValue₂ t c.1.2 := by
      rw [← monomialValue_add, (Finset.HasAntidiagonal.mem_antidiagonal.1 c.2)]
    rw [hc]; ring
  have h2 := hP.sigma fun I => hasSum_fintype _
  rw [show (fun I => (f * g) I * monomialValue₂ t I) = _ from funext key]
  exact h2

theorem polydiscEval_mul {σ : Type} [Finite σ] {f g : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) (hg : ConvergesOnOpenPolydisc₄ g) {t : σ → ℂ_[p]}
    (ht : ∀ i, ‖t i‖ < 1) : polydiscEval₂ (f * g) t = polydiscEval₂ f t * polydiscEval₂ g t := (hasSum_mul_polydiscEval hf hg ht).tsum_eq

theorem polydiscEval_add {σ : Type} [Finite σ] {f g : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) (hg : ConvergesOnOpenPolydisc₄ g) {t : σ → ℂ_[p]}
    (ht : ∀ i, ‖t i‖ < 1) : polydiscEval₂ (f + g) t = polydiscEval₂ f t + polydiscEval₂ g t := by
  show (∑' I, (f + g) I * monomialValue₂ t I) = _
  refine HasSum.tsum_eq ?_
  convert (hasSum_polydiscEval hf ht).add (hasSum_polydiscEval hg ht) using 1
  funext I
  show (f I + g I) * _ = _
  ring

theorem polydiscEval_C {σ : Type} (c : ℂ_[p]) (t : σ → ℂ_[p]) : polydiscEval₂ (MvPowerSeries.C c : PS p σ) t = c := by
  classical
  show (∑' I, (MvPowerSeries.C c : PS p σ) I * monomialValue₂ t I) = c
  rw [tsum_eq_single 0 fun I hI => by rw [mvPowerSeries_C_apply_ite, if_neg hI, zero_mul], mvPowerSeries_C_apply_ite, if_pos rfl,
    monomialValue_zero, mul_one]

theorem polydiscEval_zero {σ : Type} (t : σ → ℂ_[p]) : polydiscEval₂ (0 : PS p σ) t = 0 := by
  show (∑' I, (0 : ℂ_[p]) * monomialValue₂ t I) = 0
  simp

theorem polydiscEval_one {σ : Type} (t : σ → ℂ_[p]) : polydiscEval₂ (1 : PS p σ) t = 1 := by
  rw [← map_one (MvPowerSeries.C (σ := σ) (R := ℂ_[p]))]
  exact polydiscEval_C 1 t

def polydiscEvalAlgHom {σ : Type} [Finite σ] (t : σ → ℂ_[p]) (ht : ∀ i, ‖t i‖ < 1) : openPolydiscSubalgebra p σ →ₐ[ℂ_[p]] ℂ_[p] where
  toFun f := polydiscEval₂ f.1 t
  map_one' := polydiscEval_one t
  map_mul' f g := polydiscEval_mul ((mem_openPolydiscSubalgebra _).1 f.2) ((mem_openPolydiscSubalgebra _).1 g.2) ht
  map_zero' := polydiscEval_zero t
  map_add' f g := polydiscEval_add ((mem_openPolydiscSubalgebra _).1 f.2) ((mem_openPolydiscSubalgebra _).1 g.2) ht
  commutes' c := by
    show polydiscEval₂ (algebraMap ℂ_[p] (PS p σ) c) t = algebraMap ℂ_[p] ℂ_[p] c
    rw [MvPowerSeries.algebraMap_apply]
    exact polydiscEval_C _ t

open Classical in
def polydiscEvalAlgHomTotal {σ : Type} [Finite σ] (t : σ → ℂ_[p]) : openPolydiscSubalgebra p σ →ₐ[ℂ_[p]] ℂ_[p] :=
  if h : ∀ i, ‖t i‖ < 1 then polydiscEvalAlgHom t h else polydiscEvalAlgHom 0 (fun i => by simp)

theorem polydiscEvalAlgHomTotal_apply {σ : Type} [Finite σ] {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) (f : openPolydiscSubalgebra p σ) :
    polydiscEvalAlgHomTotal t f = polydiscEval₂ f.1 t := by
  unfold polydiscEvalAlgHomTotal
  rw [dif_pos ht]
  rfl

theorem exists_norm_eval_sub_le_of_norm_lt_one {σ : Type} [Finite σ] {f : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1)
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ s : σ → ℂ_[p], (∀ i, ‖s i - t i‖ ≤ ε) →
      (∀ i, ‖s i‖ < 1) ∧ ‖polydiscEval₂ f s - polydiscEval₂ f t‖ ≤ η := by
  obtain ⟨r, hr0, hr1, htr⟩ := exists_radius_lt_one_of_finite (fun i => ‖t i‖) ht
  obtain ⟨M, hM⟩ := hf r hr1 hr0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hM 0).trans (by simp))
  refine ⟨min r (η * r / (M + 1)), lt_min hr0 (by positivity), fun s hs => ?_⟩
  have hsr : ∀ i, ‖s i‖ ≤ r := fun i => by
    have e : s i = t i + (s i - t i) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (htr i).le ((hs i).trans (min_le_left _ _)))
  have hs1 : ∀ i, ‖s i‖ < 1 := fun i => (hsr i).trans_lt hr1
  refine ⟨hs1, ?_⟩
  have hc0 : 0 ≤ min r (η * r / (M + 1)) / r := by positivity
  have hcr : ∀ i, ‖s i - t i‖ ≤ min r (η * r / (M + 1)) / r * r := fun i => by
    rw [div_mul_cancel₀ _ hr0.ne']; exact hs i
  have hcη : min r (η * r / (M + 1)) / r ≤ η / (M + 1) := by
    rw [div_le_iff₀ hr0]
    calc min r (η * r / (M + 1)) ≤ η * r / (M + 1) := min_le_right _ _
      _ = η / (M + 1) * r := by ring
  have hd := (hasSum_polydiscEval hf hs1).sub (hasSum_polydiscEval hf ht)
  rw [← hd.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hη.le fun I => ?_
  rw [← mul_sub, norm_mul]
  have hp : (r ^ I.degree) ≠ 0 := pow_ne_zero _ hr0.ne'
  calc ‖f I‖ * ‖monomialValue₂ s I - monomialValue₂ t I‖
      ≤ (M * r⁻¹ ^ I.degree) * (min r (η * r / (M + 1)) / r * r ^ I.degree) :=
        mul_le_mul (hM I) (norm_monomialValue_sub_le hc0 hsr (fun i => (htr i).le) hcr I) (norm_nonneg _) (by positivity)
    _ = M * (min r (η * r / (M + 1)) / r) := by rw [inv_pow]; field_simp
    _ ≤ M * (η / (M + 1)) := mul_le_mul_of_nonneg_left hcη hM0
    _ ≤ η := by rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith

end
end ProPGrothendieck.SurfaceGroupOuterActions.B
