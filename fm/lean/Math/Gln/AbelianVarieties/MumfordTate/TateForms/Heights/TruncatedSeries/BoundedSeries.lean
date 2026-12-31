import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LU.S

section lusjo
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {V : Type}

def seriesCoeffNormLe (a : ℝ) (f : MvPowerSeries (Fin n) ℂ_[p]) : Prop := ∀ β, ‖MvPowerSeries.coeff β f‖ ≤ a

theorem seriesCoeffNormLe_nonneg {a : ℝ} {f : MvPowerSeries (Fin n) ℂ_[p]} (h : seriesCoeffNormLe a f) : 0 ≤ a :=
  (norm_nonneg _).trans (h 0)

theorem seriesCoeffNormLe_mono {a b : ℝ} {f : MvPowerSeries (Fin n) ℂ_[p]} (h : seriesCoeffNormLe a f) (hab : a ≤ b) :
    seriesCoeffNormLe b f := fun β => (h β).trans hab

theorem seriesCoeffNormLe_zero {a : ℝ} (ha : 0 ≤ a) : seriesCoeffNormLe (p := p) (n := n) a 0 := fun β => by simpa using ha

theorem seriesCoeffNormLe_add {a : ℝ} {f g : MvPowerSeries (Fin n) ℂ_[p]} (hf : seriesCoeffNormLe a f) (hg : seriesCoeffNormLe a g) :
    seriesCoeffNormLe a (f + g) := fun β => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf β) (hg β))

theorem seriesCoeffNormLe_sum {ι : Type} {a : ℝ} (ha : 0 ≤ a) (t : Finset ι) (f : ι → MvPowerSeries (Fin n) ℂ_[p])
    (h : ∀ i ∈ t, seriesCoeffNormLe a (f i)) : seriesCoeffNormLe a (∑ i ∈ t, f i) := fun β => by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha fun i hi => h i hi β

theorem seriesCoeffNormLe_mul {a b : ℝ} {f g : MvPowerSeries (Fin n) ℂ_[p]} (hf : seriesCoeffNormLe a f) (hg : seriesCoeffNormLe b g) :
    seriesCoeffNormLe (a * b) (f * g) := by
  intro β
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (seriesCoeffNormLe_nonneg hf) (seriesCoeffNormLe_nonneg hg)) fun q _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (seriesCoeffNormLe_nonneg hf)

theorem seriesCoeffNormLe_one : seriesCoeffNormLe (p := p) (n := n) 1 1 := by
  intro β; rw [MvPowerSeries.coeff_one]; split_ifs <;> simp

theorem seriesCoeffNormLe_pow {a : ℝ} {f : MvPowerSeries (Fin n) ℂ_[p]} (hf : seriesCoeffNormLe a f) (k : ℕ) :
    seriesCoeffNormLe (a ^ k) (f ^ k) := by
  induction k with
  | zero => simpa using seriesCoeffNormLe_one
  | succ k ih => rw [pow_succ, pow_succ]; exact seriesCoeffNormLe_mul ih hf

theorem seriesCoeffNormLe_prod {ι : Type} (t : Finset ι) (a : ι → ℝ) (f : ι → MvPowerSeries (Fin n) ℂ_[p])
    (h : ∀ i ∈ t, seriesCoeffNormLe (a i) (f i)) : seriesCoeffNormLe (∏ i ∈ t, a i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using seriesCoeffNormLe_one
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact seriesCoeffNormLe_mul (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem seriesCoeffNormLe_C (t : ℂ_[p]) : seriesCoeffNormLe (n := n) ‖t‖ (MvPowerSeries.C t) := by
  intro β; rw [MvPowerSeries.coeff_C]; split_ifs <;> simp

theorem seriesCoeffNormLe_X (i : Fin n) : seriesCoeffNormLe (p := p) 1 (MvPowerSeries.X i) := by
  intro β; rw [MvPowerSeries.coeff_X]; split_ifs <;> simp

theorem seriesCoeffNormLe_coordinateSeries (i₀ i : Fin n) : seriesCoeffNormLe (p := p) 1 (zt ℂ_[p] i₀ i) := by
  unfold zt; split_ifs
  · exact seriesCoeffNormLe_zero zero_le_one
  · exact seriesCoeffNormLe_X i

def polynomialSeriesCoeffNormLe (a : ℝ) (f : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) : Prop := ∀ α, seriesCoeffNormLe a (f.coeff α)

theorem polynomialSeriesCoeffNormLe_nonneg {a : ℝ} {f : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])} (h : polynomialSeriesCoeffNormLe a f) : 0 ≤ a :=
  seriesCoeffNormLe_nonneg (h 0)

theorem polynomialSeriesCoeffNormLe_mono {a b : ℝ} {f : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])} (h : polynomialSeriesCoeffNormLe a f) (hab : a ≤ b) :
    polynomialSeriesCoeffNormLe b f := fun α => seriesCoeffNormLe_mono (h α) hab

theorem polynomialSeriesCoeffNormLe_add {a : ℝ} {f g : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])} (hf : polynomialSeriesCoeffNormLe a f) (hg : polynomialSeriesCoeffNormLe a g) :
    polynomialSeriesCoeffNormLe a (f + g) := fun α => by rw [MvPolynomial.coeff_add]; exact seriesCoeffNormLe_add (hf α) (hg α)

theorem polynomialSeriesCoeffNormLe_sum {ι : Type} {a : ℝ} (ha : 0 ≤ a) (t : Finset ι) (f : ι → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))
    (h : ∀ i ∈ t, polynomialSeriesCoeffNormLe a (f i)) : polynomialSeriesCoeffNormLe a (∑ i ∈ t, f i) := fun α => by
  rw [coeff_sum]; exact seriesCoeffNormLe_sum ha _ _ fun i hi => h i hi α

theorem polynomialSeriesCoeffNormLe_mul {a b : ℝ} {f g : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])} (hf : polynomialSeriesCoeffNormLe a f) (hg : polynomialSeriesCoeffNormLe b g) :
    polynomialSeriesCoeffNormLe (a * b) (f * g) := fun α => by
  classical
  rw [coeff_mul]
  exact seriesCoeffNormLe_sum (mul_nonneg (polynomialSeriesCoeffNormLe_nonneg hf) (polynomialSeriesCoeffNormLe_nonneg hg)) _ _ fun q _ => seriesCoeffNormLe_mul (hf _) (hg _)

theorem polynomialSeriesCoeffNormLe_one : polynomialSeriesCoeffNormLe (p := p) (n := n) (V := V) 1 1 := fun α => by
  classical
  rw [coeff_one]; split_ifs
  · exact seriesCoeffNormLe_one
  · exact seriesCoeffNormLe_zero zero_le_one

theorem polynomialSeriesCoeffNormLe_pow {a : ℝ} {f : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])} (hf : polynomialSeriesCoeffNormLe a f) (k : ℕ) :
    polynomialSeriesCoeffNormLe (a ^ k) (f ^ k) := by
  induction k with
  | zero => simpa using polynomialSeriesCoeffNormLe_one
  | succ k ih => rw [pow_succ, pow_succ]; exact polynomialSeriesCoeffNormLe_mul ih hf

theorem polynomialSeriesCoeffNormLe_prod {ι : Type} (t : Finset ι) (a : ι → ℝ) (f : ι → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))
    (h : ∀ i ∈ t, polynomialSeriesCoeffNormLe (a i) (f i)) : polynomialSeriesCoeffNormLe (∏ i ∈ t, a i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using polynomialSeriesCoeffNormLe_one
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact polynomialSeriesCoeffNormLe_mul (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem polynomialSeriesCoeffNormLe_C {a : ℝ} {f : MvPowerSeries (Fin n) ℂ_[p]} (hf : seriesCoeffNormLe a f) :
    polynomialSeriesCoeffNormLe (V := V) a (C f) := fun α => by
  classical
  rw [coeff_C]; split_ifs
  · exact hf
  · exact seriesCoeffNormLe_zero (seriesCoeffNormLe_nonneg hf)

theorem polynomialSeriesCoeffNormLe_X (v : V) : polynomialSeriesCoeffNormLe (p := p) (n := n) 1 (X v) := fun α => by
  classical
  rw [coeff_X']; split_ifs
  · exact seriesCoeffNormLe_one
  · exact seriesCoeffNormLe_zero zero_le_one

theorem polynomialSeriesCoeffNormLe_C_add_X {a : ℝ} {f : MvPowerSeries (Fin n) ℂ_[p]} (hf : seriesCoeffNormLe a f) (ha : 1 ≤ a) (v : V) :
    polynomialSeriesCoeffNormLe a (C f + X v) := polynomialSeriesCoeffNormLe_add (polynomialSeriesCoeffNormLe_C hf) (polynomialSeriesCoeffNormLe_mono (polynomialSeriesCoeffNormLe_X v) ha)

theorem algebraMap_polynomialSeries_eq_C_C (t : ℂ_[p]) :
    algebraMap ℂ_[p] (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) t = C (MvPowerSeries.C t) := by
  first | rfl | simp [MvPolynomial.algebraMap_eq, MvPowerSeries.algebraMap_apply]

def vanishesBelowDegree₂ (N : ℕ) (f : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) : Prop :=
  ∀ (α : V →₀ ℕ) (β : Fin n →₀ ℕ), α.degree + β.degree < N → MvPowerSeries.coeff β (f.coeff α) = 0

theorem vanishesBelowDegree_mul {a b : ℕ} {f g : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])} (hf : vanishesBelowDegree₂ a f)
    (hg : vanishesBelowDegree₂ b g) : vanishesBelowDegree₂ (a + b) (f * g) := by
  classical
  intro α β h
  rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun r hr => ?_
  replace hq : q.1 + q.2 = α := by simpa using hq
  replace hr : r.1 + r.2 = β := by simpa using hr
  have h1 := map_add (Finsupp.degree (R := ℕ) (σ := V)) q.1 q.2
  have h2 := map_add (Finsupp.degree (R := ℕ) (σ := Fin n)) r.1 r.2
  rw [hq] at h1
  rw [hr] at h2
  by_cases h3 : q.1.degree + r.1.degree < a
  · rw [hf _ _ h3, zero_mul]
  · rw [hg _ _ (by omega), mul_zero]

theorem vanishesBelowDegree_pow {f : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])} (hf : vanishesBelowDegree₂ 1 f) (k : ℕ) :
    vanishesBelowDegree₂ k (f ^ k) := by
  induction k with
  | zero => intro α β h; omega
  | succ k ih => rw [pow_succ]; exact vanishesBelowDegree_mul ih hf

theorem vanishesBelowDegree_prod {ι : Type} (t : Finset ι) (k : ι → ℕ) (f : ι → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))
    (h : ∀ i ∈ t, vanishesBelowDegree₂ (k i) (f i)) : vanishesBelowDegree₂ (∑ i ∈ t, k i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro α β h; simp at h
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact vanishesBelowDegree_mul (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_coeff_coeff_aeval_le_of_degree_lt (ξ : Fin n → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))
    (hξ : ∀ i, polynomialSeriesCoeffNormLe 1 (ξ i) ∧ vanishesBelowDegree₂ 1 (ξ i)) (Δ : MvPolynomial (Fin n) ℂ_[p]) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hΔ : ∀ γ : Fin n →₀ ℕ, γ.degree < N → ‖Δ.coeff γ‖ ≤ δ) (α : V →₀ ℕ) (β : Fin n →₀ ℕ)
    (hαβ : α.degree + β.degree < N) : ‖MvPowerSeries.coeff β ((aeval ξ Δ).coeff α)‖ ≤ δ := by
  classical
  rw [aeval_def, eval₂_eq, coeff_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun γ _ => ?_
  have hB : polynomialSeriesCoeffNormLe (∏ i ∈ γ.support, (1 : ℝ) ^ γ i) (∏ i ∈ γ.support, ξ i ^ γ i) :=
    polynomialSeriesCoeffNormLe_prod _ _ _ fun i _ => polynomialSeriesCoeffNormLe_pow (hξ i).1 _
  simp only [one_pow, Finset.prod_const_one] at hB
  have hO : vanishesBelowDegree₂ (∑ i ∈ γ.support, γ i) (∏ i ∈ γ.support, ξ i ^ γ i) :=
    vanishesBelowDegree_prod _ _ _ fun i _ => vanishesBelowDegree_pow (hξ i).2 _
  rw [← Finsupp.degree_apply] at hO
  rw [algebraMap_polynomialSeries_eq_C_C, coeff_C_mul, MvPowerSeries.coeff_C_mul, norm_mul]
  by_cases hγ : γ.degree < N
  · calc _ ≤ δ * 1 := mul_le_mul (hΔ γ hγ) (hB α β) (norm_nonneg _) hδ
      _ = δ := mul_one δ
  · rw [hO α β (by omega), norm_zero, mul_zero]; exact hδ

theorem polynomialSeriesCoeffNormLe_aeval {ι : Type} (P : MvPolynomial ι ℤ) (v : ι → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))
    (H : ℝ) (e : ℕ) (hH : 1 ≤ H) (he : P.totalDegree ≤ e) (hv : ∀ j, polynomialSeriesCoeffNormLe H (v j)) :
    polynomialSeriesCoeffNormLe (H ^ e) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine polynomialSeriesCoeffNormLe_sum (by positivity) _ _ fun μ hμ => ?_
  have h1 : polynomialSeriesCoeffNormLe 1 (algebraMap ℤ (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) (P.coeff μ)) := by
    rw [eq_intCast, ← map_intCast (C : MvPowerSeries (Fin n) ℂ_[p] →+* _),
      ← map_intCast (MvPowerSeries.C : ℂ_[p] →+* MvPowerSeries (Fin n) ℂ_[p])]
    exact polynomialSeriesCoeffNormLe_C (seriesCoeffNormLe_mono (seriesCoeffNormLe_C _) (IsUltrametricDist.norm_intCast_le_one (R := ℂ_[p]) _))
  have h2 : polynomialSeriesCoeffNormLe (∏ i ∈ μ.support, H ^ μ i) (∏ i ∈ μ.support, v i ^ μ i) :=
    polynomialSeriesCoeffNormLe_prod _ _ _ fun i _ => polynomialSeriesCoeffNormLe_pow (hv i) _
  rw [Finset.prod_pow_eq_pow_sum] at h2
  have h3 : ∑ i ∈ μ.support, μ i ≤ e := (le_totalDegree hμ).trans he
  refine polynomialSeriesCoeffNormLe_mono (polynomialSeriesCoeffNormLe_mul h1 h2) ?_
  rw [one_mul]
  exact pow_le_pow_right₀ hH h3

theorem seriesCoeffNormLe_aeval_coordinateSeries (i₀ : Fin n) (w : MvPolynomial (Fin n) ℂ_[p]) (H : ℝ) (hH : 0 ≤ H)
    (hw : ∀ β, ‖w.coeff β‖ ≤ H) : seriesCoeffNormLe H (aeval (zt ℂ_[p] i₀) w) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine seriesCoeffNormLe_sum hH _ _ fun γ _ => ?_
  have h2 : seriesCoeffNormLe (∏ i ∈ γ.support, (1 : ℝ) ^ γ i) (∏ i ∈ γ.support, zt ℂ_[p] i₀ i ^ γ i) :=
    seriesCoeffNormLe_prod _ _ _ fun i _ => seriesCoeffNormLe_pow (seriesCoeffNormLe_coordinateSeries i₀ i) _
  simp only [one_pow, Finset.prod_const_one] at h2
  have h1 : algebraMap ℂ_[p] (MvPowerSeries (Fin n) ℂ_[p]) (w.coeff γ) = MvPowerSeries.C (w.coeff γ) := rfl
  rw [h1]
  exact seriesCoeffNormLe_mono (seriesCoeffNormLe_mul (seriesCoeffNormLe_C _) h2) (by rw [mul_one]; exact hw γ)

theorem constantCoeff_aeval_eq_aeval_constantCoeff {R P : Type} [CommRing R] [CommRing P] [Algebra R P] {ι : Type} (f : ι → MvPolynomial V P)
    (w : MvPolynomial ι R) : constantCoeff (aeval f w) = aeval (fun i => constantCoeff (f i)) w := by
  induction w using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_eq]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

end lusjo

section lusjo2
variable {p : ℕ} [Fact p.Prime]

theorem aeval_map_algebraMap_padicComplex {K B ι : Type} [Field K] [Algebra K ℂ_[p]] [CommRing B] [Algebra ℂ_[p] B] [Algebra K B]
    (h : ∀ r : K, algebraMap K B r = algebraMap ℂ_[p] B (algebraMap K ℂ_[p] r)) (f : ι → B) (w : MvPolynomial ι K) :
    aeval f (map (algebraMap K ℂ_[p]) w) = aeval f w := by
  have : (aeval (R := ℂ_[p]) f).toRingHom.comp (map (algebraMap K ℂ_[p])) = (aeval (R := K) f).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [h]) (fun i => by simp)
  exact RingHom.congr_fun this w

theorem sub_aeval_constantCoeff_C_add_X_eq_zero {n : ℕ} {V : Type} (i₀ : Fin n) (ι₀ : Fin n → V) (w : MvPolynomial (Fin n) ℂ_[p]) (v : V) :
    constantCoeff (C (aeval (zt ℂ_[p] i₀) w) + X v : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) -
      aeval (fun i => constantCoeff (C (zt ℂ_[p] i₀ i) + X (ι₀ i) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))) w = 0 := by
  have hc : (fun i => constantCoeff (C (zt ℂ_[p] i₀ i) + X (ι₀ i) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))) =
      zt ℂ_[p] i₀ := funext fun i => by rw [map_add, constantCoeff_C, constantCoeff_X, add_zero]
  rw [hc, map_add, constantCoeff_C, constantCoeff_X, add_zero, sub_self]

end lusjo2

section lusjo3
variable {p : ℕ} [Fact p.Prime]
theorem algebraMap_mvPowerSeries_eq_comp {K : Type} [Field K] [Algebra K ℂ_[p]] {n : ℕ} (r : K) :
    algebraMap K (MvPowerSeries (Fin n) ℂ_[p]) r =
      algebraMap ℂ_[p] (MvPowerSeries (Fin n) ℂ_[p]) (algebraMap K ℂ_[p] r) := by
  rw [MvPowerSeries.algebraMap_apply]
  rfl
end lusjo3

section lusjo4
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {V : Type}
theorem vanishesBelowDegree_C_add_X (f : MvPowerSeries (Fin n) ℂ_[p]) (v : V) (hf : MvPowerSeries.coeff 0 f = 0) :
    vanishesBelowDegree₂ 1 (C f + X v) := by
  classical
  intro α β h
  have hα : α = 0 := (Finsupp.degree_eq_zero_iff α).1 (by omega)
  have hβ : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
  subst hα hβ
  rw [MvPolynomial.coeff_add, coeff_C, coeff_X', map_add, if_pos rfl, hf, zero_add]
  have : Finsupp.single v 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [if_neg this, map_zero]

theorem coeff_zero_coordinateSeries (i₀ i : Fin n) : MvPowerSeries.coeff 0 (zt ℂ_[p] i₀ i) = 0 := by
  unfold zt; split_ifs <;> simp
end lusjo4

theorem jet_eq_ringHom_apply {V S : Type} [CommRing S] (w : V → S) (g : MvPolynomial V ℤ)
    (φ : MvPolynomial V ℤ →+* MvPolynomial V S) (hφ : ∀ u, φ (X u) = C (w u) + X u) : jt w g = φ g := by
  unfold jt
  exact RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (aeval fun u => C (w u) + X u).toRingHom) (g := φ)
    (fun r => RingHom.congr_fun (RingHom.ext_int (((aeval fun u => C (w u) + X u).toRingHom).comp C) (φ.comp C)) r)
    (fun u => by rw [hφ]; simp)) g

end MumfordTateTateForms.LU
