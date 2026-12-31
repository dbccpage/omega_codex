import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
section
open Matrix MeasureTheory Finset Topology Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.LanglandsLimit
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L LocalHarmonicAnalysis.Lr.G
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ}
  {P : Submodule ℂ (G 𝕜 n → ℂ)} {S : Subgroup (G 𝕜 n)}

theorem lowA {σ : URep (G 𝕜 n)} {a : σ.E} (ha : a ≠ 0) (A : Adm χ ν P S) {T}
    (tt : IsGKModuleMap (MonoidHom.id _) P (MatrixCoefficientModule σ a) T) (t0 : ∃ f ∈ P, T f ≠ 0) (b : Brk ν j) :
    ∃ (u v : σ.E) (L : ℝ), u ∈ KFiniteVectorSpace σ ∧ v ∈ KFiniteVectorSpace σ ∧ 0 < L ∧
      Tendsto (fun t : ℝ => t ^ (-((dk 𝕜 : ℝ) * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν))) *
        ‖⟪u, σ.ρ (at' 𝕜 n j t) v⟫_ℂ‖) (𝓝[>] 0) (𝓝 L) := by
  have hE : Ext 𝕜 := ext
  have hM : Mon 𝕜 := mon
  have hG : GK 𝕜 := gk
  have hP : Psi 𝕜 := psi
  have hI : Lr.Inv 𝕜 := Lr.inv
  have hB : Big 𝕜 := big
  obtain ⟨f1, hf1, f10⟩ := t0
  obtain ⟨u0, hu⟩ := (tt f1 hf1).1
  have u00 : u0.1 ≠ 0 := fun e => f10 (by rw [← hu, show u0 = 0 from Subtype.ext e, map_zero])
  obtain ⟨p, hp, e⟩ := standardModule_coefficients ext Lr.inv n σ a χ P T ha A.qc A.le A.gk tt u0
  have p0 : p ≠ 0 := by
    rintro rfl
    have := e f1 hf1 u0 hu.symm 1
    rw [show σ.ρ 1 u0.1 = u0.1 from (ur σ).one _] at this
    exact u00 (by simpa [Lr.pr] using this)
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, p k ≠ 0 := by
    by_contra! z
    refine p0 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A hp b k hb, z k hk, mul_zero]; rfl
  have tr : ∀ a f : G 𝕜 n → ℂ, Lr.pr (rt k0 a) f = fun g => Lr.pr a f (k0⁻¹ * g) := fun a f => funext fun g => by
    have := integral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k => conj (a k) * f (k * (k0⁻¹ * g))) ⟨k0, hk⟩
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left] at this
    exact this
  have g0 := (A.gk _ hp).2.2.1 k0 hk
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := hB n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A g0
  obtain ⟨f, hf, nz⟩ := exists_intertwining_integral_ne_zero hE hM hG hP μ A b g0 x (by simpa [rt] using h2)
  obtain ⟨w, hw⟩ := (tt f hf).1
  have e' := e f hf w hw.symm
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b g0 x hf
  have L := lim hE hM hG μ A.anti b (fc A hf) x.c db
  have F := fun t (ht : 0 < t) => form hc (fc A hf) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hf) x.e) ht fun y => x.e _ y (at_tri ht)
  refine ⟨w.1, σ.ρ k0 u0.1, c * ‖∫ X, inn f v X 1 ∂μ‖, w.2, rho_mem_VK_of_mem_KU σ hk u0.2, mul_pos c0 (norm_pos_iff.2 nz), ?_⟩
  refine ((L 1).2.norm.const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h1 := F t ht 1
  have h3 := coefficient_inv_eq_integral_compact hI A x hf (at' 𝕜 n j t * 1)
  rw [tr, h1] at h3
  simp only at h3
  have h4 := e' (k0⁻¹ * (at' 𝕜 n j t * 1)⁻¹)
  rw [h3] at h4
  have h6 : ‖⟪w.1, σ.ρ (at' 𝕜 n j t) (σ.ρ k0 u0.1)⟫_ℂ‖ = ‖⟪u0.1, σ.ρ (k0⁻¹ * (at' 𝕜 n j t * 1)⁻¹) w.1⟫_ℂ‖ := by
    rw [mul_one, ← _root_.mul_inv_rev, ← in_inv, (ur σ).mul, norm_inner_symm]
  rw [h6, h4, norm_mul, norm_mul, nrm A b ht, Complex.norm_real, Real.norm_of_nonneg c0.le]
  have q : t ^ (-((dk 𝕜 : ℝ) * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν))) *
      t ^ ((dk 𝕜 : ℝ) * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν)) = 1 := by
    rw [← Real.rpow_add ht]; simp
  linear_combination (-(c * ‖∫ X, inn f v X (nb j (t • X) * 1) ∂μ‖)) * q

theorem sum_lt (F : ℕ → ℝ) (h : j ≤ n) : ∑ a : Fin n with a.val < j, F a.val = ∑ i ∈ range j, F i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then F i else 0) n, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp only [mem_filter, mem_range]; omega

theorem sum_rho (m : ℝ) (j : ℕ) : ∑ i ∈ range j, ((m - 1) / 2 - (i : ℝ)) = j * (m - j) / 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sj_re_rhoB (h : j ≤ n) : sj j (fun a : Fin n => (rhoB n a).re) = j * (n - j) / 2 := by
  have e : ∀ a : Fin n, (rhoB n a).re = ((n : ℝ) - 1) / 2 - (a.val : ℝ) := fun a => by simp [rhoB]
  simp only [sj, e]
  rw [sum_lt (fun i => ((n : ℝ) - 1) / 2 - (i : ℝ)) h, sum_rho]

def LowN : Prop := ∀ (n : ℕ) (A : URep (LocalHarmonicAnalysis.Lr.G ℂ n)) (a : A.E) (p : Fin n → ℤ × ℂ) (j : ℕ), a ≠ 0 →
  Antitone (fun i => (p i).2.re) →
  Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (p i).1 (p i).2)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule A a) →
  LocalHarmonicAnalysis.Lr.Brk (fun i => (p i).2.re) j → 0 < j → j < n →
  ∃ (u v : A.E) (L : ℝ), u ∈ KFiniteVectorSpace A ∧ v ∈ KFiniteVectorSpace A ∧ 0 < L ∧
    Tendsto (fun t : ℝ => t ^ (-((j : ℝ) * (n - j) - 2 * LocalHarmonicAnalysis.Lr.L.sj j (fun i => (p i).2.re))) *
      ‖⟪u, A.ρ (LocalHarmonicAnalysis.Lr.L.at' ℂ n j t) v⟫_ℂ‖) (𝓝[>] 0) (𝓝 L)

theorem low : LowN := fun n A a p j a0 an m b _ _ => by
  obtain ⟨T, t, f, hf, t0⟩ := m
  rw [span_principalSeriesKFinite] at t hf
  obtain ⟨u, v, L, hu, hv, hL, h⟩ := lowA a0 (admissible_principalSeries_complex (fun i => (p i).1) (fun i => (p i).2) an) t ⟨f, hf, t0⟩ b
  refine ⟨u, v, L, hu, hv, hL, ?_⟩
  have d2 : (dk ℂ : ℝ) = 2 := by simp [dk, Complex.finrank_real_complex]
  rw [d2, sj_re_rhoB b.1] at h
  convert h using 5
  ring
end RankinSelbergTheory.LanglandsLimit
end
end
section
open MeasureTheory Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.H
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ}
instance : IsProbabilityMeasure (hm (MaximalCompactGL ℂ n)) := isProbabilityMeasure_hm _
instance : (hm (MaximalCompactGL ℂ n)).IsHaarMeasure := hm_isHaarMeasure _
theorem ph_eq_one_of_mem_KK_complex (ν : Fin n → ℝ) {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) : ph ν k = 1 := by
  simpa [L.sphericalFunction_one ext] using L.ph_mul_maximalCompact ext ν 1 hk
theorem sph (ν : Fin n → ℝ) (h y : G ℂ n) :
    ∫⁻ k : MaximalCompactGL ℂ n, ENNReal.ofReal (ph ν (h * (k.1 * y))) ∂hm _ =
      ENNReal.ofReal (ph ν h) * ∫⁻ k : MaximalCompactGL ℂ n, ENNReal.ofReal (ph ν (k.1 * y)) ∂hm _ := by
  obtain ⟨b, k0, hk0, hb, rfl⟩ := iwasawa_decomposition₂ h
  set P := ∏ a, ‖(b : Matrix (Fin n) (Fin n) ℂ) a a‖ ^ ((dk ℂ : ℝ) * (ν a + (rhoB n a).re))
  have P0 : 0 ≤ P := Finset.prod_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _
  have e : ∀ k : MaximalCompactGL ℂ n, ph ν (b * k0 * (k.1 * y)) = P * ph ν ((⟨k0, hk0⟩ * k : MaximalCompactGL ℂ n).1 * y) := fun k => by
    rw [mul_assoc, L.ph_blockTriangular_mul ext ν hb]; congr 1; simp only [Subgroup.coe_mul, mul_assoc]
  have e0 : ph ν (b * k0) = P := by rw [L.ph_blockTriangular_mul ext ν hb, ph_eq_one_of_mem_KK_complex ν hk0, mul_one]
  simp only [e, ENNReal.ofReal_mul P0, e0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_mul_left_eq_self (fun k : MaximalCompactGL ℂ n => ENNReal.ofReal (ph ν (k.1 * y))) ⟨k0, hk0⟩
theorem continuous_ph_complex (ν : Fin n → ℝ) : Continuous (ph (𝕜 := ℂ) (n := n) ν) := L.continuous_ph ext ν
theorem sph_int (ν : Fin n → ℝ) (y : G ℂ n) :
    ∫⁻ k : MaximalCompactGL ℂ n, ENNReal.ofReal (ph ν (k.1 * y)) ∂hm _ = ENNReal.ofReal (∫ k : MaximalCompactGL ℂ n, ph ν (k.1 * y) ∂hm _) := by
  have c : Continuous fun k : MaximalCompactGL ℂ n => ph ν (k.1 * y) := (continuous_ph_complex ν).comp (continuous_subtype_val.mul continuous_const)
  rw [ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun k => (L.sphericalFunction_pos _ _).le)]
theorem S1_bd {j : ℕ} {e : Fin n → ℝ} (he : Antitone e) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ D : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∫⁻ k : MaximalCompactGL ℂ n, ENNReal.ofReal (ph (-e) (k.1 * L.at' ℂ n j t)) ∂hm _ ≤
      ENNReal.ofReal (D * t ^ ((dk ℂ : ℝ) * ((L.sj j fun a => (rhoB n a).re) - L.sj j e - n * n * ε))) := by
  obtain ⟨c, c0, hc⟩ := big (𝕜 := ℂ) n j Measure.addHaar inferInstance
  obtain ⟨D, hD⟩ := L.upper ext mon gk (μ := Measure.addHaar) (c := c) (fun F hF e => (hc F hF e).2) he e0 e1
  refine ⟨D, fun t t0 t1 => ?_⟩
  rw [sph_int]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hD t t0 t1))
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by simp [ph_eq_one_of_mem_KK_complex e k.2])
theorem xi_inv (g : G ℂ n) : ∫ k : MaximalCompactGL ℂ n, ph 0 (k.1 * g) ∂hm _ = ∫ k : MaximalCompactGL ℂ n, ph 0 (k.1 * g⁻¹) ∂hm _ := by
  have c0 := continuous_ph_complex (n := n) 0
  have c1 := continuous_ph_complex (n := n) (-0)
  have cF : Continuous fun x : G ℂ n => (ph 0 (x * 1) : ℂ) * (ph (-0) (x * g⁻¹) : ℂ) := by fun_prop
  have d : L.InDualPrincipalSeries (fun x : G ℂ n => (ph 0 x : ℂ)) fun x => (ph (-0) x : ℂ) := L.du_ph_ph_neg ext 0
  have h := LocalHarmonicAnalysis.Lr.inv (𝕜 := ℂ) n _ cF (d 1 g⁻¹) g
  simp only [mul_one, neg_zero, mul_inv_cancel_right] at h
  have e1 : ∀ k : MaximalCompactGL ℂ n, (ph 0 (k.1 * g) : ℂ) * (ph 0 k.1 : ℂ) = (ph 0 (k.1 * g) : ℂ) := fun k => by rw [ph_eq_one_of_mem_KK_complex 0 k.2]; simp
  have e2 : ∀ k : MaximalCompactGL ℂ n, (ph 0 k.1 : ℂ) * (ph 0 (k.1 * g⁻¹) : ℂ) = (ph 0 (k.1 * g⁻¹) : ℂ) := fun k => by rw [ph_eq_one_of_mem_KK_complex 0 k.2]; simp
  simp only [e1, e2, integral_complex_ofReal] at h
  exact_mod_cast h
theorem S2_bd {j : ℕ} {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ D : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∫⁻ k : MaximalCompactGL ℂ n, ENNReal.ofReal (ph 0 (k.1 * (L.at' ℂ n j t)⁻¹)) ∂hm _ ≤
      ENNReal.ofReal (D * t ^ ((dk ℂ : ℝ) * ((L.sj j fun a => (rhoB n a).re) - n * n * ε))) := by
  obtain ⟨D, hD⟩ := S1_bd (n := n) (j := j) (e := 0) (fun _ _ _ => le_rfl) e0 e1
  refine ⟨D, fun t t0 t1 => ?_⟩
  have := hD t t0 t1
  rw [sph_int] at this ⊢
  rw [← xi_inv]
  simpa [L.sj] using this
end RankinSelbergTheory.H
end
end
