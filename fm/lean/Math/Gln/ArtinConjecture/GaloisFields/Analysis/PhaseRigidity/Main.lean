import Gln.ArtinConjecture.GaloisFields.Analysis.PhaseRigidity.PhaseNonconcentration
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Sequences
set_option autoImplicit false
open Filter Topology MeasureTheory Complex Metric
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.e_limit

lemma rigid {G : ℂ → ℂ} {b C x x' : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hd : DifferentiableOn ℂ G {u | -b < u.re})
    (hM : ∀ u : ℂ, -b < u.re → ‖G u‖ ≤ C * (1 + ‖u‖))
    (htop : Tendsto (fun σ : ℝ => G σ) atTop (𝓝 0))
    (hS : {t : ℝ | |t| ≤ 1 ∧ Real.sin ((G (t * I)).im + x * t + x') = 0}.Infinite) :
    ∀ σ : ℝ, 0 ≤ σ → G σ = 0 := by
  let H : Set ℂ := {u | -b < u.re}
  let U : Set ℂ := {u : ℂ | -b < u.re ∧ u.re < b}
  have hH : IsOpen H := isOpen_lt continuous_const continuous_re
  have hH' : IsOpen {u : ℂ | u.re < b} := isOpen_lt continuous_re continuous_const
  have hU : IsOpen U := hH.inter hH'
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  let G' : ℂ → ℂ := fun u => conj (G (-conj u))
  have hdG : ∀ u ∈ H, DifferentiableAt ℂ G u := fun u hu => hd.differentiableAt (hH.mem_nhds hu)
  have hdG' : ∀ u : ℂ, u.re < b → DifferentiableAt ℂ G' u := by
    intro u hu
    have h1 : G' = (conj ∘ G ∘ conj) ∘ fun z => -z := by
      funext z; simp [G']
    rw [h1]
    refine DifferentiableAt.comp u (differentiableAt_conj_conj_iff.2 (hdG _ ?_)) (by fun_prop)
    simp only [H, Set.mem_ofPred_eq, conj_re, neg_re]; linarith
  let K : ℂ → ℂ := fun u => G u - G' u + 2 * x * u + 2 * I * x'
  have hdK : ∀ u ∈ U, DifferentiableAt ℂ K u := fun u hu =>
    (((hdG u hu.1).sub (hdG' u hu.2)).add (by fun_prop)).add (by fun_prop)
  have hKt : ∀ t : ℝ, K (t * I) = 2 * I * (((G (t * I)).im + x * t + x' : ℝ) : ℂ) := by
    intro t
    simp only [K, G', map_mul, conj_ofReal, conj_I, mul_neg, neg_neg, ofReal_add, ofReal_mul]
    rw [sub_conj]; push_cast; ring
  let E₁ : ℂ → ℂ := fun u => exp (K u)
  have hE₁ : DifferentiableOn ℂ E₁ U := fun u hu => (hdK u hu).cexp.differentiableWithinAt
  have h1 : Set.EqOn E₁ (fun _ => 1) U := by
    let T : Set ℂ := (fun t : ℝ => (t : ℂ) * I) ''
      {t : ℝ | |t| ≤ 1 ∧ Real.sin ((G (t * I)).im + x * t + x') = 0}
    have hT : T.Infinite := hS.image (fun a _ a' _ h => by simpa using h)
    have hsub : T ⊆ (fun t : ℝ => (t : ℂ) * I) '' Set.Icc (-1) 1 :=
      Set.image_mono fun t ht => abs_le.1 ht.1
    obtain ⟨z₀, hz₀, hacc⟩ := hT.exists_accPt_of_subset_isCompact
      (isCompact_Icc.image (by fun_prop)) hsub
    have hz : z₀ ∈ U := by
      obtain ⟨t, -, rfl⟩ := hz₀
      simp [U, hb]
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hE₁.analyticOnNhd hU)
      analyticOnNhd_const hUc hz ((accPt_iff_frequently_nhdsNE.1 hacc).mono ?_)
    rintro z ⟨t, ⟨-, ht⟩, rfl⟩
    simp only [E₁, hKt]
    rw [show ∀ a : ℂ, 2 * I * a = a * I + a * I from fun a => by ring, exp_add, exp_mul_I,
      ← ofReal_sin, ← ofReal_cos, ht]
    have : Real.cos ((G (t * I)).im + x * t + x') * Real.cos ((G (t * I)).im + x * t + x') = 1 := by
      have := Real.sin_sq_add_cos_sq ((G (t * I)).im + x * t + x')
      rw [ht] at this
      linarith [sq (Real.cos ((G (t * I)).im + x * t + x'))]
    simp only [ofReal_zero, zero_mul, add_zero]
    exact_mod_cast this
  have hK' : Set.EqOn (deriv K) 0 U := by
    intro u hu
    have h2 : deriv E₁ u = exp (K u) * deriv K u := deriv_cexp (hdK u hu)
    have h3 : deriv E₁ u = 0 := by
      rw [(h1.eventuallyEq_of_mem (hU.mem_nhds hu)).deriv_eq, deriv_const]
    simpa [exp_ne_zero] using h2.symm.trans h3
  have hU0 : (0 : ℂ) ∈ U := by simp [U, hb]
  have hKc : ∀ u ∈ U, K u = K 0 := fun u hu => hU.is_const_of_deriv_eq_zero hUc
    (fun v hv => (hdK v hv).differentiableWithinAt) hK' hu hU0
  let κ : ℂ := K 0 - 2 * I * x'
  let E : ℂ → ℂ := fun u => if -b < u.re then G u + x * u else G' u - x * u + κ
  have hE2 : ∀ u : ℂ, u.re < b → E u = G' u - x * u + κ := by
    intro u hu
    simp only [E]
    split_ifs with h
    · simp only [κ, ← hKc u ⟨h, hu⟩, K]; ring
    · rfl
  have hdE : Differentiable ℂ E := by
    intro u
    rcases lt_or_ge (-b) u.re with h | h
    · refine ((hdG u h).add (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) * z) u)).congr_of_eventuallyEq ?_
      filter_upwards [hH.mem_nhds h] with z (hz : -b < z.re)
      simp [E, hz]
    · have h' : u.re < b := by linarith
      refine ((((hdG' u h')).sub (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) * z) u)).add_const κ).congr_of_eventuallyEq ?_
      filter_upwards [hH'.mem_nhds h'] with z hz
      exact hE2 z hz
  obtain ⟨A, hAdef⟩ : ∃ A, A = C + |x| + ‖κ‖ := ⟨_, rfl⟩
  have hA : ∀ u, ‖E u‖ ≤ A * (1 + ‖u‖) := by
    intro u
    have hx : ‖(x : ℂ) * u‖ = |x| * ‖u‖ := by rw [norm_mul, norm_real, Real.norm_eq_abs]
    have p1 := mul_nonneg (norm_nonneg κ) (norm_nonneg u)
    have p2 := abs_nonneg x
    have p3 := norm_nonneg κ
    simp only [E]
    split_ifs with h
    · refine (norm_add_le _ _).trans ?_
      rw [hx, hAdef]
      linarith [hM u h]
    · have h4 : ‖G' u‖ ≤ C * (1 + ‖u‖) := by
        simp only [G', norm_conj]
        refine (hM _ ?_).trans (by rw [norm_neg, norm_conj])
        simp only [neg_re, conj_re]; linarith
      refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h4 hx.le)) le_rfl).trans ?_)
      rw [hAdef]; linarith
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hbd : ∀ z, ‖deriv E z‖ ≤ 2 * A := by
    intro z
    have hR : 0 < 1 + ‖z‖ := by positivity
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le hR hdE.diffContOnCl
      (C := A * (2 * (1 + ‖z‖))) fun w hw => (hA w).trans (mul_le_mul_of_nonneg_left ?_ hA0)).trans_eq ?_
    · have := norm_le_norm_add_norm_sub' w z
      rw [mem_sphere_iff_norm] at hw
      linarith
    · field_simp
  have hd' : Differentiable ℂ (deriv E) := fun z => (hdE.analyticAt z).deriv.differentiableAt
  have hconst : ∀ z, deriv E z = deriv E 0 := fun z => hd'.apply_eq_apply_of_bounded
    ((isBounded_closedBall (x := (0 : ℂ)) (r := 2 * A)).subset (by
      rintro _ ⟨w, rfl⟩; simpa using hbd w)) z 0
  have hlin : ∀ z, E z = E 0 + deriv E 0 * z := by
    intro z
    have := is_const_of_deriv_eq_zero (f := fun z => E z - deriv E 0 * z) (by fun_prop)
      (fun w => by
        rw [deriv_fun_sub (hdE w) (by fun_prop), deriv_const_mul_field, deriv_id'', hconst w]
        simp) z 0
    linear_combination this
  have hG : ∀ σ : ℝ, 0 ≤ σ → G σ = E 0 + (deriv E 0 - x) * σ := by
    intro σ hσ
    have := hlin σ
    simp only [E, ofReal_re, if_pos (show -b < σ by linarith)] at this
    linear_combination this
  have ha : deriv E 0 - x = 0 := by
    have h5 := ((htop.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id)).sub htop).congr'
      (f₂ := fun _ : ℝ => deriv E 0 - x) (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
        simp only [Function.comp, id, hG σ hσ, hG (σ + 1) (by linarith)]
        push_cast; ring)
    rw [sub_zero] at h5
    exact tendsto_nhds_unique tendsto_const_nhds h5
  have hE0 : E 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds (f := atTop) (x := E 0)) (htop.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
    simp [hG σ hσ, ha]
  intro σ hσ
  simp [hG σ hσ, ha, hE0]

lemma sin_le (a : ℝ) (j : ℤ) : |Real.sin a| ≤ |a - j * Real.pi| := by
  have h : Real.sin (a - j * Real.pi) = (-1) ^ j * Real.sin a := Real.sin_sub_int_mul_pi a j
  have h' := Real.abs_sin_le_abs (x := a - j * Real.pi)
  rwa [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at h'

lemma core (β C : ℝ) (g : ℕ → ℂ → ℂ) (c : ℕ → ℕ → ℂ) (x x' ε : ℕ → ℝ) (hβ : 0 < β)
    (hd : ∀ e, DifferentiableOn ℂ (g e) {u | -β / 2 < u.re})
    (hM : ∀ e (u : ℂ), -β / 2 < u.re → ‖g e u‖ ≤ C * (1 + ‖u‖))
    (hc : ∀ e, c e 0 = 0 ∧ c e 1 = 0 ∧ ∀ n, ‖c e n‖ ≤ C * n)
    (hs : ∀ e (u : ℂ), 3 ≤ u.re → HasSum (fun n : ℕ => c e n * (n : ℂ) ^ (-u)) (g e u))
    (hε : Tendsto ε atTop (𝓝 0))
    (hv : ∀ e, 1 ≤ volume {t : ℝ | |t| ≤ 1 ∧ ∃ j : ℤ, |(g e (t * I)).im + x e * t + x' e - j * Real.pi| ≤ ε e}) :
    ∃ φ : ℕ → ℕ, ∀ n, Tendsto (fun k => c (φ k) n) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans ((hc 0).2.2 1)
  obtain ⟨b, hbdef⟩ : ∃ b, b = β / 2 := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbdef]; linarith
  simp only [neg_div, ← hbdef] at hd hM
  obtain ⟨M, hMdef⟩ : ∃ M, M = C * (2 + b / 2) / (b / 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hx : ∀ᶠ e in atTop, |x e| ≤ 2 * M + 1 := by
    filter_upwards [(tendsto_order.1 hε).2 (1 / 13) (by norm_num)] with e he
    by_contra hne
    obtain ⟨t, -, j, hj⟩ := nonempty_of_measure_ne_zero (one_pos.trans_le (hv e)).ne'
    have h0 : 0 ≤ ε e := (abs_nonneg _).trans hj
    have := (hv e).trans (count (ψ := fun t : ℝ => (g e (t * I)).im) hM0
      (fun s t hs ht => hMdef ▸ lip hC hb (hd e) (hM e) hs ht) (le_of_not_ge hne) h0 (by linarith))
    rw [ENNReal.one_le_ofReal] at this
    linarith
  let y : ℕ → ℝ := fun e => x' e - ⌊x' e / Real.pi⌋ * Real.pi
  have hy : ∀ e, y e ∈ Set.Icc 0 Real.pi := fun e => by
    have h1 := Int.floor_le (x' e / Real.pi)
    have h2 := Int.lt_floor_add_one (x' e / Real.pi)
    rw [le_div_iff₀ Real.pi_pos] at h1
    rw [div_lt_iff₀ Real.pi_pos] at h2
    simp only [Set.mem_Icc, y]; constructor <;> linarith
  have hKc : IsCompact ((Set.univ.pi fun n : ℕ => closedBall (0 : ℂ) (C * n)) ×ˢ
      (Set.Icc (-(2 * M + 1)) (2 * M + 1) ×ˢ Set.Icc 0 Real.pi)) :=
    (isCompact_univ_pi fun n => isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨l, x₀, y₀⟩, ⟨hl, -⟩, φ, hφ, hlim⟩ := hKc.tendsto_subseq' (x := fun e => (c e, x e, y e))
    (hx.mono fun e he => ⟨fun n _ => by simpa using (hc e).2.2 n, abs_le.1 he, hy e⟩).frequently
  rw [nhds_prod_eq, nhds_prod_eq, tendsto_prod_iff', tendsto_prod_iff'] at hlim
  obtain ⟨hcl, hxl, hyl⟩ := hlim
  rw [tendsto_pi_nhds] at hcl
  refine ⟨φ, ?_⟩
  have hl0 : l 0 = 0 := tendsto_nhds_unique (hcl 0) (by simp [(hc _).1])
  have hl1 : l 1 = 0 := tendsto_nhds_unique (hcl 1) (by simp [(hc _).2.1])
  have hln : ∀ n, ‖l n‖ ≤ C * n := fun n => by simpa using hl n trivial
  have h3 : ∀ u : ℂ, 3 ≤ u.re →
      Tendsto (fun k => g (φ k) u) atTop (𝓝 (∑' n : ℕ, l n * (n : ℂ) ^ (-u))) := fun u hu =>
    (dir_lim (a := fun k => c (φ k)) (fun k => (hc _).1) (fun k => (hc _).2.2) hcl hu).congr
      fun k => (hs _ u hu).tsum_eq
  obtain ⟨G, hdG, hG⟩ := exists_lim (g := fun k => g (φ k)) hC hb (fun k => hd _) (fun k => hM _)
    fun u hu => ⟨_, h3 u hu⟩
  have hGs : ∀ u : ℂ, 3 ≤ u.re → G u = ∑' n : ℕ, l n * (n : ℂ) ^ (-u) := fun u hu =>
    tendsto_nhds_unique (hG u (by linarith)).1 (h3 u hu)
  have htop : Tendsto (fun σ : ℝ => G σ) atTop (𝓝 0) := by
    refine (dir_top hl0 hl1 hln).congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with σ hσ
    exact (hGs σ (by simpa using hσ)).symm
  let P : ℕ → Set ℝ := fun k =>
    {t : ℝ | |t| ≤ 1 ∧ |Real.sin ((g (φ k) (t * I)).im + x (φ k) * t + y (φ k))| ≤ ε (φ k)}
  have hcont : ∀ k, Continuous fun t : ℝ => (g (φ k) (t * I)).im := fun k =>
    continuous_im.comp ((hd _).continuousOn.comp_continuous (by fun_prop) fun t => by simp [hb])
  have hPm : ∀ k, MeasurableSet (P k) := fun k =>
    ((isClosed_le continuous_abs continuous_const).inter
      (isClosed_le (((hcont k).add (by fun_prop)).add continuous_const |> Real.continuous_sin.comp).abs
        continuous_const)).measurableSet
  have hP : ∀ k, 1 ≤ volume (P k) := by
    refine fun k => (hv (φ k)).trans (measure_mono ?_)
    rintro t ⟨ht, j, hj⟩
    refine ⟨ht, (sin_le _ (j - ⌊x' (φ k) / Real.pi⌋)).trans (le_trans (le_of_eq ?_) hj)⟩
    congr 1; simp only [y]; push_cast; ring
  let W : ℕ → Set ℝ := fun m => ⋃ k ≥ m, P k
  have hWfin : volume (W 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := (-1 : ℝ)) (b := 1)).ne (measure_mono ?_)
    exact Set.iUnion₂_subset fun k _ t ht => abs_le.1 ht.1
  have hW : 1 ≤ volume (⋂ m, W m) := by
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop
      (fun m => (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hPm k).nullMeasurableSet)
      (fun m m' hm => Set.biUnion_subset_biUnion_left fun k hk => le_trans hm hk) ⟨0, hWfin⟩) fun m => ?_
    exact (hP m).trans (measure_mono (Set.subset_biUnion_of_mem (u := P) (show m ≥ m from le_rfl)))
  have hS : {t : ℝ | |t| ≤ 1 ∧ Real.sin ((G (t * I)).im + x₀ * t + y₀) = 0}.Infinite := by
    have hinf : (⋂ m, W m).Infinite := fun h => by simp [h.measure_zero volume] at hW
    refine hinf.mono fun t ht => ?_
    simp only [W, Set.mem_iInter, Set.mem_iUnion] at ht
    obtain ⟨k, -, hk⟩ := ht 0
    refine ⟨hk.1, abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))⟩
    have hψ := ((continuous_im.tendsto _).comp (hG (t * I) (by simp [hb])).1).add (hxl.mul_const t)
      |>.add hyl
    exact le_of_tendsto_of_tendsto_of_frequently (((Real.continuous_sin.tendsto _).comp hψ).abs)
      (hε.comp hφ.tendsto_atTop) (frequently_atTop.2 fun m => by
        obtain ⟨k, hkm, hk⟩ := ht m
        exact ⟨k, hkm, hk.2⟩)
  have hz := rigid hb hC hdG (fun u hu => (hG u hu).2) htop hS
  have hab : LSeries.abscissaOfAbsConv l ≠ ⊤ := by
    have hsum : LSeriesSummable l 3 := Summable.of_norm_bounded (summable_mul_rpow_neg_two C) fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
        exact term_le hl0 hln (by simp) n
    exact fun h => by simpa [h] using hsum.abscissaOfAbsConv_le
  have hLS : (fun σ : ℝ => LSeries l σ) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with σ hσ
    rw [Pi.zero_apply, ← hz σ (by linarith), hGs σ (by simpa using hσ)]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hl0]
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
  intro n
  have : l n = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hl0
    · exact (LSeries_eventually_eq_zero_iff'.1 hLS).resolve_right hab n hn
  exact this ▸ hcl n

end ArtinGaloisProofs.e_limit

namespace ArtinGalois.InducedDatumApproximation

theorem limit_holds : Limit := by
  intro β C g c x x' ε hβ hd hM hc hs hε hv n
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.e_limit.core β C (fun k => g (ns k)) (fun k => c (ns k)) (fun k => x (ns k))
    (fun k => x' (ns k)) (fun k => ε (ns k)) hβ (fun k => hd _) (fun k => hM _) (fun k => hc _)
    (fun k => hs _) (hε.comp hns) (fun k => hv _)
  exact ⟨φ, hφ n⟩

end ArtinGalois.InducedDatumApproximation
end
