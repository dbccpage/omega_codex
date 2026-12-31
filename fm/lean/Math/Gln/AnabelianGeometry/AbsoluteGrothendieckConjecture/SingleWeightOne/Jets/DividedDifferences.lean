import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem multiIndexTotalDegree_add (a b : Fin g →₀ ℕ) : multiIndexTotalDegree (a + b) = multiIndexTotalDegree a + multiIndexTotalDegree b := by
  unfold multiIndexTotalDegree
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem multiIndexTotalDegree_single (i : Fin g) (m : ℕ) : multiIndexTotalDegree (Finsupp.single i m) = m := by
  unfold multiIndexTotalDegree
  exact Finsupp.sum_single_index rfl

theorem prod_pow_eq_pow_multiIndexTotalDegree (r : ℝ) (t : Fin g →₀ ℕ) :
    t.prod (fun _ e => r ^ e) = r ^ multiIndexTotalDegree t := by
  unfold multiIndexTotalDegree
  rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

theorem tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra {r : ℝ} {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    Tendsto (fun t => ‖coeff t f‖ * r ^ multiIndexTotalDegree t) cofinite (𝓝 0) := by
  have h : Tendsto (fun t : Fin g →₀ ℕ => ‖coeff t f‖ * t.prod (fun _ e => r ^ e)) cofinite
      (𝓝 0) := hf
  simpa only [prod_pow_eq_pow_multiIndexTotalDegree] using h

theorem mem_of_tend {r : ℝ} {f : MvPowerSeries (Fin g) ℂ_[p]}
    (h : Tendsto (fun t => ‖coeff t f‖ * r ^ multiIndexTotalDegree t) cofinite (𝓝 0)) :
    f ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  show Tendsto (fun t : Fin g →₀ ℕ => ‖coeff t f‖ * t.prod (fun _ e => r ^ e)) cofinite (𝓝 0)
  simpa only [prod_pow_eq_pow_multiIndexTotalDegree] using h

theorem norm_coeff_mul_pow_le_polyradiusGaussNorm₂ {r : ℝ} {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (t : Fin g →₀ ℕ) : ‖coeff t f‖ * r ^ multiIndexTotalDegree t ≤ polyradiusGaussNorm (fun _ => r) f := by
  have := norm_coeff_mul_le_polyradiusGaussNorm (show MvPowerSeries.IsRestricted (fun _ : Fin g => r) f from hf) t
  simpa only [prod_pow_eq_pow_multiIndexTotalDegree] using this

theorem polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le {r b : ℝ} {f : MvPowerSeries (Fin g) ℂ_[p]} (hb : 0 ≤ b)
    (h : ∀ t, ‖coeff t f‖ * r ^ multiIndexTotalDegree t ≤ b) : polyradiusGaussNorm (fun _ => r) f ≤ b :=
  polyradiusGaussNorm_le_of_forall_le hb fun t => by simpa only [prod_pow_eq_pow_multiIndexTotalDegree] using h t

theorem polyradiusGaussNorm_const_radius_nonneg (r : ℝ) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    0 ≤ polyradiusGaussNorm (fun _ => r) f := polyradiusGaussNorm_nonneg _ f

theorem mem_tateAlgebra_and_gaussNorm_le_of_dominated {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {f F : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (S : (Fin g →₀ ℕ) → Set (Fin g →₀ ℕ))
    (hS : ∀ t, {K | t ∈ S K}.Finite)
    (hdom : ∀ K (b : ℝ), 0 ≤ b → (∀ t ∈ S K, ‖coeff t f‖ * r ^ multiIndexTotalDegree t ≤ b) →
      ‖coeff K F‖ * r ^ multiIndexTotalDegree K ≤ c * b) :
    F ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧ polyradiusGaussNorm (fun _ => r) F ≤ c * polyradiusGaussNorm (fun _ => r) f := by
  have hG := polyradiusGaussNorm_const_radius_nonneg (p := p) r f
  refine ⟨mem_of_tend ?_, polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le (mul_nonneg hc.le hG) fun K =>
    hdom K _ hG fun t _ => norm_coeff_mul_pow_le_polyradiusGaussNorm₂ hf t⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / (2 * c) := div_pos hε (by positivity)
  have hB : {t | ¬ ‖coeff t f‖ * r ^ multiIndexTotalDegree t < ε / (2 * c)}.Finite :=
    Filter.eventually_cofinite.mp ((tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hf).eventually (gt_mem_nhds hε2))
  have hsub : {K | ¬ dist (‖coeff K F‖ * r ^ multiIndexTotalDegree K) 0 < ε} ⊆
      ⋃ t ∈ {t | ¬ ‖coeff t f‖ * r ^ multiIndexTotalDegree t < ε / (2 * c)}, {K | t ∈ S K} := by
    intro K hK
    by_contra hno
    apply hK
    have hb := hdom K (ε / (2 * c)) hε2.le fun t ht => by
      by_contra hlt
      exact hno (Set.mem_biUnion (x := t) (fun h => hlt h.le) ht)
    have h0 : 0 ≤ ‖coeff K F‖ * r ^ multiIndexTotalDegree K :=
      mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    calc ‖coeff K F‖ * r ^ multiIndexTotalDegree K ≤ c * (ε / (2 * c)) := hb
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  exact Filter.eventually_cofinite.mpr ((hB.biUnion fun t _ => hS t).subset hsub)

def evalOneVar (i : Fin g) (w : ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    MvPowerSeries (Fin g) ℂ_[p] :=
  fun K => if K i = 0 then ∑' m : ℕ, coeff (K + Finsupp.single i m) f * w ^ m else 0

def dividedDifference (i : Fin g) (w : ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) :
    MvPowerSeries (Fin g) ℂ_[p] :=
  fun K => ∑' m : ℕ, coeff (K + Finsupp.single i (m + 1)) f * w ^ m

theorem coeff_evalOneVar (i : Fin g) (w : ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p])
    (K : Fin g →₀ ℕ) : coeff K (evalOneVar i w f) =
      if K i = 0 then ∑' m : ℕ, coeff (K + Finsupp.single i m) f * w ^ m else 0 := rfl

theorem coeff_dividedDifference (i : Fin g) (w : ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p])
    (K : Fin g →₀ ℕ) : coeff K (dividedDifference i w f) =
      ∑' m : ℕ, coeff (K + Finsupp.single i (m + 1)) f * w ^ m := rfl

variable {r : ℝ} {w : ℂ_[p]} {f : MvPowerSeries (Fin g) ℂ_[p]}

theorem shift_tend (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (K : Fin g →₀ ℕ) (i : Fin g) (k : ℕ) :
    Tendsto (fun m : ℕ => ‖coeff (K + Finsupp.single i (m + k)) f‖ *
      r ^ multiIndexTotalDegree (K + Finsupp.single i (m + k))) cofinite (𝓝 0) := by
  have hinj : Function.Injective fun m : ℕ => K + Finsupp.single i (m + k) := by
    intro m m' h
    have := congrArg (fun F : Fin g →₀ ℕ => F i) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  exact (tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hf).comp hinj.tendsto_cofinite

theorem summable_coeff_add_single_mul_pow (hr : 0 < r) (hw : ‖w‖ ≤ r) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (K : Fin g →₀ ℕ) (i : Fin g) (k : ℕ) :
    Summable fun m : ℕ => coeff (K + Finsupp.single i (m + k)) f * w ^ m := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have hpos : 0 < r ^ (multiIndexTotalDegree K + k) := pow_pos hr _
  have ht := (shift_tend hf K i k).div_const (r ^ (multiIndexTotalDegree K + k))
  rw [zero_div] at ht
  refine squeeze_zero_norm (fun m => ?_) ht
  rw [norm_mul, norm_pow, le_div_iff₀ hpos, multiIndexTotalDegree_add, multiIndexTotalDegree_single]
  calc ‖coeff (K + Finsupp.single i (m + k)) f‖ * ‖w‖ ^ m * r ^ (multiIndexTotalDegree K + k)
      ≤ ‖coeff (K + Finsupp.single i (m + k)) f‖ * r ^ m * r ^ (multiIndexTotalDegree K + k) := by
        gcongr
    _ = ‖coeff (K + Finsupp.single i (m + k)) f‖ * r ^ (multiIndexTotalDegree K + (m + k)) := by
        rw [mul_assoc, ← pow_add]; ring_nf

theorem summable_coeff_mul_pow (hr : 0 < r) (hw : ‖w‖ ≤ r) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (K : Fin g →₀ ℕ) (i : Fin g) :
    Summable fun m : ℕ => coeff (K + Finsupp.single i m) f * w ^ m := by
  simpa using summable_coeff_add_single_mul_pow hr hw hf K i 0

theorem evalOneVar_dom (hr : 0 < r) (hw : ‖w‖ ≤ r) (i : Fin g) (K : Fin g →₀ ℕ) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ m : ℕ, ‖coeff (K + Finsupp.single i m) f‖ *
      r ^ multiIndexTotalDegree (K + Finsupp.single i m) ≤ b) :
    ‖coeff K (evalOneVar i w f)‖ * r ^ multiIndexTotalDegree K ≤ b := by
  have hpos : 0 < r ^ multiIndexTotalDegree K := pow_pos hr _
  rw [coeff_evalOneVar]
  split_ifs
  · rw [← le_div_iff₀ hpos]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m => ?_
    rw [le_div_iff₀ hpos, norm_mul, norm_pow]
    refine le_trans ?_ (h m)
    rw [multiIndexTotalDegree_add, multiIndexTotalDegree_single, pow_add]
    calc ‖coeff (K + Finsupp.single i m) f‖ * ‖w‖ ^ m * r ^ multiIndexTotalDegree K
        ≤ ‖coeff (K + Finsupp.single i m) f‖ * r ^ m * r ^ multiIndexTotalDegree K := by gcongr
      _ = _ := by ring
  · rw [norm_zero, zero_mul]; exact hb

theorem dividedDifference_dom (hr : 0 < r) (hw : ‖w‖ ≤ r) (i : Fin g) (K : Fin g →₀ ℕ) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ m : ℕ, ‖coeff (K + Finsupp.single i (m + 1)) f‖ *
      r ^ multiIndexTotalDegree (K + Finsupp.single i (m + 1)) ≤ b) :
    ‖coeff K (dividedDifference i w f)‖ * r ^ multiIndexTotalDegree K ≤ r⁻¹ * b := by
  have hpos : 0 < r ^ multiIndexTotalDegree K := pow_pos hr _
  rw [coeff_dividedDifference, ← le_div_iff₀ hpos]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m => ?_
  rw [le_div_iff₀ hpos, norm_mul, norm_pow]
  have h1 := h m
  rw [multiIndexTotalDegree_add, multiIndexTotalDegree_single] at h1
  have e : r ^ (multiIndexTotalDegree K + (m + 1)) = r * (r ^ m * r ^ multiIndexTotalDegree K) := by ring
  rw [e] at h1
  calc ‖coeff (K + Finsupp.single i (m + 1)) f‖ * ‖w‖ ^ m * r ^ multiIndexTotalDegree K
      ≤ ‖coeff (K + Finsupp.single i (m + 1)) f‖ * r ^ m * r ^ multiIndexTotalDegree K := by gcongr
    _ = r⁻¹ * (‖coeff (K + Finsupp.single i (m + 1)) f‖ * (r * (r ^ m * r ^ multiIndexTotalDegree K))) := by
        field_simp
    _ ≤ r⁻¹ * b := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr.le)

theorem finite_setOf_mem_range_add (t : Fin g →₀ ℕ) (F : ℕ → Fin g →₀ ℕ) (hF : ∀ K m, K ≤ K + F m) :
    {K : Fin g →₀ ℕ | t ∈ Set.range fun m => K + F m}.Finite := by
  refine (Set.finite_Iic t).subset fun K hK => ?_
  obtain ⟨m, hm⟩ := hK
  rw [Set.mem_Iic, ← hm]
  exact hF K m

theorem evalOneVar_mem (hr : 0 < r) (hw : ‖w‖ ≤ r) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (i : Fin g) :
    evalOneVar i w f ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧
      polyradiusGaussNorm (fun _ => r) (evalOneVar i w f) ≤ polyradiusGaussNorm (fun _ => r) f := by
  have := mem_tateAlgebra_and_gaussNorm_le_of_dominated (c := 1) hr one_pos hf (fun K => Set.range fun m => K + Finsupp.single i m)
    (fun t => finite_setOf_mem_range_add t _ fun K m => le_self_add) fun K b hb hK => by
      rw [one_mul]
      exact evalOneVar_dom hr hw i K b hb fun m => hK _ ⟨m, rfl⟩
  simpa using this

theorem dividedDifference_mem (hr : 0 < r) (hw : ‖w‖ ≤ r) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (i : Fin g) :
    dividedDifference i w f ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧
      polyradiusGaussNorm (fun _ => r) (dividedDifference i w f) ≤ r⁻¹ * polyradiusGaussNorm (fun _ => r) f :=
  mem_tateAlgebra_and_gaussNorm_le_of_dominated hr (inv_pos.2 hr) hf (fun K => Set.range fun m => K + Finsupp.single i (m + 1))
    (fun t => finite_setOf_mem_range_add t _ fun K m => le_self_add) fun K b hb hK =>
      dividedDifference_dom hr hw i K b hb fun m => hK _ ⟨m, rfl⟩

theorem eq_evalOneVar_add_mul_dividedDifference (hr : 0 < r) (hw : ‖w‖ ≤ r) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (i : Fin g) :
    f = evalOneVar i w f + (X i - C w) * dividedDifference i w f := by
  ext K
  have hS := summable_coeff_mul_pow hr hw hf K i
  have hsplit := hS.tsum_eq_zero_add
  simp only [Finsupp.single_zero, add_zero, pow_zero, mul_one] at hsplit
  have hshift : (∑' m : ℕ, coeff (K + Finsupp.single i (m + 1)) f * w ^ (m + 1)) =
      w * coeff K (dividedDifference i w f) := by
    rw [coeff_dividedDifference, ← tsum_mul_left]
    congr 1; funext m; ring
  rw [map_add, sub_mul, map_sub, coeff_C_mul, X_def, coeff_monomial_mul, coeff_evalOneVar]
  by_cases hK : K i = 0
  · have hn : ¬ Finsupp.single i 1 ≤ K := by
      rw [Finsupp.single_le_iff]; omega
    rw [if_pos hK, if_neg hn, hsplit, hshift]
    ring
  · have hle : Finsupp.single i 1 ≤ K := by
      rw [Finsupp.single_le_iff]; omega
    rw [if_neg hK, if_pos hle, one_mul, coeff_dividedDifference]
    have e : ∀ m : ℕ, K - Finsupp.single i 1 + Finsupp.single i (m + 1) =
        K + Finsupp.single i m := by
      intro m
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij; omega
      · omega
    simp_rw [e]
    rw [hsplit, ← hshift]
    ring

theorem evalOneVar_van (i j : Fin g) (hij : j ≠ i) (w : ℂ_[p]) (F : MvPowerSeries (Fin g) ℂ_[p])
    (K : Fin g →₀ ℕ) (hK : K j ≠ 0) (hF : ∀ K' : Fin g →₀ ℕ, K' j ≠ 0 → coeff K' F = 0) :
    coeff K (evalOneVar i w F) = 0 := by
  rw [coeff_evalOneVar]
  split_ifs
  · have h0 : ∀ m : ℕ, coeff (K + Finsupp.single i m) F = 0 := fun m => hF _ (by
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hij), add_zero]; exact hK)
    simp only [h0, zero_mul, tsum_zero]
  · rfl

theorem polyradiusGaussNorm_const_radius_zero (r : ℝ) : polyradiusGaussNorm (fun _ : Fin g => r) (0 : MvPowerSeries (Fin g) ℂ_[p]) = 0 := by
  simp [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero]

theorem decomp_set (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    (s : Finset (Fin g)) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    ∃ (c0 : MvPowerSeries (Fin g) ℂ_[p]) (G : Fin g → MvPowerSeries (Fin g) ℂ_[p]),
      c0 ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧ polyradiusGaussNorm (fun _ => r) c0 ≤ polyradiusGaussNorm (fun _ => r) f ∧
      (∀ K : Fin g →₀ ℕ, (∃ i ∈ s, K i ≠ 0) → coeff K c0 = 0) ∧
      (∀ i, G i ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧
        polyradiusGaussNorm (fun _ => r) (G i) ≤ r⁻¹ * polyradiusGaussNorm (fun _ => r) f) ∧
      f = c0 + ∑ i ∈ s, (X i - C (z i)) * G i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨f, 0, hf, le_rfl, fun K ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i),
      fun i => ⟨zero_mem _, ?_⟩, by simp⟩
    rw [Pi.zero_apply, polyradiusGaussNorm_const_radius_zero]
    exact mul_nonneg (inv_nonneg.2 hr.le) (polyradiusGaussNorm_const_radius_nonneg r f)
  | insert a s ha ih =>
    obtain ⟨c0, G, hc0, hgc0, hvan, hG, hsum⟩ := ih
    obtain ⟨hev, hgev⟩ := evalOneVar_mem hr (hz a) hc0 a
    obtain ⟨hdd, hgdd⟩ := dividedDifference_mem hr (hz a) hc0 a
    refine ⟨evalOneVar a (z a) c0, Function.update G a (dividedDifference a (z a) c0), hev,
      hgev.trans hgc0, ?_, ?_, ?_⟩
    · rintro K ⟨i, hi, hKi⟩
      rcases Finset.mem_insert.1 hi with rfl | his
      · rw [coeff_evalOneVar, if_neg hKi]
      · have hia : i ≠ a := fun h => ha (h ▸ his)
        exact evalOneVar_van a i hia _ c0 K hKi fun K' hK' => hvan K' ⟨i, his, hK'⟩
    · intro i
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self]
        exact ⟨hdd, hgdd.trans (mul_le_mul_of_nonneg_left hgc0 (inv_nonneg.2 hr.le))⟩
      · rw [Function.update_of_ne hia]
        exact hG i
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : ∑ i ∈ s, (X i - C (z i)) * Function.update G a (dividedDifference a (z a) c0) i =
          ∑ i ∈ s, (X i - C (z i)) * G i :=
        Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (show i ≠ a from fun h => ha (by rw [← h]; exact hi))]
      rw [hs]
      conv_lhs => rw [hsum, eq_evalOneVar_add_mul_dividedDifference hr (hz a) hc0 a]
      ring

theorem exists_eq_C_add_sum_X_sub_C_mul (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    ∃ (c : ℂ_[p]) (G : Fin g → MvPowerSeries (Fin g) ℂ_[p]),
      (∀ i, G i ∈ tateAlgebraEqualRadius ℂ_[p] g r ∧
        polyradiusGaussNorm (fun _ => r) (G i) ≤ r⁻¹ * polyradiusGaussNorm (fun _ => r) f) ∧
      f = C c + ∑ i, (X i - C (z i)) * G i := by
  classical
  obtain ⟨c0, G, -, -, hvan, hG, hsum⟩ := decomp_set hr hz Finset.univ hf
  refine ⟨constantCoeff c0, G, hG, ?_⟩
  have hc : c0 = C (constantCoeff c0) := by
    ext K
    rw [coeff_C]
    split_ifs with hK
    · subst hK; exact coeff_zero_eq_constantCoeff_apply c0
    · apply hvan
      by_contra h
      push Not at h
      exact hK (Finsupp.ext fun i => h i (Finset.mem_univ i))
  rw [← hc]
  exact hsum

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
