import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Topology
open Matrix MeasureTheory Filter
namespace ArtinAllFieldsLemmas.SignedFundamentalDomain

abbrev Mx (n : ℕ) : Type := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
abbrev Vx (n : ℕ) : Type := Fin (n + 1) → ℝ

variable {n : ℕ}

def InCone (x : Vx n) (w : Mx n) : Prop := ∃ t : Vx n, (∀ i, 0 < t i) ∧ x = ∑ i, t i • w i

def cc (x : Vx n) (w : Mx n) : ℤ := (SignType.sign w.det : ℤ) * if InCone x w then 1 else 0

def coef (x : Vx n) (w : Mx n) : Vx n := x ᵥ* w⁻¹

def G1 (x : Vx n) (w : Mx n) : Prop := w.det ≠ 0 → ∀ i, coef x w i ≠ 0

def G2 (x : Vx n) (w : Mx n) : Prop := w.det = 0 → x ∉ Submodule.span ℝ (Set.range fun i => w i)

theorem coef_eq {x t : Vx n} {w : Mx n} (hw : w.det ≠ 0) (h : x = ∑ i, t i • w i) : coef x w = t := by
  rw [← Matrix.vecMul_eq_sum] at h
  rw [coef, h, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hw), Matrix.vecMul_one]

theorem sum_coef {x : Vx n} {w : Mx n} (hw : w.det ≠ 0) : x = ∑ i, coef x w i • w i := by
  rw [← Matrix.vecMul_eq_sum, coef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hw),
    Matrix.vecMul_one]

theorem inCone_iff {x : Vx n} {w : Mx n} (hw : w.det ≠ 0) : InCone x w ↔ ∀ i, 0 < coef x w i := by
  constructor
  · rintro ⟨t, ht, e⟩
    rw [coef_eq hw e]
    exact ht
  · exact fun h => ⟨coef x w, h, sum_coef hw⟩

theorem cc_eq {x : Vx n} {w : Mx n} (hw : w.det ≠ 0) :
    cc x w = (SignType.sign w.det : ℤ) * if ∀ i, 0 < coef x w i then 1 else 0 := by
  simp only [cc, inCone_iff hw]

theorem ae_G1 (w : Mx n) : ∀ᵐ x : Vx n, G1 x w := by
  by_cases hw : w.det = 0
  · exact Eventually.of_forall fun x h => absurd hw h
  have : ∀ᵐ x : Vx n, ∀ i, coef x w i ≠ 0 := by
    refine ae_all_iff.2 fun i => ?_
    rw [ae_iff]
    have hs : {x : Vx n | ¬ coef x w i ≠ 0}
        = ((LinearMap.proj i).comp (Matrix.vecMulLinear w⁻¹)).ker := by
      ext x; simp [coef]
    rw [hs]
    apply Measure.addHaar_submodule
    intro h
    have h1 : w i ∈ ((LinearMap.proj i).comp (Matrix.vecMulLinear w⁻¹)).ker := by rw [h]; trivial
    have h2 : coef (w i) w = Pi.single i 1 :=
      coef_eq hw (by rw [Finset.sum_eq_single i] <;> simp +contextual)
    simp [← coef.eq_def, h2] at h1
  filter_upwards [this] with x hx using fun _ => hx

theorem ae_G2 (w : Mx n) : ∀ᵐ x : Vx n, G2 x w := by
  by_cases hw : w.det = 0
  swap
  · exact Eventually.of_forall fun x h => absurd h hw
  have : ∀ᵐ x : Vx n, x ∉ Submodule.span ℝ (Set.range fun i => w i) := by
    rw [ae_iff]
    simp only [not_not]
    refine Measure.addHaar_submodule volume (Submodule.span ℝ (Set.range fun i => w i)) ?_
    intro h
    have hr : w.rank = n + 1 := by
      rw [Matrix.rank_eq_finrank_span_row]
      show Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => w i)) = n + 1
      rw [h]; simp
    have hli : LinearIndependent ℝ (fun i => w i) := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h]; simp
    exact (Matrix.linearIndependent_rows_iff_isUnit.1 hli).map Matrix.detMonoidHom |>.ne_zero (by simpa using hw)
  filter_upwards [this] with x hx using fun _ => hx

theorem cc_eventually {x₀ : Vx n} {w₀ : Mx n} (h1 : G1 x₀ w₀) (h2 : G2 x₀ w₀)
    (hpos : ∀ i, 0 < ∑ j, w₀ i j) :
    ∀ᶠ p : Vx n × Mx n in 𝓝 (x₀, w₀), cc p.1 p.2 = cc x₀ w₀ := by
  by_cases hw : w₀.det = 0
  · obtain ⟨f, hf, hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (h2 hw) inferInstance
    have hf0 : ∀ i, f (w₀ i) = 0 := fun i => by
      have : f (w₀ i) ∈ (Submodule.span ℝ (Set.range fun i => w₀ i)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rwa [hbot, Submodule.mem_bot] at this
    obtain ⟨δ, hδ, hx⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 < (f x₀) ^ 2 - δ * ∑ j, x₀ j := by
      have hc : Tendsto (fun δ : ℝ => (f x₀) ^ 2 - δ * ∑ j, x₀ j) (𝓝[>] 0) (𝓝 ((f x₀) ^ 2)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        exact (by fun_prop : Continuous fun δ : ℝ => (f x₀) ^ 2 - δ * ∑ j, x₀ j).tendsto' 0 _ (by simp)
      exact (eventually_mem_nhdsWithin.and (hc.eventually (eventually_gt_nhds (by positivity)))).exists
    let g : Vx n → ℝ := fun v => f x₀ * f v - δ * ∑ j, v j
    have hg : Continuous g := by
      have := f.continuous_of_finiteDimensional
      fun_prop
    have e1 : ∀ᶠ p : Vx n × Mx n in 𝓝 (x₀, w₀), 0 < g p.1 :=
      (hg.comp continuous_fst).continuousAt.eventually (eventually_gt_nhds (by simpa [g, ← sq] using hx))
    have e2 : ∀ᶠ p : Vx n × Mx n in 𝓝 (x₀, w₀), ∀ i, g (p.2 i) < 0 := by
      refine eventually_all.2 fun i => ?_
      exact (hg.comp ((continuous_apply i).comp continuous_snd)).continuousAt.eventually
        (eventually_lt_nhds (by simp [g, hf0 i]; exact mul_pos hδ (hpos i)))
    filter_upwards [e1, e2] with p a b
    have hn : ¬ InCone p.1 p.2 := by
      rintro ⟨t, ht, e⟩
      have : g p.1 = ∑ i, t i * g (p.2 i) := by
        rw [e]
        simp only [g, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
      have : ∑ i, t i * g (p.2 i) < 0 :=
        Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (ht i) (b i)) Finset.univ_nonempty
      linarith
    simp [cc, hn, hw]
  · have hco : ContinuousAt (fun p : Vx n × Mx n => coef p.1 p.2) (x₀, w₀) := by
      have hi : ContinuousAt (fun A : Mx n => A⁻¹) w₀ :=
        continuousAt_matrix_inv _ (by
          rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hw)
      have hm : Continuous fun q : Vx n × Mx n => q.1 ᵥ* q.2 := continuous_fst.matrix_vecMul continuous_snd
      exact hm.continuousAt.comp (continuousAt_fst.prodMk (hi.comp continuousAt_snd))
    have hdet : ContinuousAt (fun p : Vx n × Mx n => p.2.det) (x₀, w₀) :=
      (continuous_snd.matrix_det).continuousAt
    have e0 : ∀ᶠ p : Vx n × Mx n in 𝓝 (x₀, w₀), SignType.sign p.2.det = SignType.sign w₀.det := by
      rcases lt_or_gt_of_ne hw with h | h
      · filter_upwards [hdet.eventually (eventually_lt_nhds h)] with p hp
        rw [sign_neg h, sign_neg hp]
      · filter_upwards [hdet.eventually (eventually_gt_nhds h)] with p hp
        rw [sign_pos h, sign_pos hp]
    have e1 : ∀ᶠ p : Vx n × Mx n in 𝓝 (x₀, w₀), ∀ i, (0 < coef p.1 p.2 i ↔ 0 < coef x₀ w₀ i) := by
      refine eventually_all.2 fun i => ?_
      have hci := ((continuous_apply i).continuousAt.comp hco)
      rcases lt_or_gt_of_ne (h1 hw i) with h | h
      · filter_upwards [hci.eventually (eventually_lt_nhds h)] with p hp
        exact ⟨fun a => absurd a (not_lt.2 (le_of_lt hp)), fun a => absurd a (not_lt.2 h.le)⟩
      · filter_upwards [hci.eventually (eventually_gt_nhds h)] with p hp
        exact ⟨fun _ => h, fun _ => hp⟩
    filter_upwards [e0, e1, hdet.eventually (eventually_ne_nhds hw)] with p a b c
    rw [cc_eq c, cc_eq hw, a]
    congr 1
    exact if_congr (forall_congr' b) rfl rfl

end ArtinAllFieldsLemmas.SignedFundamentalDomain
