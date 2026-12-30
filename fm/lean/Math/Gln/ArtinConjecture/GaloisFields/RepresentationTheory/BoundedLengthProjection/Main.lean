import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BoundedLengthProjection.TensorProjector
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BoundedLengthProjection.BoundedLengthFunctions
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.A6Core8
open ArtinGalois.BalanceStatements

theorem exists_cut (c η : ℝ) (hη : 0 < η) : ∃ M > (0 : ℝ), c * Real.exp (-M) ^ 2 ≤ η := by
  refine ⟨max 1 (c / η), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  have h2 := Real.add_one_le_exp (2 * max 1 (c / η))
  have h3 : c / η ≤ max 1 (c / η) := le_max_right _ _
  have h4 : c ≤ η * Real.exp (2 * max 1 (c / η)) := by
    rw [div_le_iff₀ hη] at h3
    nlinarith [lt_of_lt_of_le one_pos (le_max_left 1 (c / η))]
  have h5 : Real.exp (-max 1 (c / η)) ^ 2 = (Real.exp (2 * max 1 (c / η)))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [h5, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h4

theorem err_bound {I : Type} [Fintype I] (Z : I → Prop) (e : ℝ) (he : 0 ≤ e) (A : I → I → ℂ) (v : I → ℂ)
    (hA : ∀ t t', ‖A t t'‖ ≤ 1) (lx : I → ℝ) (hZ : ∀ t, Z t → lx t = e)
    (hfix : ∀ t, ∑ t', A t t' * ((lx t' : ℂ) * v t') = (lx t : ℂ) * v t) :
    ∑ t, ‖∑ t', (if Z t ∨ Z t' then (0 : ℂ) else A t t') * ((if Z t' then (0 : ℝ) else lx t' : ℝ) : ℂ) * v t' -
      ((if Z t then (0 : ℝ) else lx t : ℝ) : ℂ) * v t‖ ^ 2 ≤
      (Fintype.card I : ℝ) ^ 2 * e ^ 2 * ∑ t, ‖v t‖ ^ 2 := by
  have key : ∀ t, ‖∑ t', (if Z t ∨ Z t' then (0 : ℂ) else A t t') * ((if Z t' then (0 : ℝ) else lx t' : ℝ) : ℂ) * v t' -
      ((if Z t then (0 : ℝ) else lx t : ℝ) : ℂ) * v t‖ ≤ e * ∑ t', ‖v t'‖ := fun t => by
    by_cases ht : Z t
    · simp [ht, mul_nonneg he, Finset.sum_nonneg]
    · simp only [ht, false_or, if_false]
      rw [← hfix t, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
      by_cases h' : Z t'
      · simp only [h', if_true, zero_mul, zero_sub, norm_neg, norm_mul, hZ t' h', Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg he]
        exact mul_le_of_le_one_left (by positivity) (hA t t')
      · simp only [h', if_false, mul_assoc, sub_self, norm_zero]
        positivity
  calc _ ≤ ∑ _t : I, (e * ∑ t', ‖v t'‖) ^ 2 :=
        Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (key t) 2
    _ = Fintype.card I * e ^ 2 * (∑ t', ‖v t'‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ Fintype.card I * e ^ 2 * (Fintype.card I * ∑ t', ‖v t'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun t => ‖v t‖))
          (by positivity)
    _ = _ := by ring

section
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, CompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (μ : ∀ v, Measure (G v)) [∀ v, IsProbabilityMeasure (μ v)]

theorem integ' {f : (∀ v, G v) → ℝ} (hf : Continuous f) : Integrable f (Measure.pi μ) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {d : ℕ} {I : Type} [Fintype I] (k : (∀ v, G v) → E d) (S : Submodule ℂ (H d I))

def mass (x : I → ℝ) (t : I) : ℝ := ∫ g, ‖(S.map ((lam (d := d) fun s => Real.exp (x s) : H d I →L[ℂ] H d I) :
    H d I →ₗ[ℂ] H d I)).starProjection (iota t (k g))‖ ^ 2 ∂(Measure.pi μ)

theorem continuous_mass (hk : Continuous k) (hk1 : ∀ g, ‖k g‖ = 1) : Continuous (mass μ k S) := by
  refine continuous_pi fun t => ?_
  refine continuous_of_dominated (bound := fun _ => 1) (fun x => ?_) (fun x => ?_) (integrable_const _) ?_
  · exact (((ContinuousLinearMap.continuous _).comp ((iota t).continuous.comp hk)).norm.pow 2).aestronglyMeasurable
  · refine ae_of_all _ fun g => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_one₀ (norm_nonneg _) ((Submodule.norm_starProjection_apply_le _ _).trans ?_)
    rw [LinearIsometry.norm_map, hk1]
  · exact ae_of_all _ fun g => ((continuous_proj S).clm_apply continuous_const).norm.pow 2
end

set_option maxHeartbeats 800000 in
theorem core (hB : Balance) (hK : Kern) : Core := by
  intro M nq ς hς
  obtain ⟨K, hK⟩ := hK M nq ς hς
  refine ⟨max K 0, ?_⟩
  intro V _ G _ _ _ _ _ _ _ _ μ _ _ q Eg hG I _ _ W _ Y Y₃ η hY hY₃ hη hW
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with hD | hD
  · have hW0 : W = ⊥ := Submodule.finrank_eq_zero.1 hD
    refine ⟨fun _ => 1, 0, 0, fun _ => ⟨zero_le_one, le_rfl⟩, ⟨Classical.arbitrary I, rfl⟩,
      fun t t' => ⟨Submodule.zero_mem _, fun _ _ => rfl, by simp, continuous_const, ?_, ?_⟩, ?_⟩
    · simp [hD]
    · simp only [Pi.zero_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      positivity
    · intro w hw g
      rw [hW0, Submodule.mem_bot] at hw
      simp [hw]
  · obtain ⟨d, k, hkc, hk1, hkU, htr, htrunc⟩ := hK V G μ q Eg hG Y hY
    let S := spn k W
    let m₀ : ℝ := 4 * Module.finrank ℂ W * Y ^ ς / Fintype.card I
    have hm₀ : 0 < m₀ := by
      have : (0 : ℝ) < Module.finrank ℂ W := by exact_mod_cast hD
      have : (0 : ℝ) < Y ^ ς := Real.rpow_pos_of_pos (by linarith) _
      have : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
      positivity
    obtain ⟨b, hb, hbη⟩ := exists_cut ((Fintype.card I : ℝ) ^ 2) η hη
    obtain ⟨x, hx, ⟨t₀, ht₀⟩, hxm⟩ := hB I b m₀ (mass μ k S) hb hm₀ (continuous_mass μ k S hkc hk1).continuousOn
      (fun x _ => by
        have hle : ∀ w ∈ W.map (scale₃ fun s => Real.exp (x s)), ∀ t, w t ∈ BoundedLengthSpan q Eg Y := by
          rintro _ ⟨w, hw, rfl⟩ t
          exact Submodule.smul_mem _ _ (hW w hw t).1
        have h := htr I (W.map (scale₃ fun s => Real.exp (x s))) hle
        have hs := spn_map_scl k W fun s => Real.exp (x s)
        rw [spn] at hs
        simp only [← iota_apply, hs] at h
        rw [integral_finsetSum] at h
        · refine h.trans (le_trans ?_ (le_of_eq (?_ : 2 * (Module.finrank ℂ W : ℝ) * Y ^ ς = _)))
          · have := Submodule.finrank_map_le (scale₃ fun s => Real.exp (x s)) W
            have : (0 : ℝ) ≤ Y ^ ς := Real.rpow_nonneg (by linarith) _
            gcongr
          · have : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
            simp only [m₀]
            field_simp
            ring
        · exact fun t _ => integ' μ
            (((ContinuousLinearMap.continuous _).comp ((iota t).continuous.comp hkc)).norm.pow 2))
    let Z : I → Prop := fun t => x t = -b
    let lx : I → ℝ := fun t => Real.exp (x t)
    let W' := W.map (scale₃ lx)
    let S' := spn k W'
    have hS' : S' = S.map ((lam (d := d) fun s => Real.exp (x s) : H d I →L[ℂ] H d I) : H d I →ₗ[ℂ] H d I) :=
      spn_map_scl k W lx
    have hW' : ∀ w ∈ W', ∀ t, IsClass (w t) := by
      rintro _ ⟨w, hw, rfl⟩ t a g
      exact congrArg (fun z => (lx t : ℂ) * z) ((hW w hw t).2 a g)
    let T : I → I → (E d →L[ℂ] E d) := fun t t' => if Z t ∨ Z t' then 0 else entryOperator S'.starProjection t t'
    let A : I → I → (∀ v, G v) → ℂ := fun t t' g => ⟪iota t (k g), S'.starProjection (iota t' (k g))⟫_ℂ
    let P₀ : I → I → (∀ v, G v) → ℂ := fun t t' g => if Z t ∨ Z t' then 0 else A t t' g
    have hAc : ∀ t t', Continuous (A t t') := fun t t' => Continuous.inner ((iota t).continuous.comp hkc)
      ((ContinuousLinearMap.continuous _).comp ((iota t').continuous.comp hkc))
    have hP₀T : ∀ t t', P₀ t t' = fun g => ⟪k g, T t t' (k g)⟫_ℂ := fun t t' => by
      funext g
      simp only [P₀, T, A]
      split_ifs
      · simp
      · rw [inner_entryOperator]
    have hPc : ∀ t t', Continuous (P₀ t t') := fun t t' => by
      by_cases h : Z t ∨ Z t'
      · simp only [P₀, h, if_true]; exact continuous_const
      · simp only [P₀, h, if_false]; exact hAc t t'
    choose P hP using fun t t' => exists_isProjectionOnto (l := Y₃) μ hG (hPc t t')
    refine ⟨fun t => if Z t then 0 else lx t, P, P₀, ?_, ?_, fun t t' => ⟨(hP t t').1, ?_, ?_, hPc t t', ?_, ?_⟩, ?_⟩
    · intro t
      beta_reduce
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (hx t trivial).2⟩
    · refine ⟨t₀, ?_⟩
      have h : ¬ Z t₀ := by
        simp only [Z, ht₀]
        linarith
      simp [h, lx, ht₀]
    · refine isClass_projection μ hG (hPc t t') (fun a g => ?_) (hP t t')
      obtain ⟨U, hU⟩ := hkU a
      simp only [P₀, A, S', ent_conj k W' hW' a g U hU]
    · refine isProjectionOnto_unique μ hG (hPc t' t) (hP t' t) ?_
      have e : P₀ t' t = star (P₀ t t') := by
        funext g
        simp only [P₀, A, Pi.star_apply, or_comm (a := Z t')]
        split_ifs
        · simp
        · exact ent_symm S' t t' (k g)
      rw [e]
      exact isProjectionOnto_star μ hG (hP t t')
    · by_cases h : Z t ∨ Z t'
      · simp only [P₀, h, if_true, norm_zero, integral_zero]
        exact hm₀.le
      · simp only [P₀, h, if_false]
        rw [not_or] at h
        have hi : ∀ s, Integrable (fun g => ‖S'.starProjection (iota s (k g))‖ ^ 2) (Measure.pi μ) := fun s =>
          integ' μ (((ContinuousLinearMap.continuous _).comp ((iota s).continuous.comp hkc)).norm.pow 2)
        refine (integral_mono (integ' μ (hAc t t').norm) (((hi t).add (hi t')).div_const 2)
          fun g => norm_ent_le S' t t' (k g)).trans ?_
        simp only [Pi.add_apply]
        rw [integral_div, integral_add (hi t) (hi t'), hS']
        have h1 := hxm t h.1
        have h2 := hxm t' h.2
        simp only [mass] at h1 h2
        change _ ≤ m₀
        linarith
    · let hh : (∀ v, G v) → ℂ := fun g => conj (P₀ t t' g - P t t' g)
      have hPP := len_continuous hG (hP t t').1
      have hhc : Continuous hh := continuous_conj.comp ((hPc t t').sub hPP)
      have horth : ∀ f ∈ BoundedLengthSpan q Eg Y₃, ∫ g, hh g * f g ∂(Measure.pi μ) = 0 := fun f hf => by
        have h := congrArg conj ((hP t t').2 _ (len_star hG hf))
        rw [← integral_conj, map_zero] at h
        simpa [hh] using h
      have hT : ‖T t t'‖ ≤ 1 := by
        simp only [T]
        split_ifs
        · simp
        · exact norm_entryOperator_le_one S' t t'
      have h := htrunc (T t t') Y₃ hh hT hY₃ hhc horth
      have e : ∫ g, hh g * ⟪k g, T t t' (k g)⟫_ℂ ∂(Measure.pi μ) =
          ((∫ g, ‖P t t' g - P₀ t t' g‖ ^ 2 ∂(Measure.pi μ) : ℝ) : ℂ) := by
        have e1 : ∀ g, hh g * ⟪k g, T t t' (k g)⟫_ℂ =
            ((‖P t t' g - P₀ t t' g‖ ^ 2 : ℝ) : ℂ) + hh g * P t t' g := fun g => by
          rw [← congrFun (hP₀T t t') g, norm_sub_rev, Complex.ofReal_pow, ← Complex.conj_mul']
          simp only [hh]
          ring
        simp only [e1]
        refine (integral_add (integ μ (continuous_ofReal.comp ((hPP.sub (hPc t t')).norm.pow 2)))
          (integ μ (hhc.mul hPP))).trans ?_
        simp only [Pi.mul_apply, horth _ (hP t t').1, add_zero]
        exact integral_complex_ofReal
      have e2 : ∫ g, ‖hh g‖ ^ 2 ∂(Measure.pi μ) = ∫ g, ‖P t t' g - P₀ t t' g‖ ^ 2 ∂(Measure.pi μ) := by
        simp only [hh, RCLike.norm_conj, norm_sub_rev (P t t' _)]
      rw [e, e2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      have hy : 0 ≤ Y₃ ^ (-ς / 4) := Real.rpow_nonneg (by linarith) _
      rcases eq_or_lt_of_le ((integral_nonneg (fun g => sq_nonneg _)) : 0 ≤ ∫ g, ‖P t t' g - P₀ t t' g‖ ^ 2 ∂(Measure.pi μ)) with h0 | h0
      · rw [← h0]
        exact mul_nonneg (le_max_right _ _) hy
      · rw [sq] at h
        exact (le_of_mul_le_mul_right h h0).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hy)
    · intro w hw g
      refine (err_bound Z (Real.exp (-b)) (Real.exp_pos _).le (fun t t' => A t t' g) (fun t => w t g)
        (fun t t' => norm_ent_le_one S' t t' (hk1 g)) lx (fun t h => by simp only [lx, show x t = -b from h])
        (fun t => ?_)).trans ?_
      · exact ent_fix S' t (hk1 g) (fun s => (lx s : ℂ) * w s g)
          (Submodule.subset_span ⟨g, scale₃ lx w, ⟨w, hw, rfl⟩, rfl⟩)
      · exact mul_le_mul_of_nonneg_right hbη (by positivity)

end ArtinGaloisProofs.A6Core8

theorem ArtinGalois.MeanValueTheory.core8_holds : ArtinGalois.MeanValueTheory.BalanceCoreReduction := fun hB hK => ArtinGaloisProofs.A6Core8.core hB hK
