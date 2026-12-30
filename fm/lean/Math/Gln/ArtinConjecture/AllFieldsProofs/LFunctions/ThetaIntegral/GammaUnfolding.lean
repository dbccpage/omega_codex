import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.ConeChangeOfVariables
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.ThetaDirichletSeries
variable {J : Type} [Fintype J] [Nonempty J]

theorem scale_integral {b : J → ℝ} (hb : ∀ j, 0 < b j) (h1 : ∏ j, b j = 1) (g : (J → ℝ) → ℂ) :
    (∫ h, g (b * h)) = ∫ h, g h := by
  let A : (J → ℝ) ≃ₜ (J → ℝ) := Homeomorph.piCongrRight fun j => Homeomorph.mulLeft₀ (b j) (hb j).ne'
  have mp : MeasurePreserving (fun h : J → ℝ => b * h) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    have hd : (Matrix.diagonal b).det = 1 := by rw [det_diagonal, h1]
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := Matrix.diagonal b) (by rw [hd]; exact one_ne_zero)
    rw [hd] at this
    simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at this
    have e : (⇑(Matrix.toLin' (Matrix.diagonal b)) : (J → ℝ) → J → ℝ) = fun h => b * h := by
      funext h j
      simp [Matrix.toLin'_apply, mulVec_diagonal]
    rwa [e] at this
  exact mp.integral_comp A.measurableEmbedding g

set_option maxHeartbeats 800000 in
theorem orbit {G : Type} [CommGroup G] [Countable G] (Γ : Subgroup G) (x : G →* (J → ℝ)) (hx : ∀ g j, 0 < x g j)
    (hΓ : ∀ γ ∈ Γ, ∏ j, x γ j = 1) (ε : ℤ) (hε : ε ≠ 0) {P : Type} [Fintype P] (S : P → Set (J → ℝ))
    (mS : ∀ π, MeasurableSet (S π)) (w : P → ℤ)
    (dom : ∀ᵐ h : J → ℝ, (∀ i, 0 < h i) → ∑ᶠ γ : Γ, ∑ π, w π * (if x (γ : G) * h ∈ S π then 1 else 0) = ε)
    (c : G → ℂ) (hc : ∀ l, ∀ γ ∈ Γ, c (l * γ) = c l) (s : ℂ) (k : J → ℤ) (hs : ∀ j, 0 < (s + k j).re) (a : G)
    (sn : Summable fun γ : Γ => ∫ h, ‖(∑ π, (w π : ℂ) * (S π).indicator 1 h) * (c (a * γ) * term s k (x (a * γ)) h)‖) :
    ∑' γ : Γ, ∫ h, (∑ π, (w π : ℂ) * (S π).indicator 1 h) * (c (a * γ) * term s k (x (a * γ)) h) =
      (ε : ℂ) * (∏ j, Complex.Gamma (s + k j)) * (c a * ∏ j, (x a j : ℂ) ^ (-s)) := by
  let D : (J → ℝ) → ℂ := fun h => ∑ π, (w π : ℂ) * (S π).indicator 1 h
  let F : G → (J → ℝ) → ℂ := fun l h => c l * term s k (x l) h
  change Summable fun γ : Γ => ∫ h, ‖D h * F (a * γ) h‖ at sn
  change ∑' γ : Γ, ∫ h, D h * F (a * γ) h = _
  have Fi : Integrable (F a) := (term_int hs (hx a)).const_mul _
  have inv : ∀ γ : Γ, ∀ h, x (((γ⁻¹ : Γ)) : G) * (x (γ : G) * h) = h := fun γ h => by
    rw [← mul_assoc, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one, one_mul]
  have pt : ∀ (γ : Γ) h, D h * F (a * γ) h =
      (fun y => D (x (((γ⁻¹ : Γ)) : G) * y) * F a y) (x (γ : G) * h) := fun γ h => by
    show _ = D (x _ * (x _ * h)) * F a _
    rw [inv]
    congr 1
    show c (a * γ) * term s k (x (a * γ)) h = c a * term s k (x a) _
    rw [hc _ _ γ.2, map_mul, mul_comm (x a), term_scale (hx _) (hΓ _ γ.2)]
  have moved : ∀ γ : Γ, ∫ h, D h * F (a * γ) h = ∫ y, D (x (((γ⁻¹ : Γ)) : G) * y) * F a y := fun γ => by
    simp only [pt]
    exact scale_integral (hx _) (hΓ _ γ.2) fun y => D (x (((γ⁻¹ : Γ)) : G) * y) * F a y
  have movedn : ∀ γ : Γ, ∫ h, ‖D h * F (a * γ) h‖ = ∫ y, ‖D (x (((γ⁻¹ : Γ)) : G) * y) * F a y‖ := fun γ => by
    have := scale_integral (hx _) (hΓ _ γ.2) fun y => ((‖D (x (((γ⁻¹ : Γ)) : G) * y) * F a y‖ : ℝ) : ℂ)
    rw [integral_complex_ofReal, integral_complex_ofReal] at this
    simp only [pt]; exact Complex.ofReal_inj.1 this
  have meas : ∀ γ : Γ, Integrable fun y => D (x (γ : G) * y) * F a y := by
    intro γ
    have hm : Measurable D := Finset.measurable_sum _ fun π _ => (measurable_const.indicator (mS π)).const_mul _
    refine Fi.bdd_mul (c := ∑ π, ‖(w π : ℂ)‖) (hm.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => ?_)
    rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases m : x (γ : G) * y ∈ S π <;> simp [m]
  refine ((tsum_congr moved).trans ((Equiv.inv Γ).tsum_eq fun γ : Γ => ∫ y, D (x (γ : G) * y) * F a y)).trans ?_
  rw [integral_tsum_of_summable_integral_norm meas]
  swap
  · have := sn
    simp only [movedn] at this
    exact (Equiv.inv Γ).summable_iff.1 this
  rw [show (ε : ℂ) * (∏ j, Complex.Gamma (s + k j)) * (c a * ∏ j, (x a j : ℂ) ^ (-s)) =
    ∫ y, (ε : ℂ) * F a y by rw [integral_const_mul, integral_const_mul, term_integral hs (hx a)]; ring]
  refine integral_congr_ae (dom.mono fun y hy => ?_)
  show ∑' γ : Γ, D (x (γ : G) * y) * F a y = _
  rw [tsum_mul_right]
  by_cases hp : ∀ i, 0 < y i
  · congr 1
    have hy := hy hp
    let f : Γ → ℤ := fun γ => ∑ π, w π * if x (γ : G) * y ∈ S π then 1 else 0
    have ef : ∀ γ : Γ, D (x (γ : G) * y) = (f γ : ℂ) := fun γ => by
      simp only [D, f, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases m : x (γ : G) * y ∈ S π <;> simp [m]
    change ∑ᶠ γ, f γ = ε at hy
    have fin : f.support.Finite := by
      by_contra h
      exact hε (hy ▸ finsum_of_infinite_support h)
    rw [tsum_congr ef, tsum_eq_finsum (fin.subset fun γ hγ => fun z => hγ (by simp [z])), ← hy]
    exact ((Int.castAddHom ℂ).map_finsum fin).symm
  · push Not at hp
    obtain ⟨j, hj⟩ := hp
    have z : F a y = 0 := by
      simp only [F, term]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ker, not_lt.2 hj]), mul_zero]
    simp [z]


set_option maxHeartbeats 800000 in
theorem unfolding {G : Type} [CommGroup G] [Countable G] (Γ : Subgroup G) {P : Type} [Fintype P] (V : P → Matrix J J ℝ)
    (sg : P → ℤ) (hV : ∀ π i j, 0 < V π i j) (x : G →* (J → ℝ)) (hx : ∀ g j, 0 < x g j)
    (hΓ : ∀ γ ∈ Γ, ∏ j, x γ j = 1) (ε : ℤ) (hε : ε ≠ 0)
    (dom : ∀ᵐ h : J → ℝ, (∀ i, 0 < h i) → ∑ᶠ γ : Γ, ∑ π, sg π * (SignType.sign (V π).det : ℤ) *
        (if ∃ t : J → ℝ, (∀ i, 0 < t i) ∧ (fun j => x (γ : G) j * h j) = ∑ i, t i • (V π) i then 1 else 0) = ε)
    (c : G → ℂ) (hc : ∀ l, ∀ γ ∈ Γ, c (l * γ) = c l) (s : ℂ) (k : J → ℤ) (hs : ∀ j, 0 < (s + k j).re)
    (j0 : G → J) (hsum : Summable fun l => ‖c l‖ * ∏ j, x l j ^ k j * x l (j0 l) ^ (-(s.re + k j))) :
    ∑ π, (sg π : ℂ) * ∫ t in {t : J → ℝ | ∀ i, 0 < t i},
        ((V π).det : ℂ) * ∑' l, c l * term s k (x l) (∑ i, t i • (V π) i) =
      (ε : ℂ) * (∏ j, Complex.Gamma (s + k j)) * ∑' q : G ⧸ Γ, c q.out * ∏ j, (x q.out j : ℂ) ^ (-s) := by
  choose R R0 hR using fun π => cone_wedge (hV π)
  let S : P → Set (J → ℝ) := fun π => if (V π).det = 0 then ∅ else cone (V π)
  have mS : ∀ π, MeasurableSet (S π) := fun π => by
    simp only [S]; split_ifs with h; exacts [.empty, cone_meas h]
  let w : P → ℤ := fun π => sg π * (SignType.sign (V π).det : ℤ)
  let D : (J → ℝ) → ℂ := fun h => ∑ π, (w π : ℂ) * (S π).indicator 1 h
  let F : G → (J → ℝ) → ℂ := fun l h => c l * term s k (x l) h
  have Fi : ∀ l, Integrable (F l) := fun l => (term_int hs (hx l)).const_mul _
  have hS : ∀ π, S π ⊆ wedge (R π) := fun π => by
    simp only [S]; split_ifs; exacts [Set.empty_subset _, hR π]
  have sS : ∀ π, Summable fun l => ∫ h, ‖(S π).indicator (F l) h‖ := fun π => by
    refine .of_nonneg_of_le (fun l => integral_nonneg fun h => norm_nonneg _) (fun l => ?_)
      (hsum.mul_left (∏ j, (1 / (1 / (R π * Fintype.card J))) ^ (s.re + k j) * Real.Gamma (s.re + k j)))
    calc ∫ h, ‖(S π).indicator (F l) h‖ ≤ ∫ h, ‖c l‖ * ‖(wedge (R π)).indicator (term s k (x l)) h‖ := by
          have wm : MeasurableSet (wedge (R π) : Set (J → ℝ)) := by
            refine (IsClosed.measurableSet ?_)
            simp only [wedge, Set.setOf_forall]
            exact isClosed_iInter fun j => isClosed_iInter fun j' =>
              isClosed_le (continuous_apply j) (continuous_const.mul (continuous_apply j'))
          refine integral_mono ((Fi l).indicator (mS π)).norm (((term_int hs (hx l)).indicator wm).norm.const_mul _) fun h => ?_
          by_cases m : h ∈ S π
          · simp [F, m, hS π m]
          · rw [Set.indicator_of_notMem m, norm_zero]; positivity
      _ ≤ _ := by
          rw [integral_const_mul, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (wedge_bound hs (hx l) (R0 π) (j0 l)) (norm_nonneg _)
  have DF : ∀ l h, D h * F l h = ∑ π, (w π : ℂ) * (S π).indicator (F l) h := fun l h => by
    simp only [D, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases m : h ∈ S π <;> simp [m]
  have Si : ∀ π l, Integrable ((S π).indicator (F l)) := fun π l => (Fi l).indicator (mS π)
  have DFi : ∀ l, Integrable fun h => D h * F l h := fun l => by
    simp only [DF]; exact integrable_finsetSum _ fun π _ => (Si π l).const_mul _
  have step : ∀ π, (sg π : ℂ) * ∫ t in {t : J → ℝ | ∀ i, 0 < t i},
      ((V π).det : ℂ) * ∑' l, c l * term s k (x l) (∑ i, t i • (V π) i) =
      (w π : ℂ) * ∑' l, ∫ h, (S π).indicator (F l) h := fun π => by
    rw [cone_change (V π) fun h => ∑' l, F l h]
    by_cases hd : (V π).det = 0
    · simp [w, hd]
    have eS : S π = cone (V π) := if_neg hd
    rw [integral_tsum_of_summable_integral_norm (Si π) (sS π), ← mul_assoc]
    congr 1
    · simp [w]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [eS]
    by_cases m : h ∈ cone (V π) <;> simp [m, F]
  have sI : ∀ π, Summable fun l => ∫ h, (S π).indicator (F l) h := fun π =>
    Summable.of_norm_bounded (sS π) fun l => norm_integral_le_integral_norm (fun h => (S π).indicator (F l) h)
  have main : ∀ π, Summable fun l => (w π : ℂ) * ∫ h, (S π).indicator (F l) h := fun π => (sI π).mul_left (w π : ℂ)
  refine (Finset.sum_congr rfl fun π _ => (step π).trans
    (tsum_mul_left (a := (w π : ℂ)) (f := fun l => ∫ h, (S π).indicator (F l) h)).symm).trans ?_
  refine (Summable.tsum_finsetSum (s := Finset.univ) (f := fun π l => (w π : ℂ) * ∫ h, (S π).indicator (F l) h)
    fun π _ => main π).symm.trans ?_
  have eg : ∀ l, ∑ π, (w π : ℂ) * ∫ h, (S π).indicator (F l) h = ∫ h, D h * F l h := fun l => by
    simp only [DF]
    rw [integral_finsetSum _ fun π _ => (Si π l).const_mul _]
    exact Finset.sum_congr rfl fun π _ => (integral_const_mul _ _).symm
  refine (tsum_congr eg).trans ?_
  have sn : Summable fun l => ∫ h, ‖D h * F l h‖ := by
    refine .of_nonneg_of_le (fun l => integral_nonneg fun h => norm_nonneg _) (fun l => ?_)
      (summable_sum (s := Finset.univ) fun π _ => (sS π).mul_left ‖(w π : ℂ)‖)
    refine le_of_le_of_eq ?_ ((integral_finsetSum (Finset.univ : Finset P) (f := fun π h => ‖(w π : ℂ)‖ * ‖(S π).indicator (F l) h‖)
      fun π _ => (Si π l).norm.const_mul _).trans (Finset.sum_congr rfl fun π _ => integral_const_mul ‖(w π : ℂ)‖ _))
    refine integral_mono (DFi l).norm (integrable_finsetSum _ fun π _ => (Si π l).norm.const_mul _) fun h => ?_
    simp only [DF]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun π _ => norm_mul _ _)
  let e : (G ⧸ Γ) × Γ → G := fun p => p.1.out * p.2
  have be : Function.Bijective e := by
    constructor
    · rintro ⟨q, γ⟩ ⟨q', γ'⟩ h
      have : q = q' := by
        have := congrArg (QuotientGroup.mk : G → G ⧸ Γ) h
        simpa only [e, QuotientGroup.mk_mul_of_mem _ γ.2, QuotientGroup.mk_mul_of_mem _ γ'.2, QuotientGroup.out_eq'] using this
      subst this
      simpa [e] using h
    · intro g
      refine ⟨(g, ⟨(QuotientGroup.mk g : G ⧸ Γ).out⁻¹ * g, ?_⟩), by simp [e]⟩
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  let E := Equiv.ofBijective e be
  have sg0 : Summable fun l => ∫ h, D h * F l h :=
    Summable.of_norm_bounded sn fun l => norm_integral_le_integral_norm (fun h => D h * F l h)
  rw [← E.tsum_eq, Summable.tsum_prod (f := fun p => ∫ h, D h * F (E p) h) (E.summable_iff.2 sg0), ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  refine orbit Γ x hx hΓ ε hε S mS w (dom.mono fun y hy hp => ?_) c hc s k hs q.out
    (((E.summable_iff (f := fun l => ∫ h, ‖D h * F l h‖)).2 sn).prod_factor q)
  refine (finsum_congr fun γ => Finset.sum_congr rfl fun π _ => ?_).trans (hy hp)
  by_cases hd : (V π).det = 0
  · simp [w, hd]
  · simp only [S, w, hd, if_false]
    congr 2

end ArtinAllFieldsLemmas.ThetaDirichletSeries
