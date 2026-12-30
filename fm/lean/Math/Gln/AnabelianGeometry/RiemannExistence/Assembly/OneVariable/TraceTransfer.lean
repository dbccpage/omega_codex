import Gln.AnabelianGeometry.RiemannExistence.Assembly.OneVariable.IntegrationByParts

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology Set
open scoped Classical

namespace WirtingerWeakHolomorphy

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

theorem tr_transfer (hc : Cov S Y p) {W : Set Y} (hW : IsOpen W) {u U : Y → ℂ}
    (hU : ∀ V s, IsLocSec p V s → s '' V ⊆ W → u ∘ s =ᵐ[volume.restrict V] U ∘ s) :
    trY p (fun y => ‖(if y ∈ W then U y else u y)‖ ^ 2) =ᵐ[volume] trY p (fun y => ‖u y‖ ^ 2) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y0⟩⟩
  · exact Eventually.of_forall fun z => by rw [trY_of_isEmpty, trY_of_isEmpty]
  obtain ⟨sh⟩ := exists_sheets hc y0
  have hk : ∀ k : ℕ × ℕ, ∀ᵐ z ∂volume,
      (sh.Q k).indicator (fun z => ‖(if sh.s k.1 k.2 z ∈ W then U (sh.s k.1 k.2 z)
        else u (sh.s k.1 k.2 z))‖ ^ 2) z =
      (sh.Q k).indicator (fun z => ‖u (sh.s k.1 k.2 z)‖ ^ 2) z := by
    intro k
    by_cases hd : k.2 < sh.d k.1
    · have hsec := sh.sec k.1 k.2 hd
      have hO'o : IsOpen (sh.O k.1 ∩ sh.s k.1 k.2 ⁻¹' W) :=
        hsec.2.2.1.isOpen_inter_preimage (sh.isOpen k.1) hW
      have hsec' : IsLocSec p (sh.O k.1 ∩ sh.s k.1 k.2 ⁻¹' W) (sh.s k.1 k.2) := by
        refine ⟨hO'o, ?_, hsec.2.2.1.mono inter_subset_left, fun z hz => hsec.2.2.2 z hz.1⟩
        rw [← Set.subset_empty_iff, ← hsec.2.1]
        exact inter_subset_inter_left _ inter_subset_left
      have hae := (ae_restrict_iff' hO'o.measurableSet).1
        (hU _ _ hsec' (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      filter_upwards [hae] with z hz
      by_cases hzQ : z ∈ sh.Q k
      · rw [indicator_of_mem hzQ, indicator_of_mem hzQ]
        split_ifs with hW'
        · have h := hz ⟨sh.Q_O hzQ, hW'⟩
          simp only [Function.comp_apply] at h
          rw [h]
        · rfl
      · rw [indicator_of_notMem hzQ, indicator_of_notMem hzQ]
    · have h0 : sh.Q k = ∅ := by unfold Sheets.Q; rw [if_neg hd]
      exact Eventually.of_forall fun z => by rw [h0]; simp
  filter_upwards [ae_all_iff.2 hk] with z hz
  rw [Sheets.trY_eq_tsum_indicator sh, Sheets.trY_eq_tsum_indicator sh]
  exact tsum_congr fun k => hz k

theorem card_fib_local (hc : Cov S Y p) (x : Base S) :
    ∀ᶠ x' in 𝓝 x, (hc.fib x').toFinset.card = (hc.fib x).toFinset.card := by
  obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hc.cov x
  filter_upwards [hUo.mem_nhds hxU] with x' hx'
  have hpsym : ∀ q, p (H.symm q).1 = (q.1 : Base S) := by
    intro q
    have h1 := hH (H.symm q)
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  have hleft : ∀ q (w : Y) (hw : p w ∈ U), w = (H.symm q).1 → (H ⟨w, hw⟩).2 = q.2 := by
    rintro q w hw rfl
    have : (⟨(H.symm q).1, hw⟩ : ↥(p ⁻¹' U)) = H.symm q := rfl
    rw [this, Homeomorph.apply_symm_apply]
  have hright : ∀ (x : Base S) (hx : x ∈ U) (w : Y) (hw : p w ∈ U), p w = x →
      (H.symm (⟨x, hx⟩, (H ⟨w, hw⟩).2)).1 = w := by
    intro x hx w hw hpw
    have h1 : (H ⟨w, hw⟩).1 = ⟨x, hx⟩ := Subtype.ext ((hH ⟨w, hw⟩).trans hpw)
    have h2 : ((⟨x, hx⟩ : ↥U), (H ⟨w, hw⟩).2) = H ⟨w, hw⟩ := Prod.ext h1.symm rfl
    rw [h2, Homeomorph.symm_apply_apply]
  have hmem : ∀ y : ↥(p ⁻¹' {x'}), p y.1 ∈ U := fun y => by
    have : p y.1 = x' := y.2
    rw [this]; exact hx'
  rw [← Nat.card_eq_card_finite_toFinset, ← Nat.card_eq_card_finite_toFinset]
  refine Nat.card_congr
    { toFun := fun y => (H ⟨y.1, hmem y⟩).2
      invFun := fun i => ⟨(H.symm (⟨x', hx'⟩, i)).1, by
        show p (H.symm (⟨x', hx'⟩, i)).1 = x'
        rw [hpsym]⟩
      left_inv := fun y => Subtype.ext (hright x' hx' y.1 (hmem y) y.2)
      right_inv := fun i => hleft (⟨x', hx'⟩, i) _ _ rfl }

theorem card_fib_const (hc : Cov S Y p) (x x' : Base S) :
    (hc.fib x').toFinset.card = (hc.fib x).toFinset.card := by
  have hconn : ConnectedSpace (Base S) := by
    have h1 : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      first
      | exact Cardinal.one_lt_two
      | exact_mod_cast (by norm_num : (1 : ℕ) < 2)
      | norm_num
    exact isConnected_iff_connectedSpace.mp (hc.fin.countable.isConnected_compl_of_one_lt_rank h1)
  have hlc : IsLocallyConstant (fun x : Base S => (hc.fib x).toFinset.card) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => card_fib_local hc x
  exact hlc.apply_eq_of_preconnectedSpace x' x

theorem coeff_bound (B : ℝ) (hB : 0 ≤ B) (m : Multiset ℂ) :
    (∀ a ∈ m, ‖a‖ ≤ B) → ∀ j : ℕ,
    ‖(m.map (fun a => Polynomial.X - Polynomial.C a)).prod.coeff j‖ ≤ (1 + B) ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty =>
    intro _ j
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a m ih =>
    intro hm j
    have ha : ‖a‖ ≤ B := hm a (Multiset.mem_cons.2 (Or.inl rfl))
    have ih' := ih (fun b hb => hm b (Multiset.mem_cons.2 (Or.inr hb)))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    set P := (m.map (fun a => Polynomial.X - Polynomial.C a)).prod
    have h1 : ‖(Polynomial.X * P).coeff j‖ ≤ (1 + B) ^ Multiset.card m := by
      cases j with
      | zero => rw [Polynomial.coeff_X_mul_zero, norm_zero]; positivity
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih' k
    calc ‖(Polynomial.X * P).coeff j - a * P.coeff j‖
        ≤ ‖(Polynomial.X * P).coeff j‖ + ‖a‖ * ‖P.coeff j‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (1 + B) ^ Multiset.card m + B * (1 + B) ^ Multiset.card m :=
          add_le_add h1 (mul_le_mul ha (ih' j) (norm_nonneg _) hB)
      _ = (1 + B) ^ (Multiset.card m + 1) := by ring

theorem isHolomorphicOnCover_mono {W W' : Set Y} {f : Y → ℂ} (h : IsHolomorphicOnCover p W f) (hW' : IsOpen W') (hsub : W' ⊆ W) :
    IsHolomorphicOnCover p W' f :=
  ⟨hW', h.2.1.mono hsub, fun V s hs hsW => h.2.2 V s hs (hsW.trans hsub)⟩

theorem isHolomorphicOnCover_congr {W : Set Y} {f g : Y → ℂ} (h : IsHolomorphicOnCover p W f) (he : EqOn f g W) : IsHolomorphicOnCover p W g :=
  ⟨h.1, h.2.1.congr (fun y hy => (he hy).symm),
    fun V s hs hsW => (h.2.2 V s hs hsW).congr (fun z hz => (he (hsW ⟨z, hz, rfl⟩)).symm)⟩

theorem isHolomorphicOnCover_polynomial_mul (hc : Cov S Y p) (P : Polynomial ℂ) {F : Y → ℂ} (h : IsHolomorphicOnCover p univ F) :
    IsHolomorphicOnCover p univ (fun y => P.eval ((p y : Base S) : ℂ) * F y) := by
  have pc : Continuous (fun y => ((p y : Base S) : ℂ)) := continuous_subtype_val.comp hc.cov.continuous
  refine ⟨isOpen_univ, ((P.continuous.comp pc).continuousOn).mul h.2.1, fun V s hs _ => ?_⟩
  refine ((P.differentiable.differentiableOn).mul (h.2.2 V s hs (subset_univ _))).congr ?_
  intro z hz
  simp only [Function.comp_apply, hs.2.2.2 z hz, Pi.mul_apply]

theorem poly_bound (P : Polynomial ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, ‖P.eval z‖ ≤ A * (1 + ‖z‖) ^ N := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi; omega
  have h1 : ‖z‖ ^ i ≤ (1 + ‖z‖) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg z) (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi')
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem dbar_contDiffOn {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f V) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dbar f) V := by
  have hD := hf.fderiv_of_isOpen hV (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (le_of_eq rfl)
  show ContDiffOn ℝ _ (fun w => (1 / 2 : ℂ) * (fderiv ℝ f w 1 + I * fderiv ℝ f w I)) V
  exact contDiffOn_const.mul ((hD.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (hD.clm_apply contDiffOn_const)))

theorem dbarOnCover_eq_zero_of_eventually_const (hc : Cov S Y p) {χ : Y → ℂ} {y : Y} {κ : ℂ} (h : ∀ᶠ y' in 𝓝 y, χ y' = κ) :
    dbarOnCover p χ y = 0 := by
  obtain ⟨V, s, hs, hV, hsy, -, -⟩ := IneqAux.exists_sec hc y
  have hcs : ContinuousAt s ((p y : Base S) : ℂ) := hs.2.2.1.continuousAt (hs.1.mem_nhds hV)
  have h2 : ∀ᶠ y' in 𝓝 (s ((p y : Base S) : ℂ)), χ y' = κ := by rw [hsy]; exact h
  have h' : χ ∘ s =ᶠ[𝓝 ((p y : Base S) : ℂ)] fun _ => κ := hcs.eventually h2
  have := dbarOnCover_apply_section hc hs χ hV
  rw [hsy] at this
  rw [this, dbar_congr_of_eventuallyEq h']
  simp [dbar]

theorem eq_of_sec (hc : Cov S Y p) {χ u F0 U : Y → ℂ} (P : Polynomial ℂ) {W1 N : Set Y}
    (hW1 : IsOpen W1) (hN : IsOpen N) (hF0 : IsHolomorphicOnCover p univ F0) (hU : IsHolomorphicOnCover p W1 U)
    (hF : ∀ V s, IsLocSec p V s → s '' V ⊆ univ →
      (fun y => χ y - P.eval ((p y : Base S) : ℂ) * u y) ∘ s =ᵐ[volume.restrict V] F0 ∘ s)
    (hUa : ∀ V s, IsLocSec p V s → s '' V ⊆ W1 → u ∘ s =ᵐ[volume.restrict V] U ∘ s)
    {κ : ℂ} (hκ : ∀ y' ∈ N, χ y' = κ) {y : Y} (hy1 : y ∈ W1) (hyN : y ∈ N) :
    F0 y = κ - P.eval ((p y : Base S) : ℂ) * U y := by
  obtain ⟨V, s, hs, hV, hsy, hsW⟩ := exists_isLocSec_image_subset hc (hW1.inter hN) ⟨hy1, hyN⟩
  have hsW1 : s '' V ⊆ W1 := hsW.trans inter_subset_left
  have hae : (fun z => κ - P.eval z * U (s z)) =ᵐ[volume.restrict V] F0 ∘ s := by
    filter_upwards [hF V s hs (subset_univ _), hUa V s hs hsW1,
      self_mem_ae_restrict hs.1.measurableSet] with z h1 h2 hz
    have hχ : χ (s z) = κ := hκ _ (hsW ⟨z, hz, rfl⟩).2
    simp only [Function.comp_apply] at h1 h2
    show κ - P.eval z * U (s z) = F0 (s z)
    rw [← h1, hχ, h2, hs.2.2.2 z hz]
  have hcont1 : ContinuousOn (fun z => κ - P.eval z * U (s z)) V :=
    continuousOn_const.sub (P.continuous.continuousOn.mul (hU.2.2 V s hs hsW1).continuousOn)
  have hcont2 : ContinuousOn (F0 ∘ s) V := (hF0.2.2 V s hs (subset_univ _)).continuousOn
  have h := Measure.eqOn_open_of_ae_eq hae hs.1 hcont1 hcont2 hV
  simp only [Function.comp_apply, hsy] at h
  exact h.symm


end WirtingerWeakHolomorphy

end NonPolarizableAndCovers

end
