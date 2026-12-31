import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Mixtures
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U X I : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  {n : Type} [Fintype n] {ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]}

theorem contract_thetaCurvature (γ : Dual ℚ (Dual ℚ_[p] U)) (y : U) :
    contract γ (thetaCurvature ι) y = pairing (fun j => (γ (LinearMap.proj j ∘ₗ ι) : ℚ_[p])) (ι y) := by
  simp [thetaCurvature, pairing, Rat.smul_def]

theorem isIsotropic_thetaCurvature (hι : ∀ y z, pairing (ι y) (ι z) = 0) : IsIsotropic (thetaCurvature ι) :=
  ⟨by simp [thetaCurvature], by simpa [thetaCurvature, pairing] using hι⟩

omit [Fintype n] in
theorem proj_mem_coordSpan (ι : U →ₗ[ℚ_[p]] n → ℚ_[p]) (j : n) : LinearMap.proj j ∘ₗ ι ∈ coordSpan ι :=
  Submodule.subset_span ⟨j, rfl⟩

theorem support_thetaCurvature_le : support (thetaCurvature ι) ≤ coordSpan ι := by
  rintro _ ⟨γ, rfl⟩
  rw [LinearMap.flip_apply]
  simp only [thetaCurvature, map_sum, map_sub, contract_tmul]
  exact Submodule.sum_mem _ fun i _ =>
    sub_mem (Submodule.smul_mem _ _ (proj_mem_coordSpan ι _)) (Submodule.smul_mem _ _ (proj_mem_coordSpan ι _))

theorem support_thetaCurvature (h : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι) :
    support (thetaCurvature ι) = coordSpan ι := by
  classical
  refine support_thetaCurvature_le.antisymm (Submodule.span_le.2 (Set.forall_mem_range.2 fun j => ?_))
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.1 h)
  have hr (i) : r (LinearMap.proj i ∘ₗ ι) = Finsupp.single i 1 := by
    simpa using LinearMap.congr_fun hr (Finsupp.single i 1)
  obtain j | j := j
  · exact ⟨-Finsupp.lapply (.inr j) ∘ₗ r, by simp [thetaCurvature, hr, Finsupp.single_apply]⟩
  · exact ⟨Finsupp.lapply (.inl j) ∘ₗ r, by simp [thetaCurvature, hr, Finsupp.single_apply]⟩

namespace WeilBrezin
variable {f : (n → ℝ) → ℂ} {C : ℝ}

def Decays (C : ℝ) (f : (n → ℝ) → ℂ) : Prop := ∀ v, ‖f v‖ ≤ C * Real.exp (-∑ i, |v i|)

theorem Decays.sub (h : Decays C f) {r : n → ℝ} (hr : ∀ i, |r i| ≤ 1) :
    Decays (C * Real.exp (Fintype.card n)) fun v => f fun i => v i - r i := fun v => by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have := Finset.sum_le_sum (s := .univ) fun i _ => show |v i| - |v i - r i| ≤ 1 from
    (abs_sub_abs_le_abs_sub _ _).trans (by simpa using hr i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  rw [mul_assoc, ← Real.exp_add]
  exact (h _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC)

theorem summable_decay (C : ℝ) : Summable fun m : n → ℤ => C * Real.exp (-∑ i, |(m i : ℝ)|) := by
  classical
  have h : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine .mul_left C (summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun _ => Real.exp_nonneg _) fun s => ?_)
  let t (i : n) : Finset ℤ := s.image (· i)
  calc _ ≤ ∑ m ∈ Fintype.piFinset t, Real.exp (-∑ i, |(m i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hm) fun _ _ _ => Real.exp_nonneg _
    _ = ∏ i, ∑ k ∈ t i, Real.exp (-|(k : ℝ)|) := by
        simp only [Finset.prod_univ_sum, ← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := by gcongr; exact h.sum_le_tsum _ fun _ _ => Real.exp_nonneg _

theorem abs_fract_le (x : ℚ_[p]) : |(fract x : ℝ)| ≤ 1 := by
  rw [fract, Rat.cast_fract, Int.abs_fract]
  exact (Int.fract_lt_one _).le

theorem continuous_comp_fract {E : Type*} [TopologicalSpace E] (g : ℚ → E) : Continuous fun x : ℚ_[p] => g (fract x) :=
  continuous_iff_continuousAt.2 fun x => tendsto_nhds_of_eventually_eq <| by
    filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    have := (Padic.nonarchimedean _ _).trans (max_le (mem_closedBall_iff_norm.1 hy) (norm_sub_fract x))
    rw [fract_eq (x := y) (fract_mem x) (by simpa using this), ← fract_eq (fract_mem x) (norm_sub_fract x)]

def term (f : (n → ℝ) → ℂ) (y : n ⊕ n → ℚ_[p]) (v : n → ℚ) : ℂ :=
  f (fun i => v i) * stdChar p (∑ i, ((v i : ℚ_[p]) + y (.inr i) / 2) * y (.inl i))

def transform (f : (n → ℝ) → ℂ) (y : n ⊕ n → ℚ_[p]) : ℂ :=
  ∑' m : n → ℤ, term f y fun i => m i - fract (y (.inr i))

def realWeyl (s : n ⊕ n → ℝ) (f : (n → ℝ) → ℂ) (v : n → ℝ) : ℂ :=
  e (∑ i, v i * s (.inl i) : ℝ) * f fun i => v i - s (.inr i)

@[simp] theorem realWeyl_zero : realWeyl (fun _ => 0) f = f := by ext; simp [realWeyl]

theorem Decays.realWeyl (h : Decays C f) {s : n ⊕ n → ℝ} (hs : ‖s‖ ≤ 1) :
    Decays (C * Real.exp (Fintype.card n)) (realWeyl s f) := fun v => by
  simpa [WeilBrezin.realWeyl, e, Complex.norm_exp] using h.sub (fun i => (norm_le_pi_norm s (.inr i)).trans hs) v

theorem Decays.norm_term_le (h : Decays C f) (y : n ⊕ n → ℚ_[p]) (m : n → ℤ) :
    ‖term f y fun i => m i - fract (y (.inr i))‖ ≤ C * Real.exp (Fintype.card n) * Real.exp (-∑ i, |(m i : ℝ)|) := by
  simpa [term] using h.sub (fun i => abs_fract_le (y (.inr i))) fun i => m i

theorem exists_bound (C : ℝ) : ∃ D, ∀ f, Decays C f → ∀ y : n ⊕ n → ℚ_[p], ‖transform f y‖ ≤ D :=
  ⟨_, fun _ h y => tsum_of_norm_bounded (summable_decay _).hasSum (h.norm_term_le y)⟩

theorem continuous_transform [TopologicalSpace X] {f : X → (n → ℝ) → ℂ} (hc : Continuous fun q : X × _ => f q.1 q.2)
    (h : ∀ x, Decays C (f x)) {y : X → n ⊕ n → ℚ_[p]} (hy : Continuous y) :
    Continuous fun x => transform (f x) (y x) := by
  rw [continuous_pi_iff] at hy
  refine continuous_tsum (fun m => .mul ?_ ?_) (summable_decay _) fun m x => (h x).norm_term_le (y x) m
  · exact hc.comp (continuous_id.prodMk (continuous_pi fun i =>
      (continuous_comp_fract fun r => ((m i - r : ℚ) : ℝ)).comp (hy (.inr i))))
  · exact stdChar_continuous.comp (continuous_finsetSum _ fun i _ =>
      (((continuous_comp_fract fun r => ((m i - r : ℚ) : ℚ_[p])).comp (hy _)).add ((hy _).div_const 2)).mul (hy _))

theorem Decays.tendsto_transform (h : Decays C f) (hc : Continuous f) {l : Filter I} {s : I → n ⊕ n → ℝ}
    (hs : Tendsto s l (𝓝 0)) (y : I → n ⊕ n → ℚ_[p]) :
    Tendsto (fun k => transform (WeilBrezin.realWeyl (s k) f) (y k) - transform f (y k)) l (𝓝 0) := by
  have hd := (hs.eventually (Metric.closedBall_mem_nhds 0 one_pos)).mono fun k hk =>
    h.realWeyl (mem_closedBall_zero_iff.1 hk)
  have key := tendsto_tsum_of_dominated_convergence (g := fun _ => 0) ((summable_decay _).add (summable_decay _))
    (fun m => ?_) (hd.mono fun k hk m => norm_sub_le_of_le (hk.norm_term_le (y k) m) (h.norm_term_le (y k) m))
  · rw [tsum_zero] at key
    exact key.congr' (hd.mono fun k hk => Summable.tsum_sub
      ((summable_decay _).of_norm_bounded (hk.norm_term_le _)) ((summable_decay _).of_norm_bounded (h.norm_term_le _)))
  have hg : Continuous fun q : (n ⊕ n → ℝ) × (n → ℝ) => ‖WeilBrezin.realWeyl q.1 f q.2 - f q.2‖ := by
    unfold WeilBrezin.realWeyl e; fun_prop
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hs.eventually ((isCompact_closedBall (fun i => (m i : ℝ)) 1).eventually_forall_of_forall_eventually
    (P := fun s v => ‖WeilBrezin.realWeyl s f v - f v‖ < ε) fun v _ =>
      (hg.tendsto (fun _ => 0, v)).eventually_lt_const (by simpa))] with k hk
  rw [dist_zero_right, term, term, ← sub_mul, norm_mul, norm_stdChar_eq_one, mul_one]
  exact hk _ ((dist_pi_le_iff zero_le_one).2 fun i => by
    rw [Real.dist_eq, Rat.cast_sub, Rat.cast_intCast, sub_sub_cancel_left, abs_neg]; exact abs_fract_le _)

theorem transform_eq (f : (n → ℝ) → ℂ) {y : n ⊕ n → ℚ_[p]} {r : n → ℚ} (hr : ∀ i, r i ∈ awayInt p)
    (h : ∀ i, ‖y (.inr i) - r i‖ ≤ 1) : transform f y = ∑' m : n → ℤ, term f y fun i => m i - r i := by
  rw [← (Equiv.addRight fun i => ⌊r i⌋).tsum_eq]
  refine tsum_congr fun m => congrArg _ (funext fun i => ?_)
  simp only [fract_eq (hr i) (h i), Int.fract, Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

theorem transform_add (f : (n → ℝ) → ℂ) {y h : n ⊕ n → ℚ_[p]} (hy : pairing y h = 0) {γ : n ⊕ n → ℚ}
    (hγ : ∀ j, γ j ∈ awayInt p ∧ ‖h j - γ j‖ ≤ 1) :
    transform f (y + h) = stdChar p (∑ i, (h (.inr i) / 2 - γ (.inr i)) * h (.inl i)) *
      stdChar p (pairing (fun j => (γ j : ℚ_[p])) y) * transform (realWeyl (fun j => γ j) f) y := by
  rw [transform_eq f (r := fun i => fract (y (.inr i)) + γ (.inr i)) (fun i => add_mem (fract_mem _) (hγ _).1)
    fun i => by
      rw [Pi.add_apply, Rat.cast_add, add_sub_add_comm]
      exact (Padic.nonarchimedean _ _).trans (max_le (norm_sub_fract _) (hγ _).2), transform, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  obtain ⟨v, hv⟩ : ∃ v : n → ℚ, ∀ i, m i - fract (y (.inr i)) = v i := ⟨_, fun _ => rfl⟩
  have h₁ : e (∑ i, (v i : ℝ) * γ (.inl i) : ℝ) = stdChar p (∑ i, (v i : ℚ_[p]) * γ (.inl i)) := by
    simpa using (stdChar_ratCast (p := p) (r := ∑ i, v i * γ (.inl i))
      (sum_mem fun i _ => mul_mem (hv i ▸ sub_mem (intCast_mem _ _) (fract_mem _)) (hγ _).1)).symm
  have h₂ : ‖∑ i, (v i + y (.inr i)) * (h (.inl i) - γ (.inl i)) - pairing y h / (-2)‖ ≤ 1 := by
    rw [hy, zero_div, sub_zero]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
      (norm_mul_le_of_le ?_ (hγ _).2).trans (mul_one 1).le
    rw [← hv, Rat.cast_sub, Rat.cast_intCast, sub_add_eq_add_sub, add_sub_assoc]
    exact (Padic.nonarchimedean _ _).trans (max_le (Padic.norm_int_le_one _) (norm_sub_fract _))
  simp only [← sub_sub, hv, term, realWeyl, h₁, Rat.cast_sub]
  rw [mul_comm _ (f _), mul_assoc (f _), mul_left_comm _ (f _)]
  simp only [← AddChar.map_add_eq_mul]
  refine congrArg _ (stdChar_eq_of_norm_sub_le ((congrArg _ ?_).trans_le h₂))
  simp only [pairing, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Decays.hasBase (h : Decays C f) (hc : Continuous f) (hι : ∀ y z, pairing (ι y) (ι z) = 0) :
    HasBase (coordSpan ι) (thetaCurvature ι) fun y => transform f (ι y) := by
  let γ (k : U × Dual ℚ (Dual ℚ_[p] U)) (j : n ⊕ n) : ℚ := k.2 (LinearMap.proj j ∘ₗ ι)
  let c (k : U × Dual ℚ (Dual ℚ_[p] U)) : ℂ := stdChar p (∑ i, -γ k (.inl i) * (2⁻¹ * γ k (.inr i)) : ℚ) *
    stdChar p (∑ i, (ι k.1 (.inl i) - γ k (.inl i)) * (ι k.1 (.inr i) - γ k (.inr i)) / 2)
  have hr : Tendsto (fun k j => (γ k j : ℝ)) (bohr (coordSpan ι)) (𝓝 0) :=
    tendsto_pi_nhds.2 fun j => bohr_real (proj_mem_coordSpan ι j)
  have hp : Tendsto (fun k j => ι k.1 j - γ k j) (bohr (coordSpan ι)) (𝓝 0) :=
    tendsto_pi_nhds.2 fun j => bohr_padic (proj_mem_coordSpan ι j)
  have hi : ∀ᶠ k in bohr (coordSpan ι), ∀ j, γ k j ∈ awayInt p ∧ ‖ι k.1 j - γ k j‖ ≤ 1 :=
    eventually_all.2 fun j => bohr_integral (proj_mem_coordSpan ι j)
  have h₁ : Tendsto c (bohr (coordSpan ι)) (𝓝 1) := by
    have : Continuous fun q : (n ⊕ n → ℝ) × (n ⊕ n → ℚ_[p]) =>
        e (∑ i, -q.1 (.inl i) * (2⁻¹ * q.1 (.inr i)) : ℝ) * stdChar p (∑ i, q.2 (.inl i) * q.2 (.inr i) / 2) := by
      unfold e; fun_prop
    refine ((this.tendsto' (0, 0) 1 (by simp)).comp (hr.prodMk_nhds hp)).congr' ?_
    filter_upwards [hi, eventually_all.2 fun j =>
      bohr_integral (Submodule.smul_mem _ 2⁻¹ (proj_mem_coordSpan ι j))] with k hk hk'
    refine congrArg (· * _) ?_
    rw [stdChar_ratCast (sum_mem fun i _ => mul_mem (neg_mem (hk _).1) (by simpa [γ] using (hk' (.inr i)).1))]
    simp
  have h₂ : Tendsto (Prod.fst (β := U)) (comap Prod.fst (bohr (coordSpan ι))) _ := tendsto_comap
  obtain ⟨D, hD⟩ := exists_bound (p := p) (n := n) C
  have h₃ := ((h₁.comp h₂).mul (h.tendsto_transform hc (hr.comp h₂) fun q => ι q.2)).add
    (Bounded.mul_tendsto ⟨D, fun q => hD f h (ι q.2)⟩ (tendsto_sub_nhds_zero_iff.2 (h₁.comp h₂)))
  rw [mul_zero, add_zero] at h₃
  refine hasBase_iff_tendsto.2 (h₃.congr' ((h₂.eventually hi).mono fun ⟨k, y⟩ hk => ?_))
  have : weyl (thetaCurvature ι) k (fun y => transform f (ι y)) y =
      c k * transform (WeilBrezin.realWeyl (fun j => γ k j) f) (ι y) := by
    rw [weyl, ι.map_add, transform_add f (hι _ _) hk, ← mul_assoc]
    simp only [c, ← AddChar.map_add_eq_mul]
    refine congrArg (stdChar p · * _) ?_
    push_cast
    simp only [γ, contract_thetaCurvature, pairing, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this, Function.comp_apply]
  ring

theorem Decays.isNilsequence (h : Decays C f) (hc : Continuous f) (hι : ∀ y z, pairing (ι y) (ι z) = 0) :
    IsNilsequence (thetaCurvature ι) fun y => transform f (ι y) :=
  ⟨(exists_bound C).imp fun _ hD _ => hD f h _, fun _ => isIsotropic_thetaCurvature hι, (h.hasBase hc hι).mono le_top⟩

theorem continuous_pairing [TopologicalSpace X] {y z : X → n ⊕ n → ℚ_[p]} (hy : Continuous y) (hz : Continuous z) :
    Continuous fun x => pairing (y x) (z x) := by
  unfold pairing; fun_prop

theorem continuous_realWeyl [TopologicalSpace X] [TopologicalSpace I] {f : X → (n → ℝ) → ℂ}
    (hc : Continuous fun q : X × _ => f q.1 q.2) {x : I → X} {s : I → n ⊕ n → ℝ} {v : I → n → ℝ}
    (hx : Continuous x) (hs : Continuous s) (hv : Continuous v) :
    Continuous fun k => realWeyl (s k) (f (x k)) (v k) :=
  .mul (by unfold e; fun_prop) (hc.comp (hx.prodMk (by fun_prop)))

theorem eventually_forall_of_bounded {ι : X → U →ₗ[ℚ_[p]] n → ℚ_[p]} {B : ℝ} (hb : ∀ x y, ‖ι x y‖ ≤ B * ‖y‖)
    {P : (n → ℚ_[p]) → Prop} (h : ∀ᶠ z in 𝓝 0, P z) : ∀ᶠ a in 𝓝 0, ∀ x, P (ι x a) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [((tendsto_norm_zero (E := U)).const_mul B).eventually_lt_const (u := ε) (by simpa)] with a ha x
  exact h (by simpa using (hb x a).trans_lt ha)

theorem isNilFamily_transform {f : X → (n → ℝ) → ℂ} (h : ∀ x, Decays C (f x)) (hc : ∀ x, Continuous (f x))
    {ι : X → U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]} {B : ℝ} (hb : ∀ x y, ‖ι x y‖ ≤ B * ‖y‖)
    (hι : ∀ x y z, pairing (ι x y) (ι x z) = 0) : IsNilFamily p fun x y => transform (f x) (ι x y) := by
  refine ⟨fun x => ⟨_, (h x).isNilsequence (hc x) (hι x)⟩, (exists_bound C).imp fun _ hD x _ => hD _ (h x) _, ?_⟩
  have : Continuous fun z : n ⊕ n → ℚ_[p] => max ‖z‖ ‖∑ i, z (.inr i) / 2 * z (.inl i)‖ := by fun_prop
  filter_upwards [eventually_forall_of_bounded hb ((this.tendsto 0).eventually_le_const (u := 1) (by simp))]
    with a ha x y
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 (ha x)
  simpa [pairing, stdChar_eq_one_iff_norm_le.2 h₂] using transform_add (f x) (hι x y a) (γ := 0)
    fun j => ⟨zero_mem _, by simpa using (norm_le_pi_norm _ j).trans h₁⟩

theorem isNilFamily_pairing {t : X → n ⊕ n → ℚ_[p]} (ht : ∀ x, t x ∈ Metric.closedBall 0 1)
    {ι : X → U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]} {B : ℝ} (hb : ∀ x y, ‖ι x y‖ ≤ B * ‖y‖) :
    IsNilFamily p fun x y => stdChar p (pairing (t x) (ι x y)) := by
  have hl (x) : ∃ ξ : Dual ℚ_[p] U, ∀ y, pairing (t x) (ι x y) = ξ y :=
    ⟨∑ i, (t x (.inl i) • LinearMap.proj (.inr i) ∘ₗ ι x - t x (.inr i) • LinearMap.proj (.inl i) ∘ₗ ι x),
      fun y => by simp [pairing]⟩
  choose ξ hξ using hl
  simp only [hξ]
  refine ⟨fun x => ⟨_, isNilsequence_character (ξ x)⟩, ⟨1, by simp⟩, ?_⟩
  have : Continuous fun q : (n ⊕ n → ℚ_[p]) × _ => ‖pairing q.2 q.1‖ := by unfold pairing; fun_prop
  filter_upwards [eventually_forall_of_bounded hb ((isCompact_closedBall 0 1).eventually_forall_of_forall_eventually
    (P := fun z t => ‖pairing t z‖ ≤ 1) fun t _ => (this.tendsto (0, t)).eventually_le_const (by simp [pairing]))]
    with a ha x y
  exact stdChar_eq_of_norm_sub_le (by simpa [hξ] using ha x _ (ht x))

theorem areMixtures_transform [TopologicalSpace X] [CompactSpace X] {f : X → (n → ℝ) → ℂ} (h : ∀ x, Decays C (f x))
    (hc : Continuous fun q : X × _ => f q.1 q.2) {ι : X → U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]}
    (hc' : ∀ y, Continuous (ι · y)) {B : ℝ} (hb : ∀ x y, ‖ι x y‖ ≤ B * ‖y‖)
    (hι : ∀ x y z, pairing (ι x y) (ι x z) = 0) : AreMixtures p fun x y => transform (f x) (ι x y) := by
  let Z := X × Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : n ⊕ n → ℚ_[p]) 1 ×
    Metric.closedBall (0 : n ⊕ n → ℝ) 1
  have hd (z : Z) := (h z.1).realWeyl (mem_closedBall_zero_iff.1 z.2.2.2.2)
  have hw : Continuous fun q : Z × _ => realWeyl q.1.2.2.2.1 (f q.1.1) q.2 :=
    continuous_realWeyl hc continuous_fst.fst continuous_fst.snd.snd.snd.subtype_val continuous_snd
  have h₁ := isNilFamily_pairing (fun z : Z => z.2.2.1.2) (hb ·.1)
  have h₂ := isNilFamily_transform hd
    (fun z => continuous_realWeyl hc continuous_const continuous_const continuous_id') (hb ·.1) (hι ·.1)
  have h₃ (y) : Continuous fun z : Z => stdChar p (pairing z.2.2.1.1 (ι z.1 y)) :=
    stdChar_continuous.comp' (continuous_pairing continuous_snd.snd.fst.subtype_val (hc' y).fst')
  have h₄ (y) := continuous_transform (f := fun z : Z => realWeyl z.2.2.2.1 (f z.1)) hw hd (hc' y).fst'
  refine (((isNilFamily_const ⟨1, fun z : Z => mem_closedBall_zero_iff.1 z.2.1.2⟩).mul h₁).mul h₂).areMixtures
    (continuous_pi fun y => (continuous_snd.fst.subtype_val.mul (h₃ y)).mul (h₄ y)) fun x a => subset_hull _ ?_
  refine ⟨⟨x, ⟨stdChar p (∑ i, (ι x a (.inr i) / 2 - fract (ι x a (.inr i))) * ι x a (.inl i)), by simp⟩,
    ⟨fun j => fract (ι x a j) - ι x a j, (dist_pi_le_iff zero_le_one).2 fun j => ?_⟩,
    fun j => fract (ι x a j), (dist_pi_le_iff zero_le_one).2 fun j => ?_⟩, funext fun y => ?_⟩
  · rw [Pi.zero_apply, dist_zero_right, norm_sub_rev]; exact norm_sub_fract _
  · rw [Pi.zero_apply, dist_zero_right]; exact abs_fract_le _
  rw [map_add, transform_add (f x) (hι x y a) fun j => ⟨fract_mem _, norm_sub_fract _⟩]
  refine congrArg (_ * stdChar p · * _) (eq_comm.1 (sub_eq_zero.1 (Eq.trans ?_ (hι x a y))))
  simp only [pairing, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

open Matrix

def periodGaussian (τ : Matrix n n ℂ) (v : n → ℝ) : ℂ := e ((fun i => (v i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (v i : ℂ)) / 2)

theorem theta_eq_transform (τ : Matrix n n ℂ) : theta (p := p) τ = transform (periodGaussian τ) := by
  ext y
  simp only [theta, transform, term, periodGaussian, Complex.ofReal_ratCast]

theorem continuous_periodGaussian [TopologicalSpace X] {τ : X → Matrix n n ℂ} {v : X → n → ℝ} (hτ : Continuous τ)
    (hv : Continuous v) : Continuous fun x => periodGaussian (τ x) (v x) := by
  unfold periodGaussian e; fun_prop

theorem exists_decays {K : Set (Matrix n n ℂ)} (hK : IsCompact K) (hKH : K ⊆ upperHalfSpace n) :
    ∃ C, ∀ τ ∈ K, Decays C (periodGaussian τ) := by
  obtain ⟨c, hc, h⟩ := (hK.prod (isCompact_sphere (0 : n → ℝ) 1)).exists_forall_le'
    (f := fun q => Real.pi * q.2 ⬝ᵥ q.1.map Complex.im *ᵥ q.2) (a := 0) (Continuous.continuousOn (by fun_prop))
    fun q hq => mul_pos Real.pi_pos ((hKH hq.1).2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨_, hq.2⟩))
  refine ⟨Real.exp (c * (Fintype.card n / c) ^ 2), fun τ hτ v => ?_⟩
  have h₁ : c * ‖v‖ ^ 2 ≤ Real.pi * v ⬝ᵥ τ.map Complex.im *ᵥ v := by
    obtain rfl | hv := eq_or_ne v 0
    · simp
    have := h (τ, ‖v‖⁻¹ • v) ⟨hτ, by simp [norm_smul, hv]⟩
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    exact (le_div_iff₀ (by positivity)).1 (this.trans_eq (by ring))
  have h₂ : ∑ i, |v i| ≤ c * (Fintype.card n / c) * ‖v‖ := by
    simpa [mul_div_cancel₀ _ hc.ne'] using Pi.sum_norm_apply_le_norm v
  have h₃ : ((fun i => (v i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (v i : ℂ))).im = v ⬝ᵥ τ.map Complex.im *ᵥ v := by
    simp [dotProduct, mulVec]
  have h₄ (z : ℂ) : ‖e z‖ = Real.exp (-(2 * Real.pi * z.im)) := by simp [e, Complex.norm_exp]
  rw [periodGaussian, h₄, ← Real.exp_add, Real.exp_le_exp, Complex.div_ofNat_im, h₃]
  generalize Fintype.card n / c = d at *
  linarith [mul_nonneg hc.le (sq_nonneg (‖v‖ - d / 2)), mul_nonneg hc.le (sq_nonneg d)]

end WeilBrezin

open WeilBrezin

theorem isNilsequence_theta {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) (hι : ∀ y z, pairing (ι y) (ι z) = 0) :
    IsNilsequence (thetaCurvature ι) fun y => theta τ (ι y) := by
  obtain ⟨C, h⟩ := exists_decays isCompact_singleton (Set.singleton_subset_iff.2 hτ)
  rw [theta_eq_transform]
  exact (h τ rfl).isNilsequence (continuous_periodGaussian continuous_const continuous_id') hι

theorem hasBase_theta {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) (hι : ∀ y z, pairing (ι y) (ι z) = 0) :
    HasBase (coordSpan ι) (thetaCurvature ι) fun y => theta τ (ι y) := by
  obtain ⟨C, h⟩ := exists_decays isCompact_singleton (Set.singleton_subset_iff.2 hτ)
  rw [theta_eq_transform]
  exact (h τ rfl).hasBase (continuous_periodGaussian continuous_const continuous_id') hι

variable [FiniteDimensional ℚ_[p] U] {K : Set (Matrix n n ℂ)}

theorem areMixtures_theta (hK : IsCompact K) (hKH : K ⊆ upperHalfSpace n)
    {τ : X → Matrix n n ℂ} (hτ : ∀ x, τ x ∈ K) {ι : X → U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]}
    (hb : ∃ C, ∀ x y, ‖ι x y‖ ≤ C * ‖y‖) (hι : ∀ x y z, pairing (ι x y) (ι x z) = 0) :
    AreMixtures p fun x y => theta (τ x) (ι x y) := by
  obtain ⟨C, h⟩ := exists_decays hK hKH
  obtain ⟨B, hB⟩ := hb
  have := FiniteDimensional.proper ℚ_[p] (U →L[ℚ_[p]] n ⊕ n → ℚ_[p])
  let L : Set (U →L[ℚ_[p]] n ⊕ n → ℚ_[p]) := Metric.closedBall 0 (max B 0) ∩ ⋂ (y) (z), {ι | pairing (ι y) (ι z) = 0}
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right (isClosed_iInter fun y => isClosed_iInter fun z =>
    isClosed_eq (continuous_pairing (continuous_eval_const y) (continuous_eval_const z)) continuous_const)
  rw [isCompact_iff_compactSpace] at hK hL
  simp only [theta_eq_transform]
  exact (areMixtures_transform (X := K × L) (f := fun x => periodGaussian x.1.1) (ι := fun x => x.2.1.toLinearMap)
    (fun x => h _ x.1.2) (continuous_periodGaussian continuous_fst.fst.subtype_val continuous_snd)
    (fun y => (continuous_eval_const (F := U →L[ℚ_[p]] n ⊕ n → ℚ_[p]) y).comp continuous_snd.subtype_val)
    (fun x => x.2.1.le_of_opNorm_le (mem_closedBall_zero_iff.1 x.2.2.1))
    fun x y z => (Set.mem_iInter₂.1 x.2.2.2 y z :)).reindex
    fun x => (⟨τ x, hτ x⟩, ⟨(ι x).mkContinuous B (hB x),
      mem_closedBall_zero_iff.2 (LinearMap.mkContinuous_norm_le' _ _), Set.mem_iInter₂.2 (hι x)⟩)

theorem isNilFamily_theta (hK : IsCompact K) (hKH : K ⊆ upperHalfSpace n)
    {τ : X → Matrix n n ℂ} (hτ : ∀ x, τ x ∈ K) {ι : X → U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]}
    (hb : ∃ C, ∀ x y, ‖ι x y‖ ≤ C * ‖y‖) (hι : ∀ x y z, pairing (ι x y) (ι x z) = 0) :
    IsNilFamily p fun x y => theta (τ x) (ι x y) :=
  have h := areMixtures_theta hK hKH hτ hb hι
  ⟨fun x => ⟨_, isNilsequence_theta (hKH (hτ x)) (hι x)⟩, h.bounded, h.periodic⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
