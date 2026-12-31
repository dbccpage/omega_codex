import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SmoothProducts

noncomputable section
namespace GeneralLinearForms.Converse.Norm
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (power)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
open GeneralLinearForms.Arcs Spectral EigenvectorTotality
open GeneralLinearForms.Steinberg.Total hiding Fam Fam.old exists_mix step norm_convolutionL2_le_on_levelSubspace
variable {E : Type} [Field E] [NumberField E] {r m : ℕ}
open scoped FourierTransform
open CuspThetaTotality (mix thetas_total)
variable {K : Set (GA r E)} {o : GA r E →* GA r E} {R : Set (GA r E →₀ ℂ)} {P : (Place E → Fin r → ℂ) → Prop}

def Fam (P : (Place E → Fin r → ℂ) → Prop) (K : Set (GA r E)) (R : Set (GA r E →₀ ℂ)) (A : ℝ) (F : ℝ → GA r E → ℂ) : Prop :=
  Continuous (Function.uncurry F) ∧ ∀ t, IsUniformlyBoundedBy (F t) A ∧ ∃ α, LevelRelationCondition K R α (F t) ∧ P α

theorem Fam.old {A : ℝ} {F : ℝ → GA r E → ℂ} (h : Fam P K R A F) : CuspThetaTotality.Fam .univ A F :=
  ⟨h.1, fun t => ⟨(h.2 t).1, _, trivial, (h.2 t).2.choose_spec.1.1⟩⟩

theorem exists_mix (H : Setup m K o R) (hP : ∀ α (s : ℂ), s.re = 0 → P α → P fun v i => placeNormNegPow v s * α v i) {w : L2 r E}
    (hw : w ∈ prodsQ (ContDiff ℝ ∞) fun α f => LevelRelationCondition K R α f ∧ P α) :
    ∃ A > (0 : ℝ), ∃ F a, Fam P K R A F ∧ Integrable a ∧ Rep w (mix a F) := by
  obtain ⟨η, α, f, hη, hs, ⟨hf, hp⟩, hw⟩ := hw
  obtain ⟨hfc, A, hA⟩ := InClass.bc hf.1
  have hi : Integrable (𝓕 η) := by
    have := (𝓕 (hs.toSchwartzMap hη)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have hinv := hη.continuous.fourierInv_fourier_eq (hη.continuous.integrable_of_hasCompactSupport hs) hi
  have hre : ∀ t : ℝ, (-((2 * Real.pi * t : ℝ) * Complex.I) : ℂ).re = 0 := fun t => by simp
  refine ⟨|A| + 1, by positivity, fun t g => power (-((2 * Real.pi * t : ℝ) * Complex.I)) g * f g, 𝓕 η, ⟨?_, fun t => ⟨fun g => ?_, _,
    hf_mul H hf (u := fun x => Complex.exp (-(-((2 * Real.pi * t : ℝ) * Complex.I)) * x)) (CuspClassStability.twist (hre t) hf.1), hP _ _ (hre t) hp⟩⟩, hi, hw.congr fun g => ?_⟩
  · have := continuous_detPos (n := r) (E := E)
    unfold Function.uncurry power
    fun_prop
  · rw [norm_mul, power, Complex.norm_exp]
    simp only [neg_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul]
    linarith [hA g, le_abs_self A]
  · conv_lhs => rw [← hinv, Real.fourierInv_eq', ← integral_mul_const]
    unfold mix power
    congr 1; ext t
    rw [smul_eq_mul, mul_comm _ (𝓕 η t), mul_assoc]
    congr 3
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring

theorem step (H : Setup m K o R) {k : GA r E → ℂ} {j : GA r E → GA r E} (hk : Integrable k .haar) (hj : Continuous j) {ε : ℝ}
    (h1 : ∀ α f, LevelRelationCondition K R α f → LevelRelationCondition K R α (cvF .haar k j f)) (h2 : ∀ α f, LevelRelationCondition K R α f → P α → IsUniformlyBoundedBy f 1 → IsUniformlyBoundedBy (cvF .haar k j f) ε)
    {A : ℝ} (hA : 0 < A) {F : ℝ → GA r E → ℂ} (hF : Fam P K R A F) {a : ℝ → ℂ} (ha : Integrable a) {w : L2 r E} (hw : Rep w (mix a F)) :
    ∃ F, Fam P K R (ε * A) F ∧ Rep (cvL hk hj.measurable w) (mix a F) := by
  refine ⟨fun t => cvF .haar k j (F t), ⟨?_, fun t => ?_⟩, (represents_convolutionL2_convolution hk _ (CuspThetaTotality.isBoundedContinuous_mix hF.old ha) hw).congr fun g => ?_⟩
  · refine continuous_of_dominated (F := fun (p : ℝ × GA r E) x => k x * F p.1 (p.2 * j x)) (bound := fun x => ‖k x‖ * A)
      (fun g => hk.1.mul (hF.1.comp (continuous_const.prodMk (continuous_const.mul hj))).aestronglyMeasurable)
      (fun g => .of_forall fun x => ?_) (hk.norm.mul_const A)
      (.of_forall fun x => continuous_const.mul (hF.1.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hF.2 _).1 _) (norm_nonneg _)
  · obtain ⟨hle, α, hf, hp⟩ := hF.2 t
    refine ⟨fun g => ?_, α, h1 α _ hf, hp⟩
    have h3 := CuspClassStability.lin ((A : ℂ)⁻¹) hf.1 (s_class.zero r α ∅).1
    rw [add_zero] at h3
    have h4 := h2 α _ (hf_mul H hf (u := fun _ => (A : ℂ)⁻¹) h3) hp (fun g => by
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le]
      rw [inv_mul_le_iff₀ hA, mul_one]; exact hle g) g
    have e : cvF .haar k j (fun g => (A : ℂ)⁻¹ * F t g) g = (A : ℂ)⁻¹ * cvF .haar k j (F t) g := by
      simp only [cvF, ← integral_const_mul]
      congr 1; ext x; ring
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le, inv_mul_le_iff₀ hA] at h4
    linarith
  · have hi : Integrable (fun p : GA r E × ℝ => k p.1 * a p.2 * F p.2 (g * j p.1)) (Measure.haar.prod volume) :=
      (hk.mul_prod ha).mul_bdd (c := A) (hF.1.comp (continuous_snd.prodMk (continuous_const.mul (hj.comp continuous_fst)))).aestronglyMeasurable
        (.of_forall fun p => (hF.2 _).1 _)
    have := integral_integral_swap (f := fun x t => k x * a t * F t (g * j x)) hi
    simp only [cvF, mix, ← integral_const_mul, ← mul_assoc]
    rw [this]
    congr 1; ext t; congr 1; ext x; ring

theorem norm_cvL [NeZero r] (H : Setup m K o R) (hP : ∀ α (s : ℂ), s.re = 0 → P α → P fun v i => placeNormNegPow v s * α v i) {k : GA r E → ℂ} (h1 : Continuous k) (h2 : HasCompactSupport k)
    (h3 : ∀ y ∈ K, ∀ x, k (y * x) = k x ∧ k (x * y) = k x) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ α f, LevelRelationCondition K R α f → P α → IsUniformlyBoundedBy f 1 → IsUniformlyBoundedBy (cvF .haar (fun y => conj (k y)) o f) A ∧ IsUniformlyBoundedBy (cvF .haar k (fun y => (o y)⁻¹) f) B) :
    ∀ w ∈ (Submodule.span ℂ (prodsQ (ContDiff ℝ ∞) fun α f => LevelRelationCondition K R α f ∧ P α)).topologicalClosure,
      ‖cvL (j := fun y => (o y)⁻¹) (h1.integrable_of_hasCompactSupport (μ := .haar) h2) H.cont.inv.measurable w‖ ≤ √(A * B) * ‖w‖ := by
  have hk : Integrable k .haar := h1.integrable_of_hasCompactSupport h2
  have hk' : Integrable (fun y => conj (k y)) .haar := (Complex.conjCLE.integrable_comp_iff (φ := k)).2 hk
  have hi : Continuous fun y => (o y)⁻¹ := H.cont.inv
  have c : ∀ α f, LevelRelationCondition K R α f → LevelRelationCondition (core K o) R α f := fun α f hf => ⟨hf.1, fun y hy => hf.2.1 y hy.1, hf.2.2⟩
  have s1 := @step _ _ _ _ _ _ _ _ P H _ _ hk hi B (fun α f hf => levelRelationCondition_convolution H hk hi.measurable (i := fun x => x⁻¹) (fun x => (map_inv o x).symm)
    (h2.isCompact.image hi) (fun x hx => ⟨x, subset_tsupport _ hx, rfl⟩) (fun y hy F => by
      rw [← integral_inv_eq_self fun x => k x * F (y * x⁻¹), ← integral_inv_eq_self fun x => k x * F x⁻¹,
        ← integral_mul_left_eq_self (fun x => k x⁻¹ * F x⁻¹⁻¹) y]
      congr 1; ext x
      rw [← (h3 y hy (y * x)⁻¹).2]; simp) (c α f hf)) fun α f hf hp hl => (h α f hf hp hl).2
  have s2 := @step _ _ _ _ _ _ _ _ P H _ _ hk' H.cont A (fun α f hf => levelRelationCondition_convolution H hk' H.cont.measurable (i := fun x => x) (fun x => rfl)
    (h2.isCompact.image H.cont) (fun x hx => ⟨x, subset_tsupport _ (by simpa using hx), rfl⟩) (fun y hy F => by
      rw [← integral_mul_left_eq_self (fun x => conj (k x) * F x) y]
      simp only [(h3 y hy _).1]) (c α f hf)) fun α f hf hp hl => (h α f hf hp hl).1
  intro w hw
  refine momentBound_holds _ _ (A * B) _ _ (mul_pos hA hB) thetas_total ?_ w hw
  rintro y hy - ⟨κ, hκ, rfl⟩
  rw [star_convolutionL2 hk H.cont.measurable hk']
  obtain ⟨C, hC, F, a, hF, ha, hy⟩ := exists_mix H hP hy
  have key : ∀ i : ℕ, ∃ F, Fam P K R ((A * B) ^ i * C) F ∧ Rep (((cvL hk' H.cont.measurable * cvL hk hi.measurable) ^ i) y) (mix a F) := by
    intro i
    induction i with
    | zero => exact ⟨F, by simpa using hF, by simpa using hy⟩
    | succ i ih =>
      obtain ⟨F, hF, hy⟩ := ih
      obtain ⟨F, hF, hy⟩ := s1 (by positivity) hF ha hy
      obtain ⟨F, hF, hy⟩ := s2 (by positivity) hF ha hy
      rw [pow_succ', pow_succ']
      exact ⟨F, by simpa only [mul_assoc] using hF, hy⟩
  have hκi : Integrable κ .haar := hκ.1.integrable_of_hasCompactSupport hκ.2
  refine ⟨(∫ g, ‖κ g‖ ∂.haar) * ((∫ t, ‖a t‖) * C), fun i => ?_⟩
  obtain ⟨F, hF, hy⟩ := key i
  rw [(nice hκ).inner hy]
  refine (norm_integral_le_of_norm_le (hκi.norm.mul_const ((∫ t, ‖a t‖) * ((A * B) ^ i * C))) (.of_forall fun g => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_conj, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (CuspThetaTotality.le_mix hF.old ha g) (norm_nonneg _)
  · rw [integral_mul_const]; ring

theorem ac_mul {ν : GA r E →₀ ℂ} (hν : ∀ y ∈ ν.support, detPos y = 0) (u : ℝ → ℂ) (φ : GA r E → ℂ) (g) :
    ac ν (fun g => u (detPos g) * φ g) g = u (detPos g) * ac ν φ g := by
  simp only [ac, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [detPos_mul, hν y hy, add_zero]; ring

def IsNotAnnihilatedClass (K : Set (GA r E)) (R : Set (GA r E →₀ ℂ)) (ν : GA r E →₀ ℂ) (α : Place E → Fin r → ℂ) : Prop := ∃ ψ, LevelRelationCondition K R α ψ ∧ ac ν ψ ≠ 0

theorem IsNotAnnihilatedClass.twist (H : Setup m K o R) {ν : GA r E →₀ ℂ} (hν : ∀ y ∈ ν.support, detPos y = 0) (α) (s : ℂ) (hs : s.re = 0) (h : IsNotAnnihilatedClass K R ν α) :
    IsNotAnnihilatedClass K R ν fun v i => placeNormNegPow v s * α v i := by
  obtain ⟨ψ, h, h0⟩ := h
  refine ⟨_, hf_mul H h (u := fun x => Complex.exp (-s * x)) (CuspClassStability.twist hs h.1), fun e => h0 (funext fun g => ?_)⟩
  exact (mul_eq_zero.1 ((ac_mul hν (fun x => Complex.exp (-s * x)) ψ g).symm.trans (congrFun e g))).resolve_left (Complex.exp_ne_zero _)

theorem image [NeZero r] (H : Setup m K o R) {ν : GA r E →₀ ℂ} (hν : ∀ y ∈ ν.support, detPos y = 0) (h : ∀ α f, LevelRelationCondition K R α f → LevelRelationCondition K R α (ac ν f))
    {w : L2 r E} (hw : w ∈ sp K R) : (ν.sum fun y c => c • right y w) ∈
      (Submodule.span ℂ (prodsQ (ContDiff ℝ ∞) fun α f => LevelRelationCondition K R α f ∧ IsNotAnnihilatedClass K R ν α)).topologicalClosure := by
  let T : L2 r E →L[ℂ] L2 r E := ν.sum fun y c => c • right y
  have e (w) : T w = ν.sum fun y c => c • right y w := by simp [T, Finsupp.sum]
  rw [← e]
  refine map_mem_closure T.continuous (total H hw) fun y hy => ?_
  refine (Submodule.span_le (p := (Submodule.span ℂ _).comap T.toLinearMap)).2 ?_ hy
  rintro y ⟨η, α, f, h1, h2, h3, h4⟩
  have h5 : Rep (T y) fun g => η (detPos g) * ac ν f g :=
    e y ▸ (rep_sum _ fun x => (h4.right x).smul (ν x)).congr fun g => ac_mul hν η f g
  by_cases z : ac ν f = 0
  · exact Submodule.mem_comap.2 ((show T.toLinearMap y = 0 from (h5.congr fun g => by simp [z]).ext Spectral.rep_zero) ▸ zero_mem _)
  · exact Submodule.subset_span ⟨η, α, _, h1, h2, ⟨h α f h3, f, h3, z⟩, h5⟩

end GeneralLinearForms.Converse.Norm
