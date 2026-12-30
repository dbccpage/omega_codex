import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Minkowski

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs.ParabolicDescent
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

def IsBoundedMeasurable₄ {X : Type} [MeasurableSpace X] (H : X → ℂ) : Prop := Measurable H ∧ ∃ C, ∀ x, ‖H x‖ ≤ C

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

theorem IsBoundedMeasurable₄.comp {H : X → ℂ} (h : IsBoundedMeasurable₄ H) {u : Z → X} (hu : Measurable u) : IsBoundedMeasurable₄ fun z => H (u z) :=
  ⟨h.1.comp hu, h.2.imp fun _ hC _ => hC _⟩

theorem IsBoundedMeasurable₄.int {H c : X → ℂ} (h : IsBoundedMeasurable₄ H) {μ : Measure X} (hc : Integrable c μ) : Integrable (fun x => c x * H x) μ := by
  obtain ⟨C, hC⟩ := h.2
  exact hc.mul_bdd h.1.aestronglyMeasurable (.of_forall hC)

theorem isBoundedMeasurable_act {k H : Z → GA r E → ℂ} {b : GA r E → ℝ} (hk : Measurable fun p : Z × GA r E => k p.1 p.2) (hb : Integrable b .haar)
    (hkb : ∀ z x, ‖k z x‖ ≤ b x) (hH : IsBoundedMeasurable₄ fun p : Z × GA r E => H p.1 p.2) : IsBoundedMeasurable₄ fun p : Z × GA r E => act (k p.1) (H p.1) p.2 := by
  obtain ⟨hm, C, hC⟩ := hH
  refine ⟨?_, ∫ x, b x * C ∂.haar, fun p => norm_integral_le_of_norm_le (hb.mul_const C) (.of_forall fun x => ?_)⟩
  · have : Measurable fun q : (Z × GA r E) × GA r E => k q.1.1 q.2 * H q.1.1 (q.1.2 * q.2) :=
      (hk.comp (measurable_fst.fst.prodMk measurable_snd)).mul (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.mul measurable_snd)))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  · rw [norm_mul]
    exact mul_le_mul (hkb _ _) (hC (p.1, p.2 * x)) (norm_nonneg _) ((norm_nonneg _).trans (hkb p.1 x))

def Ker (k : GA r E → ℂ) : Prop := Measurable k ∧ Integrable k .haar

theorem Ker.mb {k : GA r E → ℂ} (hk : Ker k) {H : Z → GA r E → ℂ} (hH : IsBoundedMeasurable₄ fun p : Z × GA r E => H p.1 p.2) :
    IsBoundedMeasurable₄ fun p : Z × GA r E => act k (H p.1) p.2 :=
  isBoundedMeasurable_act (k := fun _ => k) (hk.1.comp measurable_snd) hk.2.norm (fun _ _ => le_rfl) hH

theorem act_int {ν : Measure Z} [SFinite ν] {c : Z → ℂ} (hc : Integrable c ν) {k : GA r E → ℂ} (hk : Ker k) {H : Z → GA r E → ℂ}
    (hH : IsBoundedMeasurable₄ fun p : Z × GA r E => H p.1 p.2) : act k (fun g => ∫ z, c z * H z g ∂ν) = fun g => ∫ z, c z * act k (H z) g ∂ν := by
  funext g
  simp only [act, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1; funext z; congr 1; funext x; ring
  · have := (hH.comp (u := fun p : GA r E × Z => (p.2, g * p.1)) (measurable_snd.prodMk (measurable_fst.const_mul g))).int (hk.2.mul_prod hc)
    simp only [mul_assoc] at this
    exact this

variable {a : ℕ → Place E → ℂ}

section
variable {φ : RealMat r r E → ℂ} {R : ℂ} {ξ : ℕ → Mat r r E}

theorem isBoundedMeasurable_ops (hk : ∀ i, Ker (ker (a i) φ R (ξ i))) (i : ℕ) : ∀ {H : Z → GA r E → ℂ}, (IsBoundedMeasurable₄ fun p : Z × GA r E => H p.1 p.2) →
    IsBoundedMeasurable₄ fun p : Z × GA r E => ops a φ R ξ i (H p.1) p.2 := by
  induction i with
  | zero => exact fun h => h
  | succ i ih => exact fun h => ih (H := fun z => act _ _) ((hk i).mb h)

theorem ops_int {ν : Measure Z} [SFinite ν] {c : Z → ℂ} (hc : Integrable c ν) (hk : ∀ i, Ker (ker (a i) φ R (ξ i))) (i : ℕ) :
    ∀ {H : Z → GA r E → ℂ}, (IsBoundedMeasurable₄ fun p : Z × GA r E => H p.1 p.2) →
    ops a φ R ξ i (fun g => ∫ z, c z * H z g ∂ν) = fun g => ∫ z, c z * ops a φ R ξ i (H z) g ∂ν := by
  induction i with
  | zero => exact fun h => rfl
  | succ i ih =>
    intro H h
    rw [ops, act_int hc (hk i) h, ih (H := fun z => act _ (H z)) ((hk i).mb h)]
    rfl

theorem ops_congr {ξ' : ℕ → Mat r r E} (i : ℕ) : (∀ j < i, ξ j = ξ' j) → ∀ f, ops a φ R ξ i f = ops a φ R ξ' i f := by
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih => intro h f; rw [ops, ops, h i (by omega), ih fun j hj => h j (by omega)]

theorem ops_update (i : ℕ) (ζ : Mat r r E) (f : GA r E → ℂ) :
    ops a φ R (Function.update ξ i ζ) (i + 1) f = ops a φ R ξ i (act (ker (a i) φ R ζ) f) := by
  rw [ops, Function.update_self, ops_congr i fun j hj => Function.update_of_ne hj.ne _ _]

theorem hts_update_succ (i : ℕ) (ζ : Mat r r E) : hts (Function.update ξ i ζ) (i + 1) = hts ξ i * ht ζ := by
  rw [hts, Finset.prod_range_succ, Function.update_self, hts]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]
end

def two (k₁ : GA r E → ℂ) (k₂ : GA r' E → ℂ) (F : Levi r r' E → ℂ) (m : Levi r r' E) : ℂ :=
  act k₁ (fun m₁ => act k₂ (fun m₂ => F (m₁, m₂)) m.2) m.1

variable (a) in
def iteratedLeviOperator (φ₁ : RealMat r r E → ℂ) (φ₂ : RealMat r' r' E → ℂ) (R₁ R₂ : ℂ) (ξ₁ : ℕ → Mat r r E) (ξ₂ : ℕ → Mat r' r' E) (i : ℕ)
    (F : Levi r r' E → ℂ) (m : Levi r r' E) : ℂ :=
  ops a φ₁ R₁ ξ₁ i (fun m₁ => ops a φ₂ R₂ ξ₂ i (fun m₂ => F (m₁, m₂)) m.2) m.1

theorem isBoundedMeasurable_two {k₁ : Z → GA r E → ℂ} {k₂ : Z → GA r' E → ℂ} {b₁ : GA r E → ℝ} {b₂ : GA r' E → ℝ} {F : Z → Levi r r' E → ℂ}
    (hk₁ : Measurable fun p : Z × GA r E => k₁ p.1 p.2) (hb₁ : Integrable b₁ .haar) (h₁ : ∀ z x, ‖k₁ z x‖ ≤ b₁ x)
    (hk₂ : Measurable fun p : Z × GA r' E => k₂ p.1 p.2) (hb₂ : Integrable b₂ .haar) (h₂ : ∀ z x, ‖k₂ z x‖ ≤ b₂ x)
    (hF : IsBoundedMeasurable₄ fun p : Z × Levi r r' E => F p.1 p.2) : IsBoundedMeasurable₄ fun p : Z × Levi r r' E => two (k₁ p.1) (k₂ p.1) (F p.1) p.2 := by
  have e1 := isBoundedMeasurable_act (Z := Z × GA r E) (k := fun q => k₂ q.1) (H := fun q m₂ => F q.1 (q.2, m₂))
    (hk₂.comp (measurable_fst.fst.prodMk measurable_snd)) hb₂ (fun _ _ => h₂ _ _)
    (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have e2 := isBoundedMeasurable_act (Z := Z × GA r' E) (k := fun q => k₁ q.1) (H := fun q m₁ => act (k₂ q.1) (fun m₂ => F q.1 (m₁, m₂)) q.2)
    (hk₁.comp (measurable_fst.fst.prodMk measurable_snd)) hb₁ (fun _ _ => h₁ _ _)
    (e1.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
  exact e2.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

variable {φ₁ : RealMat r r E → ℂ} {φ₂ : RealMat r' r' E → ℂ} {R₁ R₂ : ℂ} {ξ₁ : ℕ → Mat r r E} {ξ₂ : ℕ → Mat r' r' E}

theorem isBoundedMeasurable_ops_second_factor (h₂ : ∀ i, Ker (ker (a i) φ₂ R₂ (ξ₂ i))) (i : ℕ) {F : Z → Levi r r' E → ℂ} (hF : IsBoundedMeasurable₄ fun p : Z × Levi r r' E => F p.1 p.2) :
    IsBoundedMeasurable₄ fun p : (Z × GA r E) × GA r' E => ops a φ₂ R₂ ξ₂ i (fun m₂ => F p.1.1 (p.1.2, m₂)) p.2 :=
  isBoundedMeasurable_ops (Z := Z × GA r E) h₂ i (H := fun q m₂ => F q.1 (q.2, m₂)) (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))

theorem mb_twos_param (h₁ : ∀ i, Ker (ker (a i) φ₁ R₁ (ξ₁ i))) (h₂ : ∀ i, Ker (ker (a i) φ₂ R₂ (ξ₂ i))) (i : ℕ) {F : Z → Levi r r' E → ℂ}
    (hF : IsBoundedMeasurable₄ fun p : Z × Levi r r' E => F p.1 p.2) : IsBoundedMeasurable₄ fun p : Z × Levi r r' E => iteratedLeviOperator a φ₁ φ₂ R₁ R₂ ξ₁ ξ₂ i (F p.1) p.2 := by
  have e2 := isBoundedMeasurable_ops (Z := Z × GA r' E) h₁ i (H := fun q m₁ => ops a φ₂ R₂ ξ₂ i (fun m₂ => F q.1 (m₁, m₂)) q.2)
    ((isBoundedMeasurable_ops_second_factor h₂ i hF).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
  exact e2.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

theorem twos_integral_comm {ν : Measure Z} [SFinite ν] {c : Z → ℂ} (hc : Integrable c ν)
    (h₁ : ∀ i, Ker (ker (a i) φ₁ R₁ (ξ₁ i))) (h₂ : ∀ i, Ker (ker (a i) φ₂ R₂ (ξ₂ i))) (i : ℕ) {F : Z → Levi r r' E → ℂ}
    (hF : IsBoundedMeasurable₄ fun p : Z × Levi r r' E => F p.1 p.2) (m : Levi r r' E) :
    iteratedLeviOperator a φ₁ φ₂ R₁ R₂ ξ₁ ξ₂ i (fun m => ∫ z, c z * F z m ∂ν) m = ∫ z, c z * iteratedLeviOperator a φ₁ φ₂ R₁ R₂ ξ₁ ξ₂ i (F z) m ∂ν := by
  unfold iteratedLeviOperator
  have e : ∀ m₁ : GA r E, ops a φ₂ R₂ ξ₂ i (fun m₂ => ∫ z, c z * F z (m₁, m₂) ∂ν) = _ := fun m₁ =>
    ops_int hc h₂ i (H := fun z m₂ => F z (m₁, m₂)) (hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  simp only [e]
  rw [ops_int hc h₁ i (H := fun z m₁ => ops a φ₂ R₂ ξ₂ i (fun m₂ => F z (m₁, m₂)) m.2)
    ((isBoundedMeasurable_ops_second_factor h₂ i hF).comp (measurable_id.prodMk measurable_const))]

theorem twos_two_eq_twos_update_succ (h₂ : ∀ i, Ker (ker (a i) φ₂ R₂ (ξ₂ i))) (i : ℕ) {ζ₁ : Mat r r E} {ζ₂ : Mat r' r' E}
    (k₁ : Ker (ker (a i) φ₁ R₁ ζ₁)) (k₂ : Ker (ker (a i) φ₂ R₂ ζ₂)) {F : Levi r r' E → ℂ} (hF : IsBoundedMeasurable₄ F) :
    iteratedLeviOperator a φ₁ φ₂ R₁ R₂ ξ₁ ξ₂ i (two (ker (a i) φ₁ R₁ ζ₁) (ker (a i) φ₂ R₂ ζ₂) F) =
      iteratedLeviOperator a φ₁ φ₂ R₁ R₂ (Function.update ξ₁ i ζ₁) (Function.update ξ₂ i ζ₂) (i + 1) F := by
  funext m
  unfold iteratedLeviOperator
  simp only [ops_update]
  congr 1
  funext m₁
  have := ops_int k₁.2 h₂ i (H := fun x => act (ker (a i) φ₂ R₂ ζ₂) fun m₂ => F (m₁ * x, m₂))
    (k₂.mb (H := fun x m₂ => F (m₁ * x, m₂)) (hF.comp ((measurable_fst.const_mul m₁).prodMk measurable_snd)))
  exact congrFun this m.2

instance instSFiniteGAVol_automorphicForms : SFinite (vol r E) := by unfold vol; infer_instance

theorem measurable_wt (j : ℝ) : Measurable (wt j : GA r E → ℂ) :=
  (Complex.continuous_ofReal.comp ((Spectral.tentFunction₈ 1).continuous.comp (continuous_detPos.sub continuous_const))).measurable

theorem nj_integral_le_lintegral {ν : Measure Z} [SFinite ν] {c : Z → ℂ} (hc : Measurable c) {F : Z → Levi r r' E → ℂ}
    (hF : Measurable fun p : Z × Levi r r' E => F p.1 p.2) (j j' : ℝ) :
    nj j j' (fun m => ∫ z, c z * F z m ∂ν) ≤ ∫⁻ z, ‖c z‖ₑ * nj j j' (F z) ∂ν := by
  unfold nj
  simp only [← integral_const_mul]
  refine (MinkowskiIntegralInequality.eLpNorm_integral_le (F := fun z (m : Levi r r' E) => wt j m.1 * wt j' m.2 * (c z * F z m)) ?_).trans (lintegral_mono fun z => ?_)
  · exact ((((measurable_wt j).comp measurable_snd.fst).mul ((measurable_wt j').comp measurable_snd.snd)).mul
      ((hc.comp measurable_fst).mul hF)).aestronglyMeasurable
  · rw [← eLpNorm_const_smul]
    refine le_of_eq ?_
    congr 1; funext m; simp only [Pi.smul_apply, smul_eq_mul]; ring

end GeneralLinearForms.Arcs.ParabolicDescent
