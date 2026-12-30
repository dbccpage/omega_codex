import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.Defs
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.X.Fr.SphericalSpectralMeasure
open MeasureTheory Filter
open ArtinGalois.AdelicMeasuresSpectralDensities (IsBoundedMeasurable₃ SpecThm)
open scoped Classical
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {m m' : X → ℂ}

theorem bm_const_fun (c : ℂ) : IsBoundedMeasurable₃ fun _ : X => c := ⟨measurable_const, _, fun _ => le_rfl⟩
theorem boundedMeasurable_mul : IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → IsBoundedMeasurable₃ (m * m') := fun ⟨h, _, b⟩ ⟨h', _, b'⟩ =>
  ⟨h.mul h', _, fun x => norm_mul_le_of_le (b x) (b' x)⟩
theorem boundedMeasurable_star : IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ (star m) := fun ⟨h, _, b⟩ =>
  ⟨continuous_star.measurable.comp h, _, fun x => (norm_star _).trans_le (b x)⟩
theorem boundedMeasurable_comp {π : Y → X} (hπ : Measurable π) : IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ (m ∘ π) := fun ⟨h, _, b⟩ => ⟨h.comp hπ, _, fun _ => b _⟩
theorem boundedMeasurable_memLp (ν : Measure X) [IsFiniteMeasure ν] (p : ENNReal) : IsBoundedMeasurable₃ m → MemLp m p ν := fun ⟨h, _, b⟩ =>
  .of_bound h.aestronglyMeasurable _ (.of_forall b)

variable (X) in
def bm : Subalgebra ℂ (X → ℂ) where
  carrier := {m | IsBoundedMeasurable₃ m}
  mul_mem' := boundedMeasurable_mul
  add_mem' := fun ⟨h, _, b⟩ ⟨h', _, b'⟩ => ⟨h.add h', _, fun x => norm_add_le_of_le (b x) (b' x)⟩
  algebraMap_mem' := bm_const_fun

theorem riesz {W : Type} [AddCommGroup W] [Module ℂ W] (A : W →ₗ[ℂ] H) (ℓ : W →ₗ[ℂ] ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, ‖ℓ w‖ ≤ c * ‖A w‖) : ∃ f : H, ‖f‖ ≤ c ∧ ∀ w, inner ℂ f (A w) = ℓ w := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have e : ∀ y, A (s y) = y.1 := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  have b : ∀ y, ‖(ℓ ∘ₗ s) y‖ ≤ c * ‖y‖ := fun y => (h (s y)).trans_eq (by rw [e]; rfl)
  obtain ⟨g, hg, n⟩ := exists_extension_norm_eq _ ((ℓ ∘ₗ s).mkContinuous c b)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, ?_, fun w => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, n]; exact LinearMap.mkContinuous_norm_le _ hc _
  · rw [InnerProductSpace.toDual_symm_apply, hg ⟨A w, w, rfl⟩]
    simpa [e, sub_eq_zero] using h (s ⟨A w, w, rfl⟩ - w)

namespace Calc
variable (C : Calc X H)

def hom : bm X →ₐ[ℂ] H →L[ℂ] H := AlgHom.ofLinearMap
  ⟨⟨fun m => C.Φ m.1, fun a b => C.Φ_add a.2 b.2⟩, fun c a => C.Φ_smul a.2 c⟩ C.Φ_one fun a b => C.Φ_mul a.2 b.2

theorem eLpNorm_eq (h : IsBoundedMeasurable₃ m) (w : H) : eLpNorm m 2 (C.μ w) = ‖C.Φ m w‖ₑ := by
  rw [(boundedMeasurable_memLp _ 2 h).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← C.norm_sq h, ← Real.rpow_two, Real.rpow_rpow_inv (norm_nonneg _) two_ne_zero, ofReal_norm]

theorem eq_iff (h : IsBoundedMeasurable₃ m) (h' : IsBoundedMeasurable₃ m') (w : H) : C.Φ m w = C.Φ m' w ↔ m =ᵐ[C.μ w] m' := by
  have b : IsBoundedMeasurable₃ (m - m') := (bm X).sub_mem h h'
  have e : C.Φ (m - m') = C.Φ m - C.Φ m' := map_sub C.hom ⟨m, h⟩ ⟨m', h'⟩
  rw [eventuallyEq_iff_sub, ← CompatibilityTheory.MeasureTheory.eLpNorm_eq_zero_iff b.1.aestronglyMeasurable two_ne_zero, C.eLpNorm_eq b, e, enorm_eq_zero]
  exact sub_eq_zero.symm

theorem congr (h : IsBoundedMeasurable₃ m) (h' : IsBoundedMeasurable₃ m') (e : ∀ w, m =ᵐ[C.μ w] m') : C.Φ m = C.Φ m' :=
  ContinuousLinearMap.ext fun w => (C.eq_iff h h' w).2 (e w)

def toL2 (w : H) : bm X →ₗ[ℂ] Lp ℂ 2 (C.μ w) where
  toFun m := (boundedMeasurable_memLp _ 2 m.2).toLp m.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_toL2 (w : H) (m : bm X) : ‖C.toL2 w m‖ = ‖C.hom m w‖ :=
  (Lp.norm_toLp m.1 (boundedMeasurable_memLp _ 2 m.2)).trans (by rw [C.eLpNorm_eq m.2, toReal_enorm]; rfl)
theorem coe_toL2 (w : H) (h : IsBoundedMeasurable₃ m) : C.toL2 w ⟨m, h⟩ =ᵐ[C.μ w] m := (boundedMeasurable_memLp _ 2 h).coeFn_toLp

theorem integral_eq (h : IsBoundedMeasurable₃ m) (w : H) : ∫ x, m x ∂C.μ w = inner ℂ w (C.Φ m w) := by
  have key : ∀ a b, inner ℂ (C.toL2 w a) (C.toL2 w b) = inner ℂ (C.hom a w) (C.hom b w) := fun a b => by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    simp only [← (C.toL2 w).map_smul, ← (C.toL2 w).map_add, ← (C.toL2 w).map_sub, norm_toL2]
    simp only [map_smul, map_add, map_sub]; rfl
  have := key 1 ⟨m, h⟩
  rw [map_one C.hom, L2.inner_def] at this
  refine (integral_congr_ae ?_).trans this
  filter_upwards [C.coe_toL2 w h, C.coe_toL2 w (bm_const_fun 1)] with x a (b : C.toL2 w 1 x = 1)
  rw [a, b]; simp

theorem exists_density (w w' : H) : ∃ (ν : Measure X) (d : X → ℂ), ν ≪ C.μ w ∧ ν Set.univ ≤ ‖w‖ₑ * ‖w'‖ₑ ∧ Measurable d ∧
    (∀ x, ‖d x‖ ≤ 1) ∧ ∀ m, IsBoundedMeasurable₃ m → ∫ x, m x * d x ∂ν = inner ℂ w' (C.Φ m w) := by
  obtain ⟨f, hf, e⟩ := riesz (C.toL2 w) ((innerSL ℂ w' ∘L ContinuousLinearMap.apply ℂ H w).toLinearMap ∘ₗ C.hom.toLinearMap)
    (norm_nonneg w') fun m => by rw [norm_toL2]; exact norm_inner_le_norm (𝕜 := ℂ) w' (C.hom m w)
  have mf := (Lp.stronglyMeasurable f).measurable
  refine ⟨(C.μ w).withDensity fun x => ‖f x‖₊, fun x => star (f x) / ‖f x‖, withDensity_absolutelyContinuous _ _, ?_,
    (continuous_star.measurable.comp mf).div (Complex.measurable_ofReal.comp mf.norm), fun x => by simpa using div_self_le_one ‖f x‖, fun m h => ?_⟩
  · have := CompatibilityTheory.MeasureTheory.eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (φ := (1 : X → ℂ)) (Lp.aestronglyMeasurable f)
      aestronglyMeasurable_const
    rw [one_smul, eLpNorm_one_eq_lintegral_enorm, C.eLpNorm_eq (bm X).one_mem, C.Φ_one, ← Lp.enorm_def] at this
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact this.trans (mul_le_mul' le_rfl (enorm_le_iff_norm_le.2 hf))
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  · refine Eq.trans ?_ (e ⟨m, h⟩)
    rw [integral_withDensity_eq_integral_smul mf.nnnorm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [C.coe_toL2 w h] with x a
    rw [a]
    by_cases z : f x = 0
    · simp [z]
    · have : (‖f x‖ : ℂ) ≠ 0 := by simpa using z
      simp [NNReal.smul_def]; field_simp

def map {π : X → Y} (hπ : Measurable π) : Calc Y H where
  Φ m := C.Φ (m ∘ π)
  μ w := (C.μ w).map π
  fin _ := inferInstance
  norm_sq h w := (C.norm_sq (boundedMeasurable_comp hπ h) w).trans
    (integral_map hπ.aemeasurable (h.1.norm.pow_const 2).aestronglyMeasurable).symm
  Φ_one := C.Φ_one
  Φ_star h := C.Φ_star (boundedMeasurable_comp hπ h)
  Φ_smul h := C.Φ_smul (boundedMeasurable_comp hπ h)
  Φ_mul h h' := C.Φ_mul (boundedMeasurable_comp hπ h) (boundedMeasurable_comp hπ h')
  Φ_add h h' := C.Φ_add (boundedMeasurable_comp hπ h) (boundedMeasurable_comp hπ h')

theorem ae_rel {S : Set (H →L[ℂ] H)} (hS : S.Countable) (c : S → bm X) (hc : ∀ A, C.hom (c A) = A.1) (w : H) :
    ∀ᵐ y ∂C.μ w, ∀ (κ : Type) (J : Finset κ) (f : κ → S) (a b : S) (n : ℕ), ∑ x ∈ J, (f x).1 = (n : ℂ) • (a.1 * b.1) →
      ∑ x ∈ J, (c (f x)).1 y = n * ((c a).1 y * (c b).1 y) := by
  have := hS.to_subtype
  have : ∀ᵐ y ∂C.μ w, ∀ (s : Multiset S) (a b : S) (n : ℕ), C.hom (s.map c).sum = C.hom ((n : ℂ) • (c a * c b)) →
      (s.map c).sum.1 y = ((n : ℂ) • (c a * c b)).1 y := by
    simp only [ae_all_iff]
    exact fun s a b n e => (C.eq_iff (s.map c).sum.2 ((n : ℂ) • (c a * c b)).2 w).1 (DFunLike.congr_fun e w)
  filter_upwards [this] with y hy κ J f a b n e
  have := hy (J.val.map f) a b n
  simp only [Multiset.map_map, Finset.sum_map_val, Function.comp, map_sum, map_smul, map_mul, hc] at this
  simpa using this e
end Calc

theorem exists_calc (hT : SpecThm) {S : Set (H →L[ℂ] H)} (hS : S.Countable) (hs : ∀ A ∈ S, star A ∈ S)
    (hc : ∀ A ∈ S, ∀ B ∈ S, Commute A B) : ∃ (Y : Type) (_ : MeasurableSpace Y) (C : Calc Y H) (c : S → bm Y),
    (∀ A, C.hom (c A) = A.1) ∧ (∀ A y, ‖(c A).1 y‖ ≤ ‖A.1‖) ∧
    ∀ A, (∀ B ∈ S, Commute A B) → ∀ m, IsBoundedMeasurable₃ m → Commute A (C.Φ m) := by
  have := hS.to_subtype
  obtain ⟨Φ, μ, h1, hμ, h⟩ := hT H S Subtype.val fun i j => ⟨hc _ i.2 _ j.2, hc _ i.2 _ (hs _ j.2)⟩
  let C : Calc (S → ℂ) H := ⟨Φ, μ, fun w => (hμ w).1, fun b => (h _ b).1, h1, fun b => (h _ b).2.1, fun b => (h _ b).2.2.1,
    fun b b' => ((h _ b).2.2.2.1 _ b').1, fun b b' => ((h _ b).2.2.2.1 _ b').2⟩
  let u (A : S) (y : S → ℂ) : ℂ := if ‖y A‖ ≤ ‖A.1‖ then 1 else 0
  have bu : ∀ A, IsBoundedMeasurable₃ (u A) := fun A => ⟨Measurable.ite (measurableSet_le (measurable_pi_apply A).norm measurable_const)
    measurable_const measurable_const, 1, fun y => by dsimp only [u]; split_ifs <;> simp⟩
  have le : ∀ A (y : S → ℂ), ‖y A * u A y‖ ≤ ‖A.1‖ := fun A y => by dsimp only [u]; split_ifs with h <;> simp [h]
  have bc : ∀ A, IsBoundedMeasurable₃ fun y => y A * u A y := fun A => ⟨(measurable_pi_apply A).mul (bu A).1, _, le A⟩
  refine ⟨_, _, C, fun A => ⟨_, bc A⟩, fun A => ?_, le,
    fun A hA m b => (h m b).2.2.2.2.2 A fun i => ⟨hA _ i.2, hA _ (hs _ i.2)⟩⟩
  have e : Φ (u A) = Φ 1 := C.congr (bu A) (bm_const_fun 1) fun w => (hμ w).2.mono fun y hy => if_pos (hy A)
  exact ((h _ (bu A)).2.2.2.2.1 A (bc A)).trans (by rw [e, h1, mul_one])

theorem ae_le_of_moments {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x) {b B : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, Integrable (fun x => f x ^ n) ν ∧ ∫ x, f x ^ n ∂ν ≤ b ^ n * B) : ∀ᵐ x ∂ν, f x ≤ b := by
  rw [ae_le_const_iff_forall_gt_measure_zero]
  intro c hc
  have c0 := hb.trans_lt hc
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb c0.le) ((div_lt_one c0).2 hc)).mul_const B
  rw [zero_mul] at t
  refine (measureReal_eq_zero_iff).1 (le_antisymm (ge_of_tendsto' t fun n => ?_) measureReal_nonneg)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (pow_pos c0 n)]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => pow_nonneg (h0 x) n) (h n).1 (c ^ n)).trans (h n).2)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => pow_le_pow_left₀ c0.le hx n) (pow_pos c0 n).le

structure Sep [TopologicalSpace X] (K : Set X) (M : Submonoid (X → ℂ)) : Prop where
  cpt : IsCompact K
  cont : ∀ p ∈ M, ContinuousOn p K
  star_mem : ∀ p ∈ M, star p ∈ M
  sep : ∀ x ∈ K, ∀ y ∈ K, (∀ p ∈ M, p x = p y) → x = y

namespace Sep
variable [TopologicalSpace X] {K : Set X} {M : Submonoid (X → ℂ)} (S : Sep K M)
include S

omit [MeasurableSpace X] in
theorem unif {g : X → ℂ} (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ Submodule.span ℂ (M : Set (X → ℂ)), ∀ x ∈ K, ‖g x - p x‖ ≤ ε := by
  have := isCompact_iff_compactSpace.1 S.cpt
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := {f | ∃ p ∈ StarAlgebra.adjoin ℂ (M : Set (X → ℂ)), ∀ x, f x = p x.1}
      mul_mem' := fun ⟨p, hp, e⟩ ⟨q, hq, e'⟩ => ⟨p * q, mul_mem hp hq, fun x => congrArg₂ (· * ·) (e x) (e' x)⟩
      add_mem' := fun ⟨p, hp, e⟩ ⟨q, hq, e'⟩ => ⟨p + q, add_mem hp hq, fun x => congrArg₂ (· + ·) (e x) (e' x)⟩
      algebraMap_mem' := fun c => ⟨algebraMap ℂ _ c, StarSubalgebra.algebraMap_mem _ c, fun _ => rfl⟩
      star_mem' := fun ⟨p, hp, e⟩ => ⟨star p, StarMemClass.star_mem hp, fun x => congrArg star (e x)⟩ }
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y h => by
    obtain ⟨p, hp, e⟩ : ∃ p ∈ M, p x ≠ p y := by
      by_contra! c; exact h (Subtype.ext (S.sep _ x.2 _ y.2 c))
    exact ⟨_, ⟨⟨_, (S.cont p hp).restrict⟩, ⟨p, StarAlgebra.subset_adjoin ℂ _ hp, fun _ => rfl⟩, rfl⟩, e⟩
  have mem : (⟨_, hg.restrict⟩ : C(K, ℂ)) ∈ A.topologicalClosure := by rw [top]; trivial
  obtain ⟨f, ⟨p, hp, e⟩, d⟩ := Metric.mem_closure_iff.1 mem ε hε
  refine ⟨p, ?_, fun x hx => ?_⟩
  · have := (StarAlgebra.adjoin_eq_span (R := ℂ) (M : Set (X → ℂ))).le hp
    rwa [Set.union_eq_left.2 fun q hq => by simpa using S.star_mem _ (Set.mem_star.1 hq), Submonoid.closure_eq] at this
  · rw [← e ⟨x, hx⟩, ← dist_eq_norm]
    exact (ContinuousMap.dist_le hε.le).1 d.le ⟨x, hx⟩

variable [TopologicalSpace.MetrizableSpace X] [BorelSpace X]

theorem integrable {ν : Measure X} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ K) {p : X → ℂ}
    (hp : p ∈ Submodule.span ℂ (M : Set (X → ℂ))) : Integrable p ν := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rw [← Measure.restrict_eq_self_of_ae_mem hν]
    exact (S.cont p hp).integrableOn_compact S.cpt
  | zero => exact integrable_zero _ _ _
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.smul c

theorem approx {ν : Measure X} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ K) {F : X → ℂ} (hF : Integrable F ν) {ε : ℝ}
    (hε : 0 < ε) : ∃ p ∈ Submodule.span ℂ (M : Set (X → ℂ)), ∫ x, ‖F x - p x‖ ∂ν ≤ ε := by
  obtain ⟨g, hg, ig⟩ := hF.exists_boundedContinuous_integral_sub_le (half_pos hε)
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt (half_pos hε) (ν.real Set.univ)
  obtain ⟨p, hp, e⟩ := S.unif g.continuous.continuousOn δ0
  have i : Integrable (fun x => ‖F x - g x‖) ν := (hF.sub ig).norm
  refine ⟨p, hp, ?_⟩
  calc _ ≤ ∫ x, ‖F x - g x‖ + δ ∂ν := integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (i.add (integrable_const _)) (hν.mono fun x hx =>
          (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans (add_le_add le_rfl (e x hx)))
    _ ≤ ε := by rw [integral_add i (integrable_const _), integral_const, smul_eq_mul]; linarith

theorem moments {ι : Type} [Fintype ι] (ν : ι → Measure X) (d : ι → X → ℂ)
    (hν : ∀ i, IsFiniteMeasure (ν i) ∧ IsBoundedMeasurable₃ (d i) ∧ ∀ᵐ x ∂ν i, x ∈ K) (h : ∀ p ∈ M, ∑ i, ∫ x, p x * d i x ∂ν i = 0)
    {F : X → ℂ} (hF : IsBoundedMeasurable₃ F) : ∑ i, ∫ x, F x * d i x ∂ν i = 0 := by
  have := fun i => (hν i).1
  choose b hb using fun i => (hν i).2.1.2
  obtain ⟨B, B0, hB⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (b i))).exists
  have im : ∀ {f : X → ℂ} {i}, Integrable f (ν i) → Integrable (fun x => f x * d i x) (ν i) := fun {f i} hf =>
    hf.mul_bdd (hν i).2.1.1.aestronglyMeasurable (.of_forall (hb i))
  have h' : ∀ p ∈ Submodule.span ℂ (M : Set (X → ℂ)), ∑ i, ∫ x, p x * d i x ∂ν i = 0 := fun p hp => by
    induction hp using Submodule.span_induction with
    | mem p hp => exact h p hp
    | zero => simp
    | add p q hp hq a b =>
      simp only [Pi.add_apply, add_mul,
        fun i => integral_add (im (S.integrable (hν i).2.2 hp)) (im (S.integrable (hν i).2.2 hq)),
        Finset.sum_add_distrib, a, b, add_zero]
    | smul c _ _ a => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, ← Finset.mul_sum, a, mul_zero]
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  obtain ⟨p, hp, e⟩ := S.approx (ν := ∑ i, ν i) (by rw [← Measure.sum_fintype, Measure.ae_sum_iff]; exact fun i => (hν i).2.2)
    ((boundedMeasurable_memLp _ 1 hF).integrable le_rfl) (div_pos hε B0)
  have iF := fun i => (boundedMeasurable_memLp (ν i) 1 hF).integrable le_rfl
  have ip := fun i => S.integrable (hν i).2.2 hp
  have i : ∀ i, Integrable (fun x => ‖F x - p x‖) (ν i) := fun i => ((iF i).sub (ip i)).norm
  rw [integral_finsetSum_measure fun j _ => i j, le_div_iff₀ B0, Finset.sum_mul] at e
  rw [← sub_zero (∑ i, ∫ x, F x * d i x ∂ν i), ← h' p hp, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun j _ => ?_).trans e
  rw [← integral_sub (im (iF j)) (im (ip j)), ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((i j).mul_const _) (.of_forall fun x => by
    rw [← sub_mul]; exact norm_mul_le_of_le le_rfl ((hb j x).trans (hB j)))
end Sep

end ArtinSoluble.X.Fr.SphericalSpectralMeasure
