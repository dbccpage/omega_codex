import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Balance
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Core8
open ArtinGalois.BalanceStatements

variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  {q : V → ℕ} {Eg : ∀ v, ℕ → Submodule ℂ (G v → ℂ)} {M : ℕ} {nq : ℕ → ℕ} {l : ℝ}

theorem len_continuous (hG : Graded q Eg M nq) {f : (∀ v, G v) → ℂ} (hf : f ∈ BoundedLengthSpan q Eg l) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, g, hg, -, rfl⟩ := hx
      exact continuous_finsetProd _ fun v _ => (hG.cont v _ _ (hg v)).comp (continuous_apply v)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

theorem len_star (hG : Graded q Eg M nq) {f : (∀ v, G v) → ℂ} (hf : f ∈ BoundedLengthSpan q Eg l) : star f ∈ BoundedLengthSpan q Eg l := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, g, hg, hl, rfl⟩ := hx
      refine Submodule.subset_span ⟨j, fun v => star (g v), fun v => hG.cj v _ _ (hg v), hl, ?_⟩
      funext z
      simp
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

theorem len_conj (hG : Graded q Eg M nq) {f : (∀ v, G v) → ℂ} (hf : f ∈ BoundedLengthSpan q Eg l) (a b : ∀ v, G v) :
    (fun z => f (a * z * b)) ∈ BoundedLengthSpan q Eg l := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, g, hg, hl, rfl⟩ := hx
      refine Submodule.subset_span ⟨j, fun v z => g v (a v * z * b v),
        fun v => (hG.inv v _ _ (hg v)).1 (a v) (b v), hl, ?_⟩
      funext z
      simp
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

theorem len_finite (hG : Graded q Eg M nq) : Module.Finite ℂ (BoundedLengthSpan q Eg l) := by
  let n : ℕ := ⌊l⌋₊
  haveI : ∀ v, Module.Finite ℂ (Eg v n) := fun v => (hG.dim v n).1
  let b := fun v => Module.finBasis ℂ (Eg v n)
  let F := fun (c : ∀ v, Fin (Module.finrank ℂ (Eg v n))) (z : ∀ v, G v) => ∏ v, (b v (c v) : G v → ℂ) (z v)
  haveI : Module.Finite ℂ (Submodule.span ℂ (Set.range F)) := Module.Finite.span_of_finite ℂ (Set.finite_range F)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range F)) (Submodule.span_le.2 ?_)
  rintro _ ⟨j, g, hg, hl, rfl⟩
  have hj : ∀ v, j v ≤ n := fun v => by
    refine Nat.le_floor (le_trans ?_ hl)
    have h1 : j v ≤ q v ^ j v := (Nat.lt_pow_self (hG.two v)).le
    have h2 : q v ^ j v ≤ ∏ w, q w ^ j w := Finset.single_le_prod' (f := fun w => q w ^ j w)
      (fun w _ => Nat.one_le_pow _ _ (lt_of_lt_of_le two_pos (hG.two w))) (Finset.mem_univ v)
    exact_mod_cast h1.trans h2
  let g' : ∀ v, Eg v n := fun v => ⟨g v, hG.mono v (hj v) (hg v)⟩
  have e : (fun z : ∀ v, G v => ∏ v, g v (z v)) = ∑ c, (∏ v, (b v).repr (g' v) (c v)) • F c := by
    funext z
    have h : ∀ v, g v (z v) = ∑ i, (b v).repr (g' v) i * (b v i : G v → ℂ) (z v) := fun v => by
      have h' := congrArg (fun w : Eg v n => (w : G v → ℂ) (z v)) ((b v).sum_repr (g' v))
      refine Eq.trans h'.symm ?_
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, F, ← Finset.prod_mul_distrib]
    exact Fintype.prod_sum _
  rw [e]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

variable [∀ v, IsTopologicalGroup (G v)] [∀ v, CompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (μ : ∀ v, Measure (G v)) [∀ v, IsProbabilityMeasure (μ v)] [∀ v, (μ v).IsMulLeftInvariant]

theorem integ {W : Type} [NormedAddCommGroup W] {f : (∀ v, G v) → W} (hf : Continuous f) :
    Integrable f (Measure.pi μ) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem pi_openPos : (Measure.pi μ).IsOpenPosMeasure :=
  isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := Measure.pi μ) Set.univ isCompact_univ
    (by rw [measure_univ]; exact one_ne_zero)

theorem eq_zero_of_int {d : (∀ v, G v) → ℂ} (hd : Continuous d)
    (h : ∫ z, d z * conj (d z) ∂(Measure.pi μ) = 0) : d = 0 := by
  haveI := pi_openPos μ
  simp only [Complex.mul_conj] at h
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun z => normSq_nonneg _) (integ μ (continuous_normSq.comp hd))] at h
  have h' := ((continuous_normSq.comp hd).ae_eq_iff_eq (Measure.pi μ) continuous_const).1 h
  funext z
  exact normSq_eq_zero.1 (congrFun h' z)

def IsProjectionOnto (F : Submodule ℂ ((∀ v, G v) → ℂ)) (u P : (∀ v, G v) → ℂ) : Prop :=
  P ∈ F ∧ ∀ f ∈ F, ∫ z, (u z - P z) * f z ∂(Measure.pi μ) = 0

theorem isProjectionOnto_unique (hG : Graded q Eg M nq) {u P P' : (∀ v, G v) → ℂ} (hu : Continuous u)
    (h : IsProjectionOnto μ (BoundedLengthSpan q Eg l) u P) (h' : IsProjectionOnto μ (BoundedLengthSpan q Eg l) u P') : P = P' := by
  have hd : P - P' ∈ BoundedLengthSpan q Eg l := sub_mem h.1 h'.1
  have hc := len_continuous hG hd
  refine sub_eq_zero.1 (eq_zero_of_int μ hc ?_)
  have hs := len_star hG hd
  have e1 := h.2 _ hs
  have e2 := h'.2 _ hs
  have c1 := len_continuous hG h.1
  have c2 := len_continuous hG h'.1
  have c3 := len_continuous hG hs
  have e : ∀ z, (P - P') z * conj ((P - P') z) = (u z - P' z) * star (P - P') z - (u z - P z) * star (P - P') z := fun z => by
    simp
    ring
  simp only [e]
  refine (integral_sub (integ μ ((hu.sub c2).mul c3)) (integ μ ((hu.sub c1).mul c3))).trans ?_
  exact (congrArg₂ (· - ·) e2 e1).trans (sub_zero 0)

theorem exists_isProjectionOnto (hG : Graded q Eg M nq) {u : (∀ v, G v) → ℂ} (hu : Continuous u) :
    ∃ P, IsProjectionOnto μ (BoundedLengthSpan q Eg l) u P := by
  haveI := len_finite (l := l) hG
  let F := BoundedLengthSpan q Eg l
  have hc : ∀ f : F, Continuous (f : (∀ v, G v) → ℂ) := fun f => len_continuous hG f.2
  let B : F →ₗ[ℂ] Module.Dual ℂ F := LinearMap.mk₂ ℂ
    (fun f g : F => ∫ z, (f : (∀ v, G v) → ℂ) z * (g : (∀ v, G v) → ℂ) z ∂(Measure.pi μ))
    (fun f f' g => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integ μ ((hc f).mul (hc g))) (integ μ ((hc f').mul (hc g))))
    (fun c f g => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun f g g' => by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add (integ μ ((hc f).mul (hc g))) (integ μ ((hc f).mul (hc g'))))
    (fun c f g => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      exact integral_const_mul _ _)
  let φ : Module.Dual ℂ F :=
    { toFun := fun g => ∫ z, u z * (g : (∀ v, G v) → ℂ) z ∂(Measure.pi μ)
      map_add' := fun g g' => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integ μ (hu.mul (hc g))) (integ μ (hu.mul (hc g')))
      map_smul' := fun c g => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, RingHom.id_apply]
        exact integral_const_mul _ _ }
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have := LinearMap.congr_fun hf ⟨star (f : (∀ v, G v) → ℂ), len_star hG f.2⟩
    exact Subtype.ext (eq_zero_of_int μ (hc f) this)
  obtain ⟨f, hf⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hi φ
  refine ⟨f, f.2, fun g hg => ?_⟩
  have h : ∫ z, (f : (∀ v, G v) → ℂ) z * g z ∂(Measure.pi μ) = ∫ z, u z * g z ∂(Measure.pi μ) :=
    LinearMap.congr_fun hf ⟨g, hg⟩
  simp only [sub_mul]
  exact (integral_sub (integ μ (hu.mul (len_continuous hG hg))) (integ μ ((hc f).mul (len_continuous hG hg)))).trans
    (sub_eq_zero.2 h.symm)

theorem isProjectionOnto_star (hG : Graded q Eg M nq) {u P : (∀ v, G v) → ℂ} (h : IsProjectionOnto μ (BoundedLengthSpan q Eg l) u P) :
    IsProjectionOnto μ (BoundedLengthSpan q Eg l) (star u) (star P) := by
  refine ⟨len_star hG h.1, fun f hf => ?_⟩
  have e : ∀ z, (star u z - star P z) * f z = conj ((u z - P z) * star f z) := fun z => by simp
  simp only [e]
  rw [integral_conj, h.2 _ (len_star hG hf), map_zero]

theorem isClass_projection (hG : Graded q Eg M nq) {u P : (∀ v, G v) → ℂ} (hu : Continuous u) (hcl : IsClass u)
    (h : IsProjectionOnto μ (BoundedLengthSpan q Eg l) u P) : IsClass P := by
  intro a z
  haveI := pi_openPos μ
  have hh : (Measure.pi μ).IsHaarMeasure := {}
  have hr : (Measure.pi μ).IsMulRightInvariant := ⟨fun g => by
    haveI := Measure.isProbabilityMeasure_map (μ := Measure.pi μ) (measurable_mul_const g).aemeasurable
    haveI : (Measure.map (· * g) (Measure.pi μ)).IsHaarMeasure :=
      { toIsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
          (by rw [measure_univ]; exact one_ne_zero) }
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have h' : IsProjectionOnto μ (BoundedLengthSpan q Eg l) u fun z => P (a * z * a⁻¹) := by
    refine ⟨len_conj hG h.1 a a⁻¹, fun f hf => ?_⟩
    have hf' := h.2 _ (len_conj hG hf a⁻¹ a)
    rw [← integral_mul_left_eq_self _ a, ← integral_mul_right_eq_self _ a⁻¹] at hf'
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) hf'
    simp only
    rw [show a⁻¹ * (a * (z * a⁻¹)) * a = z by group, show a * (z * a⁻¹) = a * z * a⁻¹ by group, hcl a z]
  exact congrFun (isProjectionOnto_unique μ hG hu h' h) z

end ArtinGaloisProofs.A6Core8
