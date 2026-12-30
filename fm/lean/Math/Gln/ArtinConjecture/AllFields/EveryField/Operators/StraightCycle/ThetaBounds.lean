import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle
noncomputable section
open MeasureTheory Function Matrix Filter Topology NumberField
open scoped ComplexOrder
namespace ArtinAllFields.EF.Op.StraightCycle
open ArtinSoluble.L.Op ArtinSoluble.L.Op.Th
open ArtinSoluble.Z.K (herm)
variable {k J X Y V ι : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] [Fintype X] [Fintype ι] [TopologicalSpace Y] {σ : k →+* ℂ} {ϕ : (J → k) → ℂ}

def mix (t : X → ℝ) (H : X → Matrix J J ℂ) : Matrix J J ℂ := ∑ x, (t x : ℂ) • H x

theorem mix_eq (t : X → ℝ) (H : X → Matrix J J ℂ) : mix t H = ∑ x, t x • H x := by simp [mix]

theorem herm_mix (t : X → ℝ) (H : X → Matrix J J ℂ) (z) : herm (mix t H) z z = ∑ x, t x * herm (H x) z z := herm_sum H t z

section
variable {U : Submodule k (J → k)} {H B : Matrix J J ℂ}

theorem herm_nonneg (h : H.PosSemidef) (z) : 0 ≤ herm H z z := by simpa [herm] using h.dotProduct_mulVec_nonneg (star z)

theorem isForm_smul (h : IsForm σ U H) {c : ℝ} (c0 : 0 < c) : IsForm σ U (c • H) :=
  ⟨h.pos.smul c0.le, fun z => by rw [← h.ker]; simp [herm, smul_mulVec, c0.ne']⟩

theorem isForm_sub (h : IsForm σ U H) (b : B.PosSemidef) (le : ∀ z, herm H z z = 0 → herm B z z = 0) : ∃ c > (0 : ℝ), IsForm σ U (H - c • B) := by
  obtain ⟨A, -, hA⟩ := exists_root h.pos
  obtain ⟨A', -, hB⟩ := exists_root b
  obtain ⟨f, hf⟩ := (A.ker.liftQ A le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨C, C0, hC⟩ := (A.ker.liftQ A' (fun z => by simpa [hA, hB] using le z) ∘ₗ f).toContinuousLinearMap.bound
  have l (z) : (2 * C ^ 2)⁻¹ * ‖A' z‖ ^ 2 ≤ ‖A z‖ ^ 2 / 2 := by
    have : ‖A' z‖ ≤ C * ‖A z‖ := by simpa [show f (A z) = _ from LinearMap.congr_fun hf (Submodule.Quotient.mk z)] using hC (A z)
    grw [this]; exact le_of_eq (by field_simp)
  have c0 : 0 < (2 * C ^ 2)⁻¹ := by positivity
  generalize (2 * C ^ 2)⁻¹ = c at l c0
  have e (z) : herm (H - c • B) z z = (‖A z‖ ^ 2 - c * ‖A' z‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, ← hA, ← hB]; simp [herm, sub_mulVec, smul_mulVec]
  have p (z) : 0 ≤ c * ‖A' z‖ ^ 2 := by positivity
  refine ⟨c, c0, .of_dotProduct_mulVec_nonneg (h.pos.1.sub (b.smul c0.le).1) fun z => ?_, fun z => ?_⟩
  · have := e (star z)
    rw [herm, star_star] at this
    rw [this, Complex.zero_le_real]; linarith [l (star z), p (star z)]
  · rw [← h.ker, e, hA, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero]
    constructor <;> intro <;> linarith [l z, p z]

theorem exists_cone {H : Y → Matrix J J ℂ} (c : Continuous H) (h : ∀ y, IsForm σ U (H y)) (y₀ : Y) :
    ∃ (n : ℕ) (B : Fin (n + 1) → Matrix J J ℂ), (∀ i, IsForm σ U (B i)) ∧ ∀ᶠ y in 𝓝 y₀, ∃ a, (∀ i, 1 ≤ a i) ∧ H y = mix a B := by
  obtain ⟨B, b1, b2, b3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range H)
  have hB (i) : IsForm σ U (B i) := (b1 i).elim fun y e => e ▸ h y
  obtain ⟨f, hf⟩ := (Fintype.linearCombination ℝ B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 b3.fintypeLinearCombination_injective)
  have e (y) : ∑ i, f (H y) i • B i = H y := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (b2.ge (Submodule.subset_span ⟨y, rfl⟩))
    rw [← ha, show f (∑ i, a i • B i) = a from LinearMap.congr_fun hf a]
  obtain ⟨ε, e0, he⟩ := isForm_sub (h y₀) (posSemidef_sum .univ fun i _ => (hB i).pos) fun z hz => by
    rw [herm, sum_mulVec, dotProduct_sum]; exact Fintype.sum_eq_zero _ fun i => ((hB i).ker z).2 (((h y₀).ker z).1 hz)
  refine ⟨_, Fin.cons _ fun i => (ε / 2) • B i, Fin.cases he fun i => isForm_smul (hB i) (half_pos e0), ?_⟩
  filter_upwards [eventually_all.2 fun i => (((continuous_apply i).comp' (f.continuous_of_finiteDimensional.comp' c)).tendsto y₀).eventually_const_lt (sub_lt_self _ (half_pos e0))] with y hy
  refine ⟨Fin.cons 1 fun i => (f (H y) i - f (H y₀) i + ε) / (ε / 2), Fin.cases le_rfl fun i => (one_le_div (half_pos e0)).2 (by linarith [hy i]), ?_⟩
  simp only [mix_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_smul, div_mul_cancel₀ _ (half_pos e0).ne', add_smul, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, e, ← Finset.smul_sum, one_smul]
  abel
end

inductive IsContinuousCoeffPolynomial : (Y → (X → ℝ) → (J → ℂ) → ℂ) → Prop
  | mon (R : MvPolynomial (J ⊕ J) ℂ) (n : X → ℕ) {a : Y → ℂ} : Continuous a → IsContinuousCoeffPolynomial fun y t z => R.eval (Sum.elim z (star z)) * (a y * ∏ x, (t x : ℂ) ^ n x)
  | add {F G} : IsContinuousCoeffPolynomial F → IsContinuousCoeffPolynomial G → IsContinuousCoeffPolynomial fun y t z => F y t z + G y t z

namespace IsContinuousCoeffPolynomial
theorem c {a : Y → ℂ} (h : Continuous a) : IsContinuousCoeffPolynomial (X := X) (J := J) fun y _ _ => a y := by simpa using mon (J := J) (X := X) 1 0 h
theorem t (x : X) : IsContinuousCoeffPolynomial (Y := Y) (J := J) fun _ t _ => t x := by classical simpa [Pi.single_apply] using mon (Y := Y) (J := J) 1 (Pi.single x 1) continuous_one
theorem bar (j : J) : IsContinuousCoeffPolynomial (Y := Y) (X := X) fun _ _ z => star z j := by simpa using mon (Y := Y) (X := X) (.X (.inr j)) 0 continuous_one
theorem mul {F G : Y → (X → ℝ) → (J → ℂ) → ℂ} (f : IsContinuousCoeffPolynomial F) (g : IsContinuousCoeffPolynomial G) : IsContinuousCoeffPolynomial fun y t z => F y t z * G y t z := by
  induction f with
  | add _ _ a b => simpa only [add_mul] using a.add b
  | mon R n a => induction g with
    | add _ _ a b => simpa only [mul_add] using a.add b
    | mon S m b => convert mon (R * S) (n + m) (a.mul b) using 4; simp [pow_add, Finset.prod_mul_distrib]; ring
variable {F : Y → (X → ℝ) → (J → ℂ) → ι → ℂ}
theorem eval (h : ∀ i, IsContinuousCoeffPolynomial (F · · · i)) (P : MvPolynomial ι ℂ) : IsContinuousCoeffPolynomial fun y t z => P.eval (F y t z) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using c continuous_const
  | add _ _ a b => simpa using a.add b
  | mul_X _ i a => simpa using a.mul (h i)
theorem sum (h : ∀ i, IsContinuousCoeffPolynomial (F · · · i)) : IsContinuousCoeffPolynomial fun y t z => ∑ i, F y t z i := by simpa using eval h (∑ i, .X i)
theorem prod (h : ∀ i, IsContinuousCoeffPolynomial (F · · · i)) : IsContinuousCoeffPolynomial fun y t z => ∏ i, F y t z i := by simpa using eval h (∏ i, .X i)
end IsContinuousCoeffPolynomial

structure Dom (f : Y → (X → ℝ) → V → ℂ) : Prop where
  term : ∀ l, Continuous fun z : Y × _ => f z.1 z.2 l
  sum : ∀ y t, (∀ x, 0 < t x) → Summable (f y t)
  cont : ∀ t, (∀ x, 0 < t x) → Continuous fun y => ∑' l, f y t l
  le : ∀ y₀, ∃ b, Integrable b (orth X) ∧ ∀ᶠ y in 𝓝 y₀, ∀ t, (∀ x, 0 < t x) → ‖∑' l, f y t l‖ ≤ b t

namespace Dom
variable {f g : Y → (X → ℝ) → V → ℂ}
theorem zero : Dom (X := X) fun (_ : Y) _ (_ : V) => 0 :=
  ⟨fun _ => continuous_const, fun _ _ _ => summable_zero, fun _ _ => continuous_const, fun _ => ⟨0, integrable_zero _ _ _, by simp⟩⟩

theorem add (a : Dom f) (b : Dom g) : Dom fun y t l => f y t l + g y t l := by
  have e (y t h) := (a.sum y t h).tsum_add (b.sum y t h)
  refine ⟨fun l => (a.term l).add (b.term l), fun y t h => (a.sum y t h).add (b.sum y t h), fun t h => ((a.cont t h).add (b.cont t h)).congr fun y => (e y t h).symm, fun y => ?_⟩
  obtain ⟨_, a1, a2⟩ := a.le y
  obtain ⟨_, b1, b2⟩ := b.le y
  exact ⟨_, a1.add b1, (a2.and b2).mono fun y k t h => e y t h ▸ norm_add_le_of_le (k.1 t h) (k.2 t h)⟩

variable [Countable V] [SecondCountableTopology Y]

theorem meas (h : Dom f) (y) : AEStronglyMeasurable (fun t => ∑' l, f y t l) (orth X) :=
  (Measurable.tsum fun l => ((h.term l).comp' (.prodMk_right y)).measurable).aestronglyMeasurable

theorem continuous (h : Dom f) : Continuous fun y => ∫ t, ∑' l, f y t l ∂orth X := continuous_iff_continuousAt.2 fun y =>
  let ⟨_, b1, b2⟩ := h.le y
  continuousAt_of_dominated (.of_forall h.meas) (b2.mono fun _ => ae_orth.mono) b1 (ae_orth.mono fun t k => (h.cont t k).continuousAt)

theorem integrable {f : (ι → ℝ) → (X → ℝ) → V → ℂ} (h : Dom f) : Integrable (uncurry fun y t => ∑' l, f y t l) ((volume.restrict (Set.Icc 0 1)).prod (orth X)) := by
  refine (integrable_prod_iff (Measurable.tsum fun l => (h.term l).measurable).aestronglyMeasurable).2
    ⟨.of_forall fun y => ?_, Continuous.integrableOn_Icc (continuous_iff_continuousAt.2 fun y => ?_)⟩ <;> obtain ⟨b, b1, b2⟩ := h.le y
  · exact b1.mono' (h.meas y) (ae_orth.mono b2.self_of_nhds)
  · exact continuousAt_of_dominated (.of_forall fun y => (h.meas y).norm) (b2.mono fun _ k => ae_orth.mono (by simpa using k)) b1
      (ae_orth.mono fun t k => (h.cont t k).norm.continuousAt)
end Dom

variable (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) {U : X → Submodule k (J → k)} {H : Y → X → Matrix J J ℂ}
  (cH : ∀ x, Continuous (H · x)) (hH : ∀ x y, IsForm σ (U x) (H y x)) (hU : iInf U = ⊥) (hϕ : IsThetaAdmissible 1 (Set.range U) ϕ)
include hk hσ cH hH hU hϕ

theorem theta_near (R : MvPolynomial (J ⊕ J) ℂ) (y₀ : Y) :
    letI f (y t) (l : J → k) := ϕ l * R.eval (Sum.elim (σ ∘ l) (star (σ ∘ l))) * Complex.exp (-herm (mix t (H y)) (σ ∘ l) (σ ∘ l))
    (∀ t, (∀ x, 0 < t x) → ∃ b, Summable b ∧ ∀ᶠ y in 𝓝 y₀, ∀ l, ‖f y t l‖ ≤ b l) ∧
      ∃ C ≥ 0, ∃ ε > 0, ∀ᶠ y in 𝓝 y₀, ∀ t, (∀ x, 0 < t x) → ‖∑' l, f y t l‖ ≤ C * ∏ x, Real.exp (-ε * t x) := by
  choose n B hB ev using fun x => exists_cone (cH x) (hH x) y₀
  have su : Surjective (Sigma.fst : (Σ x, Fin (n x + 1)) → X) := fun x => ⟨⟨x, 0⟩, rfl⟩
  obtain ⟨C, ε, e0, h⟩ := Th.theta hk hσ (fun i : Σ x, Fin (n x + 1) => hB i.1 i.2) ((su.iInf_comp U).trans hU) (by rwa [← su.range_comp] at hϕ) R 0
  have ev : ∀ᶠ y in 𝓝 y₀, ∀ t : X → ℝ, (∀ x, 0 < t x) → ∃ a : (Σ x, Fin (n x + 1)) → ℝ, (∀ i, t i.1 ≤ a i) ∧ mix t (H y) = mix a fun i => B i.1 i.2 := by
    filter_upwards [eventually_all.2 ev] with y h t ht
    choose a a1 a2 using h
    exact ⟨fun i => t i.1 * a i.1 i.2, fun i => le_mul_of_one_le_right (ht _).le (a1 _ _), by simp only [mix_eq, a2, Fintype.sum_sigma, Finset.smul_sum, smul_smul]⟩
  refine ⟨fun t ht => ?_, |C|, abs_nonneg C, ε, e0, ev.mono fun y hy t ht => ?_⟩
  · obtain ⟨_, s, -⟩ := h (t ·.1) fun _ => ht _
    refine ⟨_, s.summable.norm, ev.mono fun y hy l => ?_⟩
    obtain ⟨a, a1, a2⟩ := hy t ht
    simp only [norm_mul, a2, Complex.norm_exp, herm_mix, herm_sum, Complex.neg_re, Complex.re_sum, Complex.re_ofReal_mul]
    gcongr with i
    exacts [(herm_nonneg (hB _ _).pos _).1, a1 i]
  obtain ⟨a, a1, a2⟩ := hy t ht
  have a0 (i) := (ht _).trans_le (a1 i)
  obtain ⟨_, s, le⟩ := h a a0
  simp only [a2]
  rw [mix, s.tsum_eq, ← Real.exp_sum, ← Finset.mul_sum]
  refine le.trans ?_
  rw [pow_zero, mul_one, neg_mul, neg_mul, Fintype.sum_sigma]
  gcongr with x
  exacts [le_abs_self C, (a1 ⟨x, 0⟩).trans (Finset.single_le_sum (fun i _ => (a0 ⟨x, i⟩).le) (Finset.mem_univ 0))]

theorem IsContinuousCoeffPolynomial.dom {F : Y → (X → ℝ) → (J → ℂ) → ℂ} (h : IsContinuousCoeffPolynomial F) : Dom fun y t l => ϕ l * F y t (σ ∘ l) * Complex.exp (-herm (mix t (H y)) (σ ∘ l) (σ ∘ l)) := by
  induction h with
  | add _ _ a b => simpa only [add_mul, mul_add] using a.add b
  | @mon R n a ca =>
  have h := theta_near hk hσ cH hH hU hϕ R
  simp only [← mul_assoc (ϕ _), mul_right_comm _ (a _ * _)]
  refine ⟨fun l => by unfold herm mix; fun_prop, fun y t ht => .mul_right _ ?_, fun t ht => ?_, fun y₀ => ?_⟩
  · obtain ⟨b, b1, b2⟩ := (h y).1 t ht
    exact b1.of_norm_bounded b2.self_of_nhds
  · simp only [tsum_mul_right]
    refine .fun_mul (continuous_iff_continuousAt.2 fun y => ?_) (by fun_prop)
    obtain ⟨b, b1, b2⟩ := (h y).1 t ht
    exact tendsto_tsum_of_dominated_convergence b1 (fun l => Continuous.tendsto (by unfold herm mix; fun_prop) y) b2
  obtain ⟨C, C0, ε, e0, h⟩ := (h y₀).2
  choose D hD using pow_le_exp e0
  refine ⟨_, (Integrable.fintype_prod fun i => (exp_neg_integrableOn_Ioi 0 (half_pos e0)).const_mul (D (n i))).const_mul (C * (‖a y₀‖ + 1)), ?_⟩
  filter_upwards [h, (ca.norm.tendsto y₀).eventually_le_const (lt_add_one _)] with y h1 h2 t ht
  rw [tsum_mul_right]
  refine (norm_mul_le_of_le (h1 t ht) (norm_mul_le_of_le h2 le_rfl)).trans ?_
  rw [mul_mul_mul_comm, norm_prod, ← Finset.prod_mul_distrib]
  gcongr _ * ∏ i, ?_ with i
  rw [mul_comm, norm_pow, Complex.norm_real]; exact hD _ _ (ht i)

end ArtinAllFields.EF.Op.StraightCycle
