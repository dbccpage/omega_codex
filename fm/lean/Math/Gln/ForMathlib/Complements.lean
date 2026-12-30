module

public import Mathlib
public import Gln.ForMathlib.AbsolutelyContinuousLemmas
public import Gln.ForMathlib.BasicLemmas
public import Gln.ForMathlib.CircleLemmas
public import Gln.ForMathlib.DiracLemmas

@[expose] public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

if_missing CategoryTheory.Limits.Sigma.ι_comp_desc =>
  alias CategoryTheory.Limits.Sigma.ι_comp_desc := CategoryTheory.Limits.Sigma.ι_desc
if_missing CategoryTheory.Limits.Sigma.ι_comp_desc_assoc =>
  alias CategoryTheory.Limits.Sigma.ι_comp_desc_assoc := CategoryTheory.Limits.Sigma.ι_desc_assoc
if_missing ContinuousLinearMap.lipschitzWith =>
  alias ContinuousLinearMap.lipschitzWith := ContinuousLinearMap.lipschitz
if_missing Finsupp.mapDomain_apply_of_injective =>
  alias Finsupp.mapDomain_apply_of_injective := Finsupp.mapDomain_apply
if_missing Ideal.eq_bot_of_under_eq_bot =>
  alias Ideal.eq_bot_of_under_eq_bot := Ideal.eq_bot_of_comap_eq_bot
if_missing Isometry.lipschitzWith => alias Isometry.lipschitzWith := Isometry.lipschitz
if_missing MvPolynomial.monomial_mul_monomial =>
  alias MvPolynomial.monomial_mul_monomial := MvPolynomial.monomial_mul
if_missing StrictMono.range_inj_of_wellFoundedLT =>
  alias StrictMono.range_inj_of_wellFoundedLT := StrictMono.range_inj
if_missing TensorProduct.inductionOn =>
  @[elab_as_elim] protected theorem TensorProduct.inductionOn {R M N : Type*} [CommSemiring R]
      [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
      {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
      (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
      (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
    TensorProduct.induction_on z (TensorProduct.zero_tmul (R := R) M (0 : N) ▸ tmul 0 0) tmul add
if_missing birkhoffSum_succ_apply => alias birkhoffSum_succ_apply := birkhoffSum_succ
if_missing birkhoffSum_succ_apply' => alias birkhoffSum_succ_apply' := birkhoffSum_succ'
if_missing Matrix.instMeasurableSpace =>
  instance Matrix.instMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
      MeasurableSpace (Matrix m n α) :=
    inferInstanceAs (MeasurableSpace (m → n → α))
if_missing Matrix.instBorelSpaceOfCountableOfSecondCountableTopology =>
  instance Matrix.instBorelSpaceOfCountableOfSecondCountableTopology (m n α : Type*)
      [MeasurableSpace α] [Countable m] [Countable n] [TopologicalSpace α]
      [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
    inferInstanceAs (BorelSpace (m → n → α))
if_missing OrderEmbedding.range_inj_of_wellFoundedLT =>
  alias OrderEmbedding.range_inj_of_wellFoundedLT := OrderEmbedding.range_inj
if_missing List.sum_le_length_nsmul => alias List.sum_le_length_nsmul := List.sum_le_card_nsmul
if_missing List.length_nsmul_le_sum => alias List.length_nsmul_le_sum := List.card_nsmul_le_sum
if_missing Finset.sum_le_sum_of_subset_of_nonpos =>
  alias Finset.sum_le_sum_of_subset_of_nonpos := Finset.sum_le_sum_of_subset_of_nonpos'
if_missing Filter.eventuallyEmptyOrUniv_iff' =>
  alias Filter.eventuallyEmptyOrUniv_iff' := Filter.eventuallyConst_set'

section
open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction
variable {α δ : Type*} {X : δ → Type*} {m : MeasurableSpace α} {μ : Measure α}
  {mX : ∀ a, MeasurableSpace (X a)}

if_missing Measurable.of_eval =>
  theorem Measurable.of_eval {f : α → ∀ a, X a} (hf : ∀ a, Measurable fun c => f c a) :
      Measurable f :=
    measurable_pi_iff.mpr hf
if_missing AEMeasurable.of_eval =>
  theorem AEMeasurable.of_eval [Countable δ] {f : α → ∀ a, X a}
      (hf : ∀ a, AEMeasurable (fun c => f c a) μ) : AEMeasurable f μ :=
    aemeasurable_pi_iff.mpr hf
if_missing ProbabilityTheory.HasLaw.integrable_comp =>
  theorem ProbabilityTheory.HasLaw.integrable_comp {β ε : Type*} {mβ : MeasurableSpace β}
      [TopologicalSpace ε] [ContinuousENorm ε] {Y : α → β} {ν : Measure β} (hY : HasLaw Y ν μ)
      {f : β → ε} (hf : Integrable f ν) : Integrable (f ∘ Y) μ :=
    (hY.map_eq ▸ hf).comp_aemeasurable hY.aemeasurable

section
variable {β ε : Type*} {mβ : MeasurableSpace β} {Y : α → β} {ν : Measure β}

if_missing ProbabilityTheory.hasLaw_map =>
  theorem ProbabilityTheory.hasLaw_map {X : α → β} {P : Measure α} (hX : AEMeasurable X P) :
      HasLaw X (P.map X) P := ⟨hX, rfl⟩
if_missing ProbabilityTheory.HasLaw.fun_id =>
  protected theorem ProbabilityTheory.HasLaw.fun_id : HasLaw (fun x => x) μ μ := .id
if_missing ProbabilityTheory.HasLaw.integrable_fun_comp =>
  theorem ProbabilityTheory.HasLaw.integrable_fun_comp [TopologicalSpace ε] [ContinuousENorm ε]
      (hY : HasLaw Y ν μ) {f : β → ε} (hf : Integrable f ν) : Integrable (fun x => f (Y x)) μ :=
    hY.integrable_comp hf
if_missing ProbabilityTheory.HasLaw.integrable =>
  theorem ProbabilityTheory.HasLaw.integrable [TopologicalSpace β] [ContinuousENorm β]
      (hY : HasLaw Y ν μ) (h : Integrable id ν) : Integrable Y μ :=
    hY.integrable_comp h
if_missing ProbabilityTheory.HasLaw.memLp_comp =>
  theorem ProbabilityTheory.HasLaw.memLp_comp [TopologicalSpace ε] [ContinuousENorm ε]
      (hY : HasLaw Y ν μ) {f : β → ε} {p : ENNReal} (hf : MemLp f p ν) : MemLp (f ∘ Y) p μ :=
    (hY.map_eq ▸ hf).comp_of_map hY.aemeasurable
if_missing ProbabilityTheory.HasLaw.memLp =>
  theorem ProbabilityTheory.HasLaw.memLp [TopologicalSpace β] [ContinuousENorm β]
      (hY : HasLaw Y ν μ) {p : ENNReal} (h : MemLp id p ν) : MemLp Y p μ :=
    hY.memLp_comp h

end

variable {ι E Ω' : Type*} {mE : MeasurableSpace E} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {Z : Ω' → E}

if_missing MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto =>
  theorem MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto {Ω : ι → Type*}
      {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
      [∀ i, IsProbabilityMeasure (P i)] {Y : (i : ι) → Ω i → E} {l : Filter ι} [TopologicalSpace E]
      (𝕜 : Type*) [RCLike 𝕜] [OpensMeasurableSpace E]
      (hY : ∀ i, AEMeasurable (Y i) (P i)) (hZ : AEMeasurable Z P') :
      TendstoInDistribution Y l Z P P' ↔
        ∀ f : E →ᵇ 𝕜, Tendsto (fun i => ∫ ω, f (Y i ω) ∂(P i)) l (𝓝 (∫ ω, f (Z ω) ∂P')) :=
    have h (i) (f : E →ᵇ 𝕜) : ∫ x, f x ∂(P i).map (Y i) = ∫ ω, f (Y i ω) ∂(P i) :=
      integral_map (hY i) f.continuous.aestronglyMeasurable
    have h' (f : E →ᵇ 𝕜) : 𝓝 (∫ x, f x ∂P'.map Z) = 𝓝 (∫ ω, f (Z ω) ∂P') :=
      congrArg 𝓝 (integral_map hZ f.continuous.aestronglyMeasurable)
    have key := @ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto E _ _ _ ι 𝕜 _ l
    ⟨fun H f => ((key.mp H.tendsto f).congr (h · f)).mono_right (h' f).le,
      fun H => ⟨hY, hZ, key.mpr fun f => ((H f).congr fun i => (h i f).symm).mono_right (h' f).ge⟩⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → Ω n → E}

if_missing MeasureTheory.TendstoInDistribution.of_tendsto_charFun =>
  theorem MeasureTheory.TendstoInDistribution.of_tendsto_charFun
      (hY : ∀ n, AEMeasurable (Y n) (P n)) (hZ : AEMeasurable Z P')
      (h : ∀ t, Tendsto (fun n => charFun ((P n).map (Y n)) t) atTop (𝓝 (charFun (P'.map Z) t))) :
      TendstoInDistribution Y atTop Z P P' :=
    ⟨hY, hZ, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr h⟩
if_missing MeasureTheory.TendstoInDistribution.tendsto_charFun =>
  theorem MeasureTheory.TendstoInDistribution.tendsto_charFun
      (h : TendstoInDistribution Y atTop Z P P') (t : E) :
      Tendsto (fun n => charFun ((P n).map (Y n)) t) atTop (𝓝 (charFun (P'.map Z) t)) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h.tendsto t
if_missing MeasureTheory.tendstoInDistribution_iff_tendsto_charFun =>
  theorem MeasureTheory.tendstoInDistribution_iff_tendsto_charFun
      (hY : ∀ n, AEMeasurable (Y n) (P n)) (hZ : AEMeasurable Z P') :
      TendstoInDistribution Y atTop Z P P' ↔
        ∀ t, Tendsto (fun n => charFun ((P n).map (Y n)) t) atTop (𝓝 (charFun (P'.map Z) t)) :=
    ⟨TendstoInDistribution.tendsto_charFun, .of_tendsto_charFun hY hZ⟩

private theorem charFun_map_inner {V : α → E} (hV : AEMeasurable V μ) (t : E) :
    charFun (μ.map fun x => inner ℝ (V x) t) 1 = charFun (μ.map V) t := by
  rw [charFun_apply, charFun_apply, integral_map hV (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp

if_missing tendstoInDistribution_iff_tendstoInDistribution_inner =>
  theorem tendstoInDistribution_iff_tendstoInDistribution_inner [IsProbabilityMeasure μ]
      {V : ℕ → α → E} (hZ : AEMeasurable Z P') (hV : ∀ n, AEMeasurable (V n) μ) :
      TendstoInDistribution V atTop Z (fun _ => μ) P' ↔
        ∀ t, TendstoInDistribution (fun n x => inner ℝ (V n x) t) atTop (fun x => inner ℝ (Z x) t)
          (fun _ => μ) P' :=
    ⟨fun h _ => h.continuous_comp (continuous_id.inner continuous_const),
      fun h => .of_tendsto_charFun hV hZ fun t => charFun_map_inner hZ t ▸
        ((h t).tendsto_charFun 1).congr fun n => charFun_map_inner (hV n) t⟩

end
