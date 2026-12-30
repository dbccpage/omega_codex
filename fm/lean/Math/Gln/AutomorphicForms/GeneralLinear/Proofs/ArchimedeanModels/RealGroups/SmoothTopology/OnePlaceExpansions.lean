import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.ProductExpansions

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Asymptotics
open scoped Classical ComplexConjugate ENNReal Topology ContDiff BoundedContinuousFunction Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothnessCriterion₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) {n : ℕ}

def EntryAtPlace (i : ι) (a b : Fin n) : Matrix (Fin n) (Fin n) (EE k) →L[ℝ] 𝕜 :=
  AddMonoidHom.toRealLinearMap (AddMonoidHom.mk' (fun Y : Matrix (Fin n) (Fin n) (EE k) => A.E (Y a b) i) fun Y Y' => by simp)
    ((continuous_apply i).comp (A.cont.comp (continuous_id.matrix_elem a b)))

theorem Mc_apply (i : ι) (a b : Fin n) (Y : Matrix (Fin n) (Fin n) (EE k)) : EntryAtPlace A i a b Y = A.E (Y a b) i := rfl

def RealCoordinateAtPlace (q : ι × Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) (EE k) →L[ℝ] ℝ :=
  (if q.2.2.2 then (RCLike.imCLM : 𝕜 →L[ℝ] ℝ) else RCLike.reCLM).comp (EntryAtPlace A q.1 q.2.1 q.2.2.1)

theorem placeComponent_sub_one_apply₂ (i : ι) (x : GL (Fin n) (EE k)) (a b : Fin n) : ((A.gI i x).val - 1) a b = EntryAtPlace A i a b (x.val - 1) := by
  rw [Mc_apply]
  simp only [UniformInfinitePlaces.gI, Matrix.sub_apply, Matrix.one_apply, map_sub, Pi.sub_apply]
  congr 1
  split_ifs <;> simp

theorem norm_rightTranslate_le_norm (y : G k n) (w : AdelicBoundedContinuous k n) : ‖RightTranslationOperator₂ y w‖ ≤ ‖w‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g => w.norm_coe_le_norm _

theorem t0 : Tendsto (fun x : GL (Fin n) (EE k) => ‖x.val - 1‖) (𝓝 1) (𝓝 0) := by
  have : Continuous fun x : GL (Fin n) (EE k) => ‖x.val - 1‖ := (Units.continuous_val.sub continuous_const).norm
  simpa using this.tendsto 1

theorem Mc_O (i : ι) (a b : Fin n) : (fun x : GL (Fin n) (EE k) => EntryAtPlace A i a b (x.val - 1)) =O[𝓝 1] fun x => ‖x.val - 1‖ :=
  ((EntryAtPlace A i a b).isBigO_comp _ _).norm_right

theorem re_O (i : ι) (a b : Fin n) : (fun x : GL (Fin n) (EE k) => ((RCLike.re (EntryAtPlace A i a b (x.val - 1)) : ℝ) : ℂ)) =O[𝓝 1] fun x => ‖x.val - 1‖ :=
  (isBigO_of_le _ fun x => by rw [norm_real, Real.norm_eq_abs]; exact RCLike.abs_re_le_norm _).trans (Mc_O A i a b)

theorem im_O (i : ι) (a b : Fin n) : (fun x : GL (Fin n) (EE k) => ((RCLike.im (EntryAtPlace A i a b (x.val - 1)) : ℝ) : ℂ)) =O[𝓝 1] fun x => ‖x.val - 1‖ :=
  (isBigO_of_le _ fun x => by rw [norm_real, Real.norm_eq_abs]; exact RCLike.abs_im_le_norm _).trans (Mc_O A i a b)

theorem isBigO_smul_const {α B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {l : Filter α} {c : α → ℂ} {τ : α → ℝ} (h : c =O[l] τ) (w : B) :
    (fun x => c x • w) =O[l] τ := by
  refine IsBigO.of_norm_left ?_
  simp_rw [norm_smul, mul_comm]
  exact h.norm_left.const_mul_left _

theorem sq_O : (fun x : GL (Fin n) (EE k) => ‖x.val - 1‖ ^ 2) =O[𝓝 1] fun x => ‖x.val - 1‖ := by
  refine IsBigO.of_bound 1 ((t0.eventually_le_const one_pos).mono fun x hx => ?_)
  rw [norm_pow, norm_norm, one_mul, sq]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

variable {J : Type} (F : J → AdelicBoundedContinuous k n) (d : J → ι → Fin n × Fin n × Bool → J)

def ee (j : J) (i : ι) (x : GL (Fin n) (EE k)) : AdelicBoundedContinuous k n :=
  ∑ a, ∑ b, (((RCLike.re (EntryAtPlace A i a b (x.val - 1)) : ℝ) : ℂ) • F (d j i (a, b, false)) + ((RCLike.im (EntryAtPlace A i a b (x.val - 1)) : ℝ) : ℂ) • F (d j i (a, b, true)))

theorem ee_isBigO_norm_sub_one (j : J) (i : ι) : (ee A F d j i) =O[𝓝 1] fun x => ‖x.val - 1‖ :=
  IsBigO.fun_sum fun a _ => IsBigO.fun_sum fun b _ => (isBigO_smul_const (re_O A i a b) _).add (isBigO_smul_const (im_O A i a b) _)

variable (hyp : ∀ j i, ∃ C δ : ℝ, 0 < δ ∧ ∀ y : GL (Fin n) 𝕜, (∀ a b, ‖(y.val - 1) a b‖ ≤ δ) →
    ‖RepresentationAtInfinitePlace A i y (F j) - F j - ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℂ) • F (d j i (a, b, false)) + (RCLike.im ((y.val - 1) a b) : ℂ) • F (d j i (a, b, true)))‖ ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2)

include hyp in
theorem H1 (j : J) (i : ι) : (fun x : GL (Fin n) (EE k) => RepresentationAtInfinitePlace A i (A.gI i x) (F j) - F j - ee A F d j i x) =O[𝓝 1] fun x => ‖x.val - 1‖ ^ 2 := by
  obtain ⟨C, δ, δ0, h⟩ := hyp j i
  have s_O : (fun x : GL (Fin n) (EE k) => ∑ a, ∑ b, ‖EntryAtPlace A i a b (x.val - 1)‖) =O[𝓝 1] fun x => ‖x.val - 1‖ :=
    IsBigO.fun_sum fun a _ => IsBigO.fun_sum fun b _ => (Mc_O A i a b).norm_left
  refine IsBigO.trans (IsBigO.of_bound C ?_) (s_O.pow 2)
  have ev : ∀ᶠ x : GL (Fin n) (EE k) in 𝓝 1, ∀ a b, ‖EntryAtPlace A i a b (x.val - 1)‖ ≤ δ := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have : Continuous fun x : GL (Fin n) (EE k) => ‖EntryAtPlace A i a b (x.val - 1)‖ :=
      ((EntryAtPlace A i a b).continuous.comp (Units.continuous_val.sub continuous_const)).norm
    have t := this.tendsto 1
    simp only [Units.val_one, sub_self, map_zero, norm_zero] at t
    exact t.eventually_le_const δ0
  refine ev.mono fun x hx => ?_
  have := h (A.gI i x) fun a b => by rw [placeComponent_sub_one_apply₂]; exact hx a b
  simp only [placeComponent_sub_one_apply₂] at this
  rw [Real.norm_of_nonneg (by positivity)]
  exact this

include hyp in
theorem H2 (j : J) (i : ι) : (fun x : GL (Fin n) (EE k) => RepresentationAtInfinitePlace A i (A.gI i x) (F j) - F j) =O[𝓝 1] fun x => ‖x.val - 1‖ :=
  (((H1 A F d hyp j i).trans sq_O).add (ee_isBigO_norm_sub_one A F d j i)).congr_left fun x => by abel

include hyp in
theorem H3 (j : J) (i i' : ι) : (fun x : GL (Fin n) (EE k) => RepresentationAtInfinitePlace A i (A.gI i x) (ee A F d j i' x) - ee A F d j i' x) =O[𝓝 1] fun x => ‖x.val - 1‖ ^ 2 := by
  have : ∀ x : GL (Fin n) (EE k), ∑ a, ∑ b, (((RCLike.re (EntryAtPlace A i' a b (x.val - 1)) : ℝ) : ℂ) • (RepresentationAtInfinitePlace A i (A.gI i x) (F (d j i' (a, b, false))) - F (d j i' (a, b, false))) +
      ((RCLike.im (EntryAtPlace A i' a b (x.val - 1)) : ℝ) : ℂ) • (RepresentationAtInfinitePlace A i (A.gI i x) (F (d j i' (a, b, true))) - F (d j i' (a, b, true)))) =
      RepresentationAtInfinitePlace A i (A.gI i x) (ee A F d j i' x) - ee A F d j i' x := fun x => by
    simp only [ee, map_sum, map_add, map_smul, ← Finset.sum_sub_distrib, smul_sub]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by abel
  refine IsBigO.congr_left ?_ this
  refine IsBigO.fun_sum fun a _ => IsBigO.fun_sum fun b _ => ?_
  have e : (fun x : GL (Fin n) (EE k) => ‖x.val - 1‖ ^ 2) = fun x => ‖x.val - 1‖ • ‖x.val - 1‖ := funext fun x => by rw [sq, smul_eq_mul]
  rw [e]
  exact ((re_O A i' a b).smul (H2 A F d hyp _ i)).add ((im_O A i' a b).smul (H2 A F d hyp _ i))

end GeneralLinearForms.Proofs₂.SmoothnessCriterion₂
