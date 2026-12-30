import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.Minors
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.LabelProducts
noncomputable section
namespace GaussianCohomology.Spin.Cocycle
open Set Function Filter Topology MeasureTheory Submodule
open scoped RealInnerProductSpace
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {K : Set X} (k : IsCompact K) (π : X → Y) (c : Continuous π := by fun_prop) :
    ∃ s : Y → X, Measurable s ∧ ∀ x ∈ K, s (π x) ∈ K ∧ π (s (π x)) = π x := by
  obtain rfl | n := K.eq_empty_or_nonempty; · exact ⟨fun _ => Classical.arbitrary X, by simp⟩
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have := n.to_subtype; have := isCompact_iff_compactSpace.1 k; have := isCompact_iff_compactSpace.1 isCompact_cantorSet
  obtain ⟨φ, d, rfl⟩ : ∃ φ : cantorSet → X, Continuous φ ∧ range φ = K :=
    let ⟨f, d, o⟩ := exists_nat_bool_continuous_surjective_of_compact K
    ⟨_, continuous_subtype_val.comp (d.comp cantorSetHomeomorphNatToBool.continuous), by simp [(o.comp cantorSetHomeomorphNatToBool.surjective).range_comp]⟩
  have c := c.comp d
  have (y : Y) : ∃ t : cantorSet, (y ∈ range (π ∘ φ) → IsLeast {t | π (φ t) = y} t) ∧ (y ∉ range (π ∘ φ) → t = ⟨0, zero_mem_cantorSet⟩) := by
    by_cases m : y ∈ range (π ∘ φ)
    · exact ((isClosed_eq c (continuous_const (y := y))).isCompact.exists_isLeast m).imp fun _ h => ⟨fun _ => h, absurd m⟩
    · exact ⟨_, fun h => (m h).elim, fun _ => rfl⟩
  choose t h k using this
  refine ⟨φ ∘ t, d.measurable.comp (Measurable.subtype_mk (h := fun y => (t y).2) <| measurable_of_Iic fun r => ?_),
    forall_mem_range.2 fun x => ⟨⟨_, rfl⟩, (h _ ⟨x, rfl⟩).1⟩⟩
  convert ((isClosed_le continuous_subtype_val (continuous_const (y := r))).isCompact.image c).measurableSet.union
    ((isCompact_range c).measurableSet.compl.inter (.const (0 ≤ r))) using 1
  refine Set.ext fun y => ⟨fun l => ?_, ?_⟩
  · by_cases m : y ∈ range (π ∘ φ)
    exacts [.inl ⟨_, l, (h y m).1⟩, .inr ⟨m, by simpa [k y m] using l⟩]
  · rintro (⟨u, l, e⟩ | ⟨m, l⟩)
    exacts [le_trans (α := ℝ) ((h y ⟨_, e⟩).2 e) l, by simpa [k y m]]

open Classical in
def off (w : ι → E) (p : ι × ι) : ℝ := if p.1 = p.2 then 0 else ⟪w p.1, w p.2⟫

@[fun_prop] theorem continuous_off (p : ι × ι) : Continuous fun w : ι → E => off w p := by unfold off; split_ifs <;> fun_prop

variable [FiniteDimensional ℝ E]

variable (E) in
def Orth : Type := unitary (E →L[ℝ] E)
deriving Group, TopologicalSpace, MeasurableSpace

instance : MulAction (Orth E) E := inferInstanceAs (MulAction (unitary (E →L[ℝ] E)) E)

private theorem cGroup : GaussianFoundations.Laurent.CGroup (unitary (E →L[ℝ] E)) where
  compact := isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset isClosed_unitary fun g h =>
    mem_closedBall_zero_iff.2 (g.opNorm_le_bound zero_le_one fun x => by simp [g.norm_map_of_mem_unitary h])
  second := inferInstanceAs (SecondCountableTopology (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)))
  borel := Subtype.borelSpace _

instance : GaussianFoundations.Laurent.CGroup (Orth E) := cGroup

theorem inner_orth (A : Orth E) (x y : E) : ⟪A • x, A • y⟫ = ⟪x, y⟫ := A.1.inner_map_map_of_mem_unitary A.2 x y

theorem inner_orth_left (A : Orth E) (x y : E) : ⟪A • x, y⟫ = ⟪x, A⁻¹ • y⟫ := by rw [← inner_orth A x, smul_inv_smul]

instance : ContinuousSMul (Orth E) E := ⟨show Continuous fun p : Orth E × E => p.1.1 p.2 by fun_prop⟩

theorem Spans.smul {w : ℕ → E} (s : Spans w) (A : Orth E) : Spans (A • w) :=
  fun _ _ h => smul_left_cancel A⁻¹ (s _ _ (by simpa only [Pi.smul_apply, inner_orth_left] using h))

theorem Spans.exists_orth {w w' : ℕ → E} (s : Spans w) (e : off w' = off w) : ∃ A : Orth E, w' = A • w := by
  let T N := span ℝ ((fun j => (w j, w' j)) '' Ici N)
  obtain ⟨N, st⟩ := IsArtinian.monotone_stabilizes (R := ℝ) (M := E × E) ⟨T, fun _ _ l => span_mono (image_mono (Ici_subset_Ici.2 l))⟩
  have perp {N x x'} (h : ∀ j ≥ N, ⟪w' j, x'⟫ = ⟪w j, x⟫) {z} (m : z ∈ T N) : ⟪x', z.2⟫ = ⟪x, z.1⟫ := by
    induction m using span_induction with
    | mem _ m => obtain ⟨j, l, rfl⟩ := m; simpa [real_inner_comm] using h j l
    | _ => simp [inner_add_right, inner_smul_right, *]
  have k i {z} (m : z ∈ T N) : ⟪w' i, z.2⟫ = ⟪w i, z.1⟫ :=
    perp (N := N + i + 1) (fun j l => by simpa [off, show j ≠ i by omega] using congr($e (j, i))) ((show T N = T (N + i + 1) from st _ (by omega)) ▸ m)
  obtain ⟨r, h⟩ := (LinearMap.fst ℝ E E ∘ₗ (T N).subtype).exists_rightInverse_of_surjective <| orthogonal_eq_bot_iff.1 <| eq_bot_iff.2 fun x m =>
    s x 0 (eventually_atTop.2 ⟨N, fun j l => by simpa using m (w j) ⟨⟨_, subset_span ⟨j, l, rfl⟩⟩, rfl⟩⟩)
  replace h x : (r x).1.1 = x := congr($h x)
  let A := ((LinearMap.snd ℝ E E ∘ₗ (T N).subtype ∘ₗ r).isometryOfInner fun x y => by
    simpa [h] using perp (fun j _ => k j (r x).2) (r y).2).toLinearIsometryEquiv rfl
  refine ⟨Unitary.linearIsometryEquiv.symm A, funext fun i => ext_inner_right ℝ (A.surjective.forall.2 fun y => ?_)⟩
  exact (k i (r y).2).trans (by rw [h]; exact (A.inner_map_map ..).symm)

def Ample (M : ℝ) (w : ℕ → E) : Prop := Spans w ∧ ∀ j, ‖w j‖ ≤ M

theorem compact_ball (M : ℝ) : IsCompact {w : ι → E | ∀ j, ‖w j‖ ≤ M} := by
  simpa using isCompact_pi_infinite fun _ : ι => isCompact_closedBall (0 : E) M

variable [MeasurableSpace E] [BorelSpace E]

@[fun_prop] theorem measurable_off (p : ι × ι) : Measurable fun w : ι → E => off w p := by unfold off; split_ifs <;> fun_prop

variable (E) in
theorem exists_bases (M : ℝ) : ∃ (σ : (ℕ × ℕ → ℝ) → E) (c : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) → Orth E) (A : (ℕ → E) → Orth E),
    Measurable σ ∧ Measurable c ∧ (∀ w, Ample M w → σ (off w) = A w • w 0) ∧
    ∀ w w', Ample M w → Ample M w' → c (off w, off w', fun p => ⟪w p.1, w' p.2⟫) = A w * (A w')⁻¹ := by
  have K := compact_ball (ι := ℕ) (E := E) M
  obtain ⟨s, _, h⟩ := exists_section K fun w p => off w p
  obtain ⟨t, _, k⟩ := exists_section (K.prod (K.prod (isCompact_univ (X := Orth E)))) fun x => (x.1, x.2.1, fun p : ℕ × ℕ => ⟪x.1 p.1, x.2.2 • x.2.1 p.2⟫)
  choose! A e using fun w (a : Ample M w) => a.1.exists_orth (h w a.2).2
  refine ⟨(s · 0), fun x => (t (s x.1, s x.2.1, x.2.2)).2.2, A, by fun_prop, by fun_prop, fun w a => congr($(e w a) 0), fun w w' a a' => ?_⟩
  have k := (k (s (off w), s (off w'), A w * (A w')⁻¹) ⟨(h w a.2).1, (h w' a'.2).1, trivial⟩).2
  simp only [e w a, e w' a', Pi.smul_apply, mul_smul, inv_smul_smul, inner_orth] at k ⊢
  generalize t _ = z at k
  obtain ⟨_, _, U⟩ := z
  obtain ⟨rfl, rfl, k⟩ := by simpa only [Prod.mk.injEq] using k
  have fix j : ((A w)⁻¹ * (U * A w')) • w' j = w' j := a.1 _ _ (.of_forall fun i => by simpa only [inner_orth_left, mul_smul, Pi.smul_apply] using congr($k (i, j)))
  have : (A w)⁻¹ * (U * A w') = 1 := Subtype.ext <| ContinuousLinearMap.ext fun x => a'.1 _ _ <| .of_forall fun j =>
    (congrArg (⟪·, _⟫) (fix j)).symm.trans (inner_orth ..)
  exact eq_mul_inv_of_mul_eq (inv_mul_eq_one.1 this).symm

end GaussianCohomology.Spin.Cocycle
