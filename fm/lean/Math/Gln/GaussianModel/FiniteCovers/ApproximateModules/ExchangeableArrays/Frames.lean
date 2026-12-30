import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.FiniteRankKernel
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.MeasurableSelection

noncomputable section
namespace FiniteCoverTheory.ApproximateModules.Arrays
open Set Function MeasureTheory Filter Metric TopologicalSpace Submodule
open scoped RealInnerProductSpace

variable {μ : Measure Arr} {r : ℕ} {P : Arr → ℕ → ℕ → ℝ} {f a b : ℕ → ℕ}

def Rot (r : ℕ) : Type := unitary (Vec r →L[ℝ] Vec r)
deriving Group, TopologicalSpace, MetrizableSpace, SecondCountableTopology, MeasurableSpace

instance : MulAction (Rot r) (Vec r) := inferInstanceAs (MulAction (unitary (Vec r →L[ℝ] Vec r)) (Vec r))
local instance : ContinuousStar (Vec r →L[ℝ] Vec r) := ⟨ContinuousLinearMap.adjoint.continuous⟩
instance : IsTopologicalGroup (Rot r) := inferInstanceAs (IsTopologicalGroup (unitary (Vec r →L[ℝ] Vec r)))

@[simp] theorem Rot.inner_smul (g : Rot r) (x y : Vec r) : ⟪g • x, g • y⟫ = ⟪x, y⟫ := Unitary.inner_map_map g x y

instance : CompactSpace (Rot r) := isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : Vec r →L[ℝ] Vec r) 1).of_isClosed_subset isClosed_unitary fun g h =>
  mem_closedBall_zero_iff.2 (g.opNorm_le_bound zero_le_one fun x => by simp [g.norm_map_of_mem_unitary h])

instance : ContinuousSMul (Rot r) (Vec r) := ⟨show Continuous fun p : unitary (Vec r →L[ℝ] Vec r) × Vec r => p.1.1 p.2 by fun_prop⟩
instance : BorelSpace (Rot r) := Subtype.borelSpace (unitary (Vec r →L[ℝ] Vec r) : Set (Vec r →L[ℝ] Vec r))

theorem exists_choice {Y Z : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace Z] [MetrizableSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (z : Z) (R : Y → Z → Prop) (c : IsClosed {p : Y × Z | R p.1 p.2}) :
    ∃ f : Y → Z, Measurable f ∧ ∀ y z, R y z → R y (f y) := by
  let := metrizableSpaceMetric Z
  obtain ⟨f, m, h⟩ := GaussianFoundations.Motives.GaloisCurveConstruction.exists_selection (Γ := fun y => {z | R y z}) z (fun y => c.preimage (.prodMk_right y)) fun S k => by
    rw [← measurableSet_setOfPred]
    convert (isClosedMap_fst_of_compactSpace _ ((k.isClosed.preimage continuous_snd).inter c)).measurableSet; ext; simp
  exact ⟨f, m, fun y z k => (h y).resolve_right fun n => n.1 ⟨z, k⟩⟩

theorem exists_rot {x y : ℕ → Vec r} (s : span ℝ (range x) = ⊤) (e : gram y = gram x) : ∃ g : Rot r, g • x = y := by
  have d : Dense (span ℝ (range x) : Set (Vec r)) := by simp [s]
  rw [← Finsupp.range_linearCombination] at d
  have h i k : ⟪y i, y k⟫ = ⟪x i, x k⟫ := congr($e i k)
  have n c : ‖Finsupp.linearCombination ℝ y c‖ = ‖Finsupp.linearCombination ℝ x c‖ := by
    simp only [norm_eq_sqrt_real_inner, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner, inner_smul_left, inner_smul_right, h]
  obtain ⟨g, e⟩ : ∃ g : Vec r →ₗᵢ[ℝ] Vec r, ∀ i, g (x i) = y i :=
    ⟨_, fun i => by simpa only [Finsupp.linearCombination_single, one_smul] using LinearMap.extendOfIsometry_eq _ d n (.single i 1)⟩
  exact ⟨Unitary.linearIsometryEquiv.symm (g.toLinearIsometryEquiv rfl), funext e⟩

def ZeroOne (μ : Measure Arr) : Prop :=
  ∀ V, MeasurableSet V → (∀ f : ℕ → ℕ, Injective f → ∀ᵐ ω ∂μ, ω ∈ V → res f ω ∈ V) → μ V ≠ 0 → ∀ᵐ ω ∂μ, ω ∈ V

theorem IsKernel.exists_rank (k : IsKernel μ P) (z : ZeroOne μ) [NeZero μ] :
    ∃ (r : ℕ) (X : Arr → ℕ → Vec r), Measurable X ∧ ∀ᵐ ω ∂μ, gram (X ω) = P ω ∧ span ℝ (range (X ω)) = ⊤ := by
  obtain ⟨r, pos, least⟩ := wellFounded_lt.has_min {r | ¬∀ᵐ ω ∂μ, P ω ∉ gramMatrices r} <| not_forall.1 fun h =>
    let ⟨_, ⟨r, a⟩, b⟩ := (k.rank.and (ae_all_iff.2 h)).exists; b r a
  have full := z (P ⁻¹' gramMatrices r) (k.measurable (isClosed_gramMatrices r).measurableSet)
    (fun f i => (k.eq i).mono fun ω e ⟨x, b, h⟩ => ⟨x ∘ f, fun _ _ => b _ trivial, by rw [e, ← h]; rfl⟩) (mt measure_eq_zero_iff_ae_notMem.1 pos)
  let Z : Set (ℕ → Vec r) := univ.pi fun _ => closedBall 0 1
  have : CompactSpace Z := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_closedBall ..)
  obtain ⟨X, m, h⟩ := exists_choice (Z := Z) ⟨0, by simp [Z]⟩ (fun P x => gram x.1 = P) (isClosed_eq (by fun_prop) (by fun_prop))
  refine ⟨r, fun ω => X (P ω), (m.comp k.measurable).subtype_val, ?_⟩
  have low : ∀ᵐ ω ∂μ, ∀ n < r, P ω ∉ gramMatrices n := ae_all_iff.2 fun n => eventually_imp_distrib_left.2 fun l => by_contra (least n · l)
  filter_upwards [full, low] with ω ⟨x, b, e⟩ low
  replace e := h _ ⟨x, b⟩ e
  generalize X (P ω) = x at e
  refine ⟨e, by_contra fun n => low _ ((finrank_lt n).trans_eq (by simp)) ?_⟩
  exact mem_gramMatrices (fun i => ⟨x.1 i, subset_span ⟨i, rfl⟩⟩) (fun i k => congr($e i k)) fun i => by simpa [← e, gram] using x.2 i trivial

structure Frames (μ : Measure Arr) (r : ℕ) where
  X : Arr → ℕ → Vec r
  ρ : (ℕ → ℕ) → Arr → Rot r
  measurable_X : Measurable X
  measurable_ρ (f : ℕ → ℕ) : Measurable (ρ f)
  X_res {f : ℕ → ℕ} : Injective f → ∀ᵐ ω ∂μ, ∀ i, X (res f ω) i = ρ f ω • X ω (f i)
  ρ_res {f a : ℕ → ℕ} : Injective f → Injective a → ∀ᵐ ω ∂μ, ρ (f ∘ a) ω = ρ a (res f ω) * ρ f ω

theorem IsKernel.exists_frames (k : IsKernel μ P) (x : Exchangeable μ) (z : ZeroOne μ) [NeZero μ] :
    ∃ (r : ℕ) (Φ : Frames μ r), ∀ᵐ ω ∂μ, gram (Φ.X ω) = P ω := by
  obtain ⟨r, X, m, h⟩ := k.exists_rank z
  obtain ⟨ρ, n, sel⟩ := exists_choice (1 : Rot r) (fun (p : (ℕ → Vec r) × (ℕ → Vec r)) g => g • p.1 = p.2) (isClosed_eq (by fun_prop) (by fun_prop))
  have key {f : ℕ → ℕ} (i : Injective f) : ∀ᵐ ω ∂μ, span ℝ (range (X ω ∘ f)) = ⊤ ∧ ∀ i, X (res f ω) i = (ρ (X (res f ω), X ω ∘ f))⁻¹ • X ω (f i) := by
    filter_upwards [h, (x i).quasiMeasurePreserving.ae h, k.eq i] with ω a b c
    obtain ⟨g, e⟩ := exists_rot (y := X ω ∘ f) b.2 (by rw [b.1, c, ← a.1]; rfl)
    replace e := sel (X (res f ω), X ω ∘ f) g e
    generalize ρ _ = g at e ⊢
    dsimp only at e
    refine ⟨?_, fun i => eq_inv_smul_iff.2 (congrFun e i)⟩
    have := congr(Submodule.map (Unitary.linearIsometryEquiv g).toLinearEquiv.toLinearMap $(b.2))
    rw [map_span, ← range_comp, Submodule.map_top, LinearEquiv.range] at this
    rw [← e]; exact this
  refine ⟨r, ⟨X, fun f ω => (ρ (X (res f ω), X ω ∘ f))⁻¹, m, fun f => by simp only [comp_def]; fun_prop, fun i => (key i).mono fun _ h => h.2, fun i j => ?_⟩,
    h.mono fun _ h => h.1⟩
  filter_upwards [key i, key (i.comp j), (x i).quasiMeasurePreserving.ae (key j)] with ω a b c
  refine Subtype.ext (ContinuousLinearMap.coe_injective (LinearMap.ext_on_range b.1 fun i => ?_))
  exact (b.2 i).symm.trans ((c.2 i).trans (by rw [a.2]; rfl))

namespace Frames
variable (Φ : Frames μ r)
attribute [fun_prop] measurable_X measurable_ρ

def turn (a b : ℕ → ℕ) (ω : Arr) : Rot r := Φ.ρ a ω * (Φ.ρ b ω)⁻¹

def point (a : ℕ → ℕ) (i : ℕ) (ω : Arr) : Vec r := Φ.ρ a ω • Φ.X ω i

@[fun_prop] theorem measurable_turn (a b) : Measurable (Φ.turn a b) := by unfold turn; fun_prop
@[fun_prop] theorem measurable_point (a i) : Measurable (Φ.point a i) := (Φ.measurable_ρ a).smul Φ.measurable_X.eval

theorem turn_res (i : Injective f) (j : Injective a) (k : Injective b) : ∀ᵐ ω ∂μ, Φ.turn a b (res f ω) = Φ.turn (f ∘ a) (f ∘ b) ω := by
  filter_upwards [Φ.ρ_res i j, Φ.ρ_res i k] with ω x y; simp [turn, x, y, mul_assoc]

theorem point_res (i : Injective f) (j : Injective a) (n) : ∀ᵐ ω ∂μ, Φ.point a n (res f ω) = Φ.point (f ∘ a) (f n) ω := by
  filter_upwards [Φ.ρ_res i j, Φ.X_res i] with ω x y; simp only [point, x, y, mul_smul]

end Frames
end FiniteCoverTheory.ApproximateModules.Arrays
