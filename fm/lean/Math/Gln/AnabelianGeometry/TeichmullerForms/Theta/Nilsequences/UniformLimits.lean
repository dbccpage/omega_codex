import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {Γ Γ' 𝕜 I : Type*} [RCLike 𝕜] {f g : Γ → 𝕜} {P Q R : (Γ → 𝕜) → Prop}

theorem bounded_const (c : 𝕜) : Bounded fun _ : Γ => c := ⟨_, fun _ => le_rfl⟩

theorem Bounded.exists_pos (hf : Bounded f) : ∃ C > 0, ∀ y, ‖f y‖ ≤ C :=
  let ⟨C, h⟩ := hf; ⟨max C 1, by positivity, fun y => le_max_of_le_left (h y)⟩

theorem Bounded.le_supNorm (hf : Bounded f) (y : Γ) : ‖f y‖ ≤ supNorm f :=
  let ⟨C, h⟩ := hf; le_ciSup (f := fun y => ‖f y‖) ⟨C, Set.forall_mem_range.2 h⟩ y

theorem supNorm_le [Nonempty Γ] {C : ℝ} (h : ∀ y, ‖f y‖ ≤ C) : supNorm f ≤ C := ciSup_le h

theorem supNorm_nonneg (f : Γ → 𝕜) : 0 ≤ supNorm f := Real.iSup_nonneg fun _ => norm_nonneg _

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded fun y => f y + g y :=
  ⟨_, fun y => norm_add_le_of_le (hf.le_supNorm y) (hg.le_supNorm y)⟩

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded fun y => f y - g y :=
  ⟨_, fun y => norm_sub_le_of_le (hf.le_supNorm y) (hg.le_supNorm y)⟩

theorem Bounded.mul (hf : Bounded f) (hg : Bounded g) : Bounded fun y => f y * g y :=
  ⟨_, fun y => norm_mul_le_of_le (hf.le_supNorm y) (hg.le_supNorm y)⟩

theorem Bounded.star (hf : Bounded f) : Bounded fun y => conj (f y) := by simpa [Bounded] using hf

theorem Bounded.norm (hf : Bounded f) : Bounded fun y => ‖f y‖ := by simpa [Bounded] using hf

theorem Bounded.comp (hf : Bounded f) (i : Γ' → Γ) : Bounded fun y => f (i y) :=
  ⟨_, fun _ => hf.le_supNorm _⟩

theorem Bounded.sum {s : Finset I} {f : I → Γ → 𝕜} (h : ∀ i ∈ s, Bounded (f i)) :
    Bounded fun y => ∑ i ∈ s, f i y :=
  ⟨_, fun y => norm_sum_le_of_le s fun i hi => (h i hi).le_supNorm y⟩

theorem Bounded.map (hf : Bounded f) {φ : 𝕜 → 𝕜} (hφ : Continuous φ) : Bounded fun y => φ (f y) :=
  let ⟨C, h⟩ := (isCompact_closedBall (0 : 𝕜) (supNorm f)).exists_bound_of_continuousOn hφ.continuousOn
  ⟨C, fun y => h _ (mem_closedBall_zero_iff.2 (hf.le_supNorm y))⟩

theorem Bounded.mul_tendsto {l : Filter Γ} (hf : Bounded f) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun y => f y * g y) l (𝓝 0) :=
  isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of hf) hg

theorem IsUniformLimit.of (h : P f) : IsUniformLimit P f :=
  fun _ hε => ⟨f, h, fun _ => by simpa using hε.le⟩

theorem IsUniformLimit.bind (hf : IsUniformLimit P f) (h : ∀ g, P g → IsUniformLimit Q g) :
    IsUniformLimit Q f := fun ε hε => by
  obtain ⟨g, hg, h₁⟩ := hf _ (half_pos hε)
  obtain ⟨k, hk, h₂⟩ := h g hg _ (half_pos hε)
  exact ⟨k, hk, fun y => by simpa using norm_add_le_of_le (h₁ y) (h₂ y)⟩

theorem IsUniformLimit.mono (hf : IsUniformLimit P f) (h : ∀ g, P g → Q g) : IsUniformLimit Q f :=
  hf.bind fun g hg => .of (h g hg)

theorem IsUniformLimit.bounded (hf : IsUniformLimit P f) (h : ∀ g, P g → Bounded g) : Bounded f := by
  obtain ⟨g, hg, h₁⟩ := hf 1 one_pos
  simpa using Bounded.add ⟨1, h₁⟩ (h g hg)

theorem IsUniformLimit.add (hf : IsUniformLimit P f) (hg : IsUniformLimit Q g)
    (h : ∀ f g, P f → Q g → R fun y => f y + g y) : IsUniformLimit R fun y => f y + g y := fun ε hε => by
  obtain ⟨f', hf', h₁⟩ := hf _ (half_pos hε)
  obtain ⟨g', hg', h₂⟩ := hg _ (half_pos hε)
  exact ⟨_, h _ _ hf' hg', fun y => by simpa [add_sub_add_comm] using norm_add_le_of_le (h₁ y) (h₂ y)⟩

theorem IsUniformLimit.bounded_mul (hg : IsUniformLimit P g) (hf : Bounded f)
    (h : ∀ g, P g → Q fun y => f y * g y) : IsUniformLimit Q fun y => f y * g y := fun ε hε => by
  obtain ⟨C, hC, h₁⟩ := hf.exists_pos
  obtain ⟨g', hg', h₂⟩ := hg _ (div_pos hε hC)
  exact ⟨_, h _ hg', fun y => by
    simpa only [mul_sub, mul_div_cancel₀ _ hC.ne'] using norm_mul_le_of_le (h₁ y) (h₂ y)⟩

theorem IsUniformLimit.mul (hf : IsUniformLimit P f) (hg : IsUniformLimit P g) (hb : ∀ f, P f → Bounded f)
    (h : ∀ f g, P f → P g → P fun y => f y * g y) : IsUniformLimit P fun y => f y * g y :=
  (hg.bounded_mul (Q := IsUniformLimit P) (hf.bounded hb) fun g' hg' => by
    simpa only [mul_comm] using hf.bounded_mul (Q := P) (hb g' hg') fun f' => h g' f' hg').bind fun _ => id

theorem IsUniformLimit.star (hf : IsUniformLimit P f) (h : ∀ f, P f → Q fun y => conj (f y)) :
    IsUniformLimit Q fun y => conj (f y) := fun ε hε =>
  let ⟨g, hg, h₁⟩ := hf ε hε; ⟨_, h g hg, fun y => by rw [← map_sub, RCLike.norm_conj]; exact h₁ y⟩

theorem IsUniformLimit.comp {Q : (Γ' → 𝕜) → Prop} (hf : IsUniformLimit P f) (i : Γ' → Γ)
    (h : ∀ f, P f → Q fun y => f (i y)) : IsUniformLimit Q fun y => f (i y) := fun ε hε =>
  let ⟨g, hg, h₁⟩ := hf ε hε; ⟨_, h g hg, fun _ => h₁ _⟩

theorem IsUniformLimit.eq (h : IsUniformLimit (· = g) f) : f = g :=
  funext fun y => eq_of_forall_dist_le fun ε hε => by
    obtain ⟨_, rfl, h'⟩ := h ε hε
    simpa [dist_eq_norm] using h' y

theorem Bounded.isUniformLimit_map (hb : Bounded f) (hf : P f) (hs : P fun y => conj (f y))
    (hc : ∀ c, P fun _ => c) (ha : ∀ f g, P f → P g → P fun y => f y + g y)
    (hm : ∀ f g, P f → P g → P fun y => f y * g y) {φ : 𝕜 → 𝕜} (hφ : Continuous φ) :
    IsUniformLimit P fun y => φ (f y) := fun ε hε => by
  let K := Metric.closedBall (0 : 𝕜) (supNorm f)
  let i (y : Γ) : K := ⟨f y, mem_closedBall_zero_iff.2 (hb.le_supNorm y)⟩
  have : ContinuousMap.restrict K ⟨φ, hφ⟩ ∈ (polynomialFunctions K).starClosure.topologicalClosure := by
    rw [polynomialFunctions.starClosure_topologicalClosure]; trivial
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 this ε hε
  refine ⟨fun y => q (i y), ?_, fun y => ?_⟩
  · clear hd
    rw [SetLike.mem_coe, polynomialFunctions.starClosure_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem q hq =>
      rw [Set.star_singleton] at hq
      obtain rfl | rfl := hq
      · simpa [i] using hf
      · simpa [i] using hs
    | algebraMap c => exact hc c
    | add _ _ _ _ h₁ h₂ => exact ha _ _ h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact hm _ _ h₁ h₂
  · rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (i y)).trans hd.le

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
