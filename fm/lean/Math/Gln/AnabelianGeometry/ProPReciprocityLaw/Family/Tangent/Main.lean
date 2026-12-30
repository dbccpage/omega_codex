import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Tangent.Doubling
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Tangent.Smooth

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open MvPolynomial

namespace Tangent

variable {g n d m : ℕ} [NeZero n] {k : Type} [Field k] {θ : Level g n → k} {u : Level g (2 * n) → k}
  {f f₁ f₂ : MvPolynomial (Level g n) k}

theorem exists_eq_sum_X (hf : f.IsHomogeneous 1) : ∃ c : Level g n → k, ∑ a, C (c a) * X a = f := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X] at hf
  simpa only [smul_eq_C_mul] using (Submodule.mem_span_range_iff_exists_fun k).1 hf

def IsFormAbove (u : Level g (2 * n) → k) (m : ℕ) (f : MvPolynomial (Level g n) k) : Prop :=
  ∃ f' : MvPolynomial (Level g (2 * n)) k, f'.IsHomogeneous m ∧ ∀ x x', Lifts u x x' →
    eval x f = eval x' f' ∧
      ∀ v v', productMap u v' = polarMap x v → differential x v f = differential x' v' f'

theorem isFormAbove_C (c : k) : IsFormAbove u 0 (C c) := ⟨C c, isHomogeneous_C _ c, by simp⟩

theorem IsFormAbove.add (h₁ : IsFormAbove u m f₁) (h₂ : IsFormAbove u m f₂) :
    IsFormAbove u m (f₁ + f₂) := by
  obtain ⟨F₁, hF₁, h₁⟩ := h₁
  obtain ⟨F₂, hF₂, h₂⟩ := h₂
  refine ⟨F₁ + F₂, hF₁.add hF₂, fun x x' hx => ⟨?_, fun v v' hv => ?_⟩⟩
  · simp [(h₁ x x' hx).1, (h₂ x x' hx).1]
  · simp [(h₁ x x' hx).2 v v' hv, (h₂ x x' hx).2 v v' hv]

theorem IsFormAbove.mul (h₁ : IsFormAbove u m f₁) (h₂ : IsFormAbove u d f₂) :
    IsFormAbove u (m + d) (f₁ * f₂) := by
  obtain ⟨F₁, hF₁, h₁⟩ := h₁
  obtain ⟨F₂, hF₂, h₂⟩ := h₂
  refine ⟨F₁ * F₂, hF₁.mul hF₂, fun x x' hx => ⟨?_, fun v v' hv => ?_⟩⟩
  · simp [(h₁ x x' hx).1, (h₂ x x' hx).1]
  · simp [(h₁ x x' hx).1, (h₂ x x' hx).1, (h₁ x x' hx).2 v v' hv, (h₂ x x' hx).2 v v' hv]

theorem isFormAbove_X_mul_X (a b : Level g n) : IsFormAbove u 1 (X a * X b) := by
  obtain ⟨a, rfl⟩ := toLevel_surjective n a
  obtain ⟨b, rfl⟩ := toLevel_surjective n b
  refine ⟨productSum n X (fun s => C (u s)) a b,
    .sum _ _ _ fun η _ => (isHomogeneous_X _ _).mul (isHomogeneous_C _ _),
    fun x x' hx => ⟨?_, fun v v' hv => ?_⟩⟩
  · simpa [productSum] using hx a b
  · rw [differential_mul, add_comm]
    simpa [productSum, mul_comm (v _), mul_comm (v' _)] using congrFun₂ hv.symm a b

theorem isFormAbove (hf : f.IsHomogeneous (2 * m)) : IsFormAbove u m f := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow, pow_mul, sq,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_mul_span] at hf
  induction hf using Submodule.pow_induction_on_right' with
  | algebraMap c => exact isFormAbove_C c
  | add _ _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul_mem _ _ _ h q hq =>
    refine h.mul (d := 1) ?_
    induction hq using Submodule.span_induction with
    | mem _ hq =>
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hq
      exact isFormAbove_X_mul_X a b
    | zero => exact ⟨0, isHomogeneous_zero .., by simp⟩
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c q _ h => exact smul_eq_C_mul q c ▸ (isFormAbove_C c).mul h

variable [IsAlgClosed k]

theorem IsNullPair.hilbertLE (h : IsNullPair θ u) (j : ℕ) :
    HilbertLE (points u d) (2 ^ j) ((2 ^ j * n) ^ g) := by
  induction j generalizing n with intro ι _ f hf hι
  | zero =>
    choose l hl using fun i => exists_eq_sum_X (hf i)
    obtain ⟨c, hc, hc0⟩ := (Fintype.not_linearIndependent_iff (R := k) (v := l)).1 fun hind =>
      hι.not_ge (by simpa using hind.fintype_card_le_finrank)
    refine ⟨c, Function.ne_iff.2 hc0, fun x _ => ?_⟩
    have := congr($hc ⬝ᵥ x)
    simp only [sum_dotProduct, smul_dotProduct] at this
    simpa [← hl, dotProduct] using this
  | succ j ih =>
    obtain ⟨u', h'⟩ := h.exists_next
    choose f' hf' hff' using fun i => isFormAbove (u := u) (pow_succ' 2 j ▸ hf i)
    obtain ⟨c, hc0, hc⟩ := ih h' ι f' hf' (by rwa [← mul_assoc])
    refine ⟨c, hc0, fun x hx => ?_⟩
    obtain ⟨x', hx', hl⟩ := h.ascend h'.lifts hx
    simpa only [(hff' _ x x' hl).1] using hc x' hx'

theorem IsNullPair.differential_eq_zero_of_two_pow (h : IsNullPair θ u) {j : ℕ}
    (hf : f.IsHomogeneous (2 ^ j)) (h0 : ∀ x ∈ points u d, eval x f = 0) {x v : Level g n → k}
    (hx : x ∈ points u d) (hv : v ∈ tangentSpace u x) : differential x v f = 0 := by
  induction j generalizing n with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_eq_sum_X hf
    simp [eq_zero_of_forall_points h.cast_ne_zero hx (c := c) (by simpa using h0)]
  | succ j ih =>
    obtain ⟨u', h'⟩ := h.exists_next
    obtain ⟨f', hf', hff'⟩ := isFormAbove (u := u) (pow_succ' 2 j ▸ hf)
    obtain ⟨x', hx', hl⟩ := h.ascend h'.lifts hx
    obtain ⟨v', hv⟩ := hv
    rw [(hff' x x' hl).2 v v' hv]
    refine ih h' hf' (fun y' hy' => ?_) hx' (h.tangentSpace_eq h'.lifts hl hx.1 ▸ ⟨v, hv.symm⟩)
    obtain ⟨y, hy, hl⟩ := h.descend h'.lifts hy'
    rw [← (hff' y y' hl).1, h0 y hy]

theorem IsNullPair.differential_eq_zero (h : IsNullPair θ u) (hf : f.IsHomogeneous m)
    (h0 : ∀ x ∈ points u d, eval x f = 0) {x v : Level g n → k} (hx : x ∈ points u d)
    (hv : v ∈ tangentSpace u x) : differential x v f = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := Function.ne_iff.1 hx.1
  obtain ⟨e, he⟩ := Nat.le.dest m.lt_two_pow_self.le
  have hF := hf.mul (isHomogeneous_X_pow a e)
  rw [he] at hF
  have := h.differential_eq_zero_of_two_pow hF (fun y hy => by rw [map_mul, h0 y hy, zero_mul]) hx hv
  rw [differential_mul, h0 x hx, zero_mul, zero_add, map_pow, eval_X] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero e ha)

theorem IsNullPair.finrank_tangentSpace_le (h : IsNullPair θ u) {x : Level g n → k} (h0 : x ≠ 0)
    (hx : ∃ x', Lifts u x x') : Module.finrank k (tangentSpace u x) ≤ g + 1 := by
  obtain ⟨y, hy, hle⟩ := exists_finrank_le (D := points u (Module.finrank k (tangentSpace u x)))
    ⟨x, h0, hx, le_rfl⟩ h.hilbertLE (tangentSpace u)
    fun _ _ hf h0 _ hy _ hv => h.differential_eq_zero hf h0 hy hv
  exact hy.2.2.trans hle

end Tangent

theorem tangentBound : TangentBound := by
  intro g k _ _ θ h2 hθ hnd
  obtain ⟨u, hu, hl⟩ := nullsLift g 16 k θ (by decide) (by decide) h2 hθ
  have h : Tangent.IsNullPair θ u := ⟨dvd_rfl, by convert pow_ne_zero 4 h2; norm_num, hnd, hu, hl⟩
  have h0 : θ ≠ 0 := by
    rintro rfl
    simpa [classPart] using isNondegenerate_iff.1 hnd 0 0
  refine (Submodule.finrank_mono (Submodule.span_le.2 fun v hv => ?_)).trans
    (h.finrank_tangentSpace_le h0 ⟨u, hl⟩)
  exact Tangent.mem_tangentSpace.2 ((isTangent_iff h2.isUnit (hnd.ascend (by decide) hl) hl v).1 hv)

end MainClauses.AnabelianReciprocity.ProP.Family
