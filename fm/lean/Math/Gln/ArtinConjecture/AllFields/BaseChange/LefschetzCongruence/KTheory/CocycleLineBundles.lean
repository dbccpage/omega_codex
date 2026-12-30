import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.IdempotentSemiring
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness

variable {X Y ι κ Γ : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [Fintype κ] [Group Γ]

theorem cls_eq_of_rankOne {e : Matrix ι ι C(X, ℂ)} {f : Matrix κ κ C(X, ℂ)} {he hf} (a b : ι → κ → C(X, ℂ))
    (h : ∀ x, ∃ (p q : ι → ℂ) (r s : κ → ℂ), ∑ i, p i * q i = 1 ∧ ∑ k, r k * s k = 1 ∧ (∀ i j, e i j x = p i * q j) ∧
      (∀ k l, f k l x = r k * s l) ∧ ∀ i k, a i k x = p i * s k ∧ b i k x = r k * q i) : cls e he = cls f hf := by
  refine congrArg toK (v_eq (P := ⟨e, he⟩) (Q := ⟨f, hf⟩) |>.2 ⟨.of a, .of fun k i => b i k, ?_, ?_⟩) <;> ext i j x <;>
    obtain ⟨p, q, r, s, h1, h2, h3, h4, h5⟩ := h x <;>
    simp only [Matrix.mul_apply, Matrix.of_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, h3, h4, h5]
  · rw [← mul_one (p i * q j), ← h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [← mul_one (r i * s j), ← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

variable (c : Cocycle Γ X)

theorem exists_index (x : X) : ∃ o, c.φ o x ≠ 0 := by
  by_contra! h; simpa [h] using c.sum_sq x

theorem sum_frame (χ : Γ →* ℂ) (w : c.ι → Γ) (x : X) : ∑ i, (c.φ i x * χ (w i)) * (c.φ i x * χ (w i)⁻¹) = 1 := by
  simp only [mul_mul_mul_comm _ (χ _), ← map_mul, mul_inv_cancel, map_one, mul_one, ← sq]
  exact_mod_cast c.sum_sq x

theorem matrix_frame (χ : Γ →* ℂ) {w : c.ι → Γ} {x : X} (h : ∀ i j, c.φ i x ≠ 0 → c.φ j x ≠ 0 → c.z i j = w i * (w j)⁻¹) (i j) :
    c.matrix χ i j x = (c.φ i x * χ (w i)) * (c.φ j x * χ (w j)⁻¹) := by
  by_cases hi : c.φ i x = 0; · simp [Cocycle.matrix, hi]
  by_cases hj : c.φ j x = 0; · simp [Cocycle.matrix, hj]
  simp [Cocycle.matrix, h i j hi hj]; ring

theorem z_frame {x : X} {o} (ho : c.φ o x ≠ 0) (i j) (hi : c.φ i x ≠ 0) (hj : c.φ j x ≠ 0) : c.z i j = c.z i o * (c.z j o)⁻¹ :=
  eq_mul_inv_of_mul_eq (c.mul x i j o hi hj ho)

theorem line_one' : c.line 1 = 1 := by
  refine Eq.trans (cls_eq_of_rankOne (κ := Unit) (f := 1) (hf := mul_one 1) (fun i _ => ⟨fun x => c.φ i x, by fun_prop⟩)
    (fun i _ => ⟨fun x => c.φ i x, by fun_prop⟩) fun x => ?_) (map_one toK)
  exact ⟨fun i => c.φ i x, fun i => c.φ i x, 1, 1, by simpa using sum_frame c 1 1 x, by simp [Cocycle.matrix]⟩

theorem line_mul' (χ ψ : Γ →* ℂ) : c.line (χ * ψ) = c.line χ * c.line ψ := by
  refine Eq.trans ?_ (map_mul toK (IdempotentMatrix.mk _ (c.matrix_idem χ)).v (IdempotentMatrix.mk _ (c.matrix_idem ψ)).v)
  rw [← v_mul, toK_v]
  refine cls_eq_of_rankOne (fun i k => ⟨fun x => c.φ i x * c.φ k.1 x * c.φ k.2 x * χ (c.z i k.1) * ψ (c.z i k.2), by fun_prop⟩)
    (fun i k => ⟨fun x => c.φ i x * c.φ k.1 x * c.φ k.2 x * χ (c.z k.1 i) * ψ (c.z k.2 i), by fun_prop⟩) fun x => ?_
  obtain ⟨w, hw⟩ : ∃ w : c.ι → Γ, ∀ i j, c.φ i x ≠ 0 → c.φ j x ≠ 0 → c.z i j = w i * (w j)⁻¹ :=
    let ⟨o, ho⟩ := exists_index c x; ⟨_, z_frame c ho⟩
  refine ⟨_, _, fun k => (c.φ k.1 x * χ (w k.1)) * (c.φ k.2 x * ψ (w k.2)), fun k => (c.φ k.1 x * χ (w k.1)⁻¹) * (c.φ k.2 x * ψ (w k.2)⁻¹),
    sum_frame c (χ * ψ) w x, ?_, matrix_frame c _ hw, fun k l => ?_, fun i k => ?_⟩
  · have := congrArg₂ (· * ·) (sum_frame c χ w x) (sum_frame c ψ w x)
    simp only [Finset.sum_mul_sum, mul_one, ← Fintype.sum_prod_type'] at this
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  · simp only [Matrix.kroneckerMap_apply, ContinuousMap.mul_apply, matrix_frame c _ hw]; ring
  · by_cases hi : c.φ i x = 0; · simp [hi]
    by_cases h1 : c.φ k.1 x = 0; · simp [h1]
    by_cases h2 : c.φ k.2 x = 0; · simp [h2]
    simp only [ContinuousMap.coe_mk, hw _ _ hi h1, hw _ _ hi h2, hw _ _ h1 hi, hw _ _ h2 hi, map_mul, MonoidHom.mul_apply]
    constructor <;> ring

theorem pull_line' {f : C(Y, X)} {c' : Cocycle Γ Y} (h : c'.IsPull f c) (χ : Γ →* ℂ) : pull f (c.line χ) = c'.line χ := by
  obtain ⟨b, hb⟩ := h
  refine (map_toK _ (IdempotentMatrix.mk _ (c.matrix_idem χ)).v).trans ?_
  rw [map_v, toK_v]
  refine cls_eq_of_rankOne (fun i k => ⟨fun y => c.φ i (f y) * c'.φ k y * χ (b k i)⁻¹, by fun_prop⟩)
    (fun i k => ⟨fun y => c.φ i (f y) * c'.φ k y * χ (b k i), by fun_prop⟩) fun y => ?_
  obtain ⟨o, ho⟩ := exists_index c (f y)
  refine ⟨_, _, _, _, sum_frame c χ (c.z · o) (f y), sum_frame c' χ (b · o) y, matrix_frame c χ (z_frame c ho),
    matrix_frame c' χ fun k l hk hl => eq_mul_inv_of_mul_eq ?_, fun i k => ?_⟩
  · rw [hb y k l o o hk hl ho ho]; simpa using c.mul _ o o o ho ho ho
  · by_cases hi : c.φ i (f y) = 0; · simp [hi]
    by_cases hk : c'.φ k y = 0; · simp [hk]
    have : b k i = b k o * (c.z i o)⁻¹ := eq_mul_inv_of_mul_eq (by rw [← hb y k k i o hk hk hi ho]; simpa using c'.mul _ k k k hk hk hk)
    simp only [ContinuousMap.coe_mk, this, mul_inv_rev, inv_inv, map_mul]
    constructor <;> ring

end ArtinAllFields.ComplexKTheory.KTheoryExactness
