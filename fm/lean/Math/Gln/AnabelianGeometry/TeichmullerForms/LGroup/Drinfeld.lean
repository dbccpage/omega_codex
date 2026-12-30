import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Drinfeld.Pentagon

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

namespace Drinfeld
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {s t σ₁ σ₂ σ₃ : P}

theorem artin_three (h : s * t * s = t * s * t) :
    inn s (inn t (s ^ 2)) = t ^ 2 ∧ inn s (t ^ 2) = (t ^ 2)⁻¹ * inn t (s ^ 2) * t ^ 2 := by
  have h₁ : inn s (inn t s) = t := by simpa [mul_assoc] using congr($h * t⁻¹ * s⁻¹)
  have h₂ : inn s t = t⁻¹ * s * t := by simpa [mul_assoc] using congr(t⁻¹ * $h * s⁻¹).symm
  simp only [map_pow, h₁, h₂]
  simp [sq, mul_assoc]

theorem artin_four (h₁ : σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂) (h₂ : σ₂ * σ₃ * σ₂ = σ₃ * σ₂ * σ₃)
    (h₃ : σ₁ * σ₃ = σ₃ * σ₁) : ∃ u v w, σ₃ * σ₂ ^ 2 * σ₃⁻¹ = v ∧ σ₃ ^ 2 = w ∧
      inn σ₁ u = v ∧ inn σ₁ v = v⁻¹ * u * v ∧ inn σ₁ w = w ∧
      inn σ₂ u = u ∧ inn σ₂ v = w ∧ inn σ₂ w = w⁻¹ * v * w := by
  have e (z) : inn σ₁ (inn σ₃ z) = inn σ₃ (inn σ₁ z) := by
    simpa only [map_mul, Aut.mul_apply] using congr(inn $h₃ z)
  refine ⟨inn σ₃ (inn σ₂ (σ₁ ^ 2)), inn σ₃ (σ₂ ^ 2), _, rfl, rfl, by rw [e, (artin_three h₁).1],
    by rw [e, (artin_three h₁).2, map_mul, map_mul, map_inv], (Commute.pow_right h₃ 2).mul_inv_cancel, ?_,
    artin_three h₂⟩
  have e' : inn σ₃ (σ₁ ^ 2) = σ₁ ^ 2 := (Commute.pow_right h₃.symm 2).mul_inv_cancel
  have := congr(inn $h₂ (σ₁ ^ 2))
  simp only [map_mul, Aut.mul_apply] at this
  exact this.trans congr(inn σ₃ (inn σ₂ $e'))

theorem IsSymmetric.isDrinfeldPair {φ f m} (S : IsSymmetric φ f m) (h : Extends φ φ) : IsDrinfeldPair m f φ where
  commutator := S.commutator
  twoCycle := by simp [S.twoCycle x y]
  hexagon := S.hexagon
  apply_x := S.apply_x
  apply_y := S.apply_y
  pentagon Q σ₁ σ₂ σ₃ h₁ h₂ h₃ := by
    obtain ⟨u, v, w, hv, hw, e⟩ := artin_four h₁ h₂ h₃
    have e' : (inn σ₂)⁻¹ u = u ∧ (inn σ₂)⁻¹ v = v * w * v⁻¹ ∧ (inn σ₂)⁻¹ w = v := by
      refine ⟨?_, ?_, ?_⟩ <;> apply EquivLike.injective (inn σ₂) <;>
        simp [e, mul_assoc, -innerAut_apply, -innerAut_inv_apply, -EmbeddingLike.apply_eq_iff_eq]
    have comm {s z : Q} (h : inn s z = z) : Commute z s := (mul_inv_eq_iff_eq_mul.1 h).symm
    have key := S.pentagon h (s := σ₁ ^ 2) (t := σ₂ ^ 2) (u := u) (v := v) (w := w)
      (by simp [AreTwists, sq, e, mul_assoc, -innerAut_apply])
    rw [(comm (z := v * w) (s := σ₂ ^ 2) ?_).eq, ← mul_assoc (σ₂ ^ 2), S.twoCycle _ (σ₁ ^ 2),
      word_mul_left (comm ?_) (comm ?_), word_eq_one S.commutator (.one_right _), mul_one, ← S.twoCycle] at key
    · simp only [hv, hw]
      rwa [word_congr S.commutator (t := _ * σ₂ ^ 2) (u := (u * v * w)⁻¹),
        word_congr S.commutator (t := σ₂ ^ 2) (u := (v * w)⁻¹),
        word_congr S.commutator (t := σ₁ ^ 2 * _) (u := (u * v * w)⁻¹)]
      all_goals simp [sq, e, e', mul_assoc, -innerAut_apply, -innerAut_inv_apply]
    all_goals simp [sq, e, mul_assoc, innerAut_apply v, -innerAut_apply]

theorem eq_of_mul_self_eq {m k : Completion (Multiplicative ℤ)} (h : m * m = k * k) : m = k := by
  obtain ⟨A, -, -, hx, hy⟩ := exists_halfTwist
  let I : Tripod →ₜ* Aut Tripod := ⟨inn, continuous_innerAut⟩
  have e : I x⁻¹ = A * A := Aut.ext fun w => congr($(Tripod.hom_ext (f := (inn x⁻¹).hom) (f' := (A * A).hom)
    (by simp [hx]) (by simp [hx, hy, mul_assoc])) w)
  have : I (power x⁻¹ m) = I (power x⁻¹ k) := by simp only [map_power, e, power_mul_self, h]
  exact power_c_injective (g := 0) (n := 3) (by simp) 0 (by simpa [power_inv] using innerAut_injective (by simp) this)

end Drinfeld
open Drinfeld

theorem Extends.mem_grothendieckTeichmuller {φ : Aut Tripod} (h : Extends φ φ) (hc : KeepsCusps φ) :
    outer φ ∈ grothendieckTeichmuller := by
  obtain ⟨ψ, f, m, e, S⟩ := exists_isSymmetric h hc
  exact ⟨ψ, ⟨m, f, S.isDrinfeldPair (h.congr e e)⟩, e⟩

theorem IsDrinfeldPair.unique {m f φ m' f' φ'} (h : IsDrinfeldPair m f φ) (h' : IsDrinfeldPair m' f' φ')
    (e : outer φ = outer φ') : m = m' ∧ f = f' := by
  obtain ⟨γ, rfl⟩ := outer_eq_outer.1 e
  have odd (u : Tripod) (m) : power u m ^ 2 * u = power u (m * m * η (.ofAdd 1)) := by simp [sq]
  have hx := h.apply_x
  have hy := h.apply_y
  rw [Aut.mul_apply, innerAut_apply] at hx hy
  rw [h'.apply_x, odd, odd] at hx
  obtain ⟨k, rfl⟩ := exists_power_eq φ' (ε := 1) (by rw [h'.apply_x, odd, map_one, Aut.one_apply]) hx
  rw [(commute_power_power ..).mul_inv_cancel] at hx
  obtain rfl := eq_of_mul_self_eq (mul_right_cancel (power_c_injective (by simp) _ hx))
  obtain ⟨l, hl⟩ := exists_power_eq φ' (i := 1) (ε := f') (δ := f * power x k * f'⁻¹)
    (k := m' * m' * η (.ofAdd 1)) (l := m' * m' * η (.ofAdd 1)) (by rw [h'.apply_y, odd, innerAut_apply]; group)
    (by rw [← odd]; simpa [h'.apply_y, mul_assoc] using congr(f * $hy * f⁻¹))
  have e₁ := congr(word x 1 $hl)
  have e₂ := congr(word 1 y $hl)
  simp [word_eq_one h.commutator, word_eq_one h'.commutator] at e₁ e₂
  rw [← e₁, e₂, mul_one] at hl
  exact ⟨rfl, mul_inv_eq_one.1 hl.symm⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
