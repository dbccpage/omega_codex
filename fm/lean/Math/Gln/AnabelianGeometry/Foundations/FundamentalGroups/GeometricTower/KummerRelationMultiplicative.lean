import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.KummerRelation
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimitiveRootPowers

namespace PadicSections
namespace G

section
variable {F₁ L₁ F₂ L₂ : Type} [Field F₁] [Field L₁] [Algebra F₁ L₁] [Field F₂] [Field L₂]
  [Algebra F₂ L₂] {l : ℕ}

theorem abstractKummerRelation_mul (al : (L₂ ≃ₐ[F₂] L₂) ≃ₜ* (L₁ ≃ₐ[F₁] L₁))
    (hl : l.Prime) (z : ℕ → L₂) (z' : ℕ → L₁)
    (hz : ∀ a, IsPrimitiveRoot (z a) (l ^ a)) (hz' : ∀ a, IsPrimitiveRoot (z' a) (l ^ a))
    (hD₂ : ∀ (f : L₂) (a : ℕ), ∃ y : L₂, y ^ (l ^ a) = f)
    (hD₁ : ∀ (f : L₁) (a : ℕ), ∃ y : L₁, y ^ (l ^ a) = f)
    (S : Subgroup (L₂ ≃ₐ[F₂] L₂)) (a : ℕ) (f₁ : L₂) (hf₁ : f₁ ∈ IntermediateField.fixedField S)
    (f₂ : L₂) (f₁' f₂' : L₁)
    (h1 : AbstractKummerRelation (l := l) al z z' S a f₁ f₁') (h2 : AbstractKummerRelation (l := l) al z z' S a f₂ f₂') :
    AbstractKummerRelation (l := l) al z z' S a (f₁ * f₂) (f₁' * f₂') := by
  obtain ⟨h10, h1'0, h1⟩ := h1
  obtain ⟨h20, h2'0, h2⟩ := h2
  refine ⟨mul_ne_zero h10 h20, mul_ne_zero h1'0 h2'0, ?_⟩
  intro g hg y y' hy hy' i hi
  have hn : 0 < l ^ a := pow_pos hl.pos a
  obtain ⟨y₁, hy₁⟩ := hD₂ f₁ a
  obtain ⟨y₁', hy₁'⟩ := hD₁ f₁' a
  have hy₁0 : y₁ ≠ 0 := fun h0 => h10 (by rw [← hy₁, h0, zero_pow hn.ne'])
  have hy₁'0 : y₁' ≠ 0 := fun h0 => h1'0 (by rw [← hy₁', h0, zero_pow hn.ne'])
  have hy₂ : (y / y₁) ^ (l ^ a) = f₂ := by
    rw [div_pow, hy, hy₁, mul_div_cancel_left₀ f₂ h10]
  have hy₂' : (y' / y₁') ^ (l ^ a) = f₂' := by
    rw [div_pow, hy', hy₁', mul_div_cancel_left₀ f₂' h1'0]
  have hgf : g f₁ = f₁ := (IntermediateField.mem_fixedField_iff _ _).1 hf₁ g hg
  have hgy₁ : (g y₁) ^ (l ^ a) = y₁ ^ (l ^ a) := by rw [← map_pow, hy₁, hgf]
  obtain ⟨i₁, hi₁⟩ := exists_eq_primitiveRoot_pow_mul (hz a) hn hy₁0 hgy₁
  obtain ⟨i₂, hi₂⟩ := exists_primitiveRoot_pow_eq_pow_mul_pow (hz a) hn i i₁
  have hgy₂ : g (y / y₁) = z a ^ i₂ * (y / y₁) := by
    rw [map_div₀, hi, hi₁, hi₂]
    have hz0 : z a ^ i₁ ≠ 0 := pow_ne_zero _ ((hz a).ne_zero hn.ne')
    field_simp
  have e1 := h1 g hg y₁ y₁' hy₁ hy₁' i₁ hi₁
  have e2 := h2 g hg (y / y₁) (y' / y₁') hy₂ hy₂' i₂ hgy₂
  have hsplit : y' = y₁' * (y' / y₁') := by rw [mul_div_cancel₀ _ hy₁'0]
  have ht : z' a ^ i = z' a ^ i₂ * z' a ^ i₁ := by
    rw [← pow_add]
    rw [← pow_add] at hi₂
    exact pow_eq_pow_of_primitiveRoot_pow_eq (hz a) (hz' a) hn hi₂
  rw [hsplit, map_mul, e1, e2, ht]
  ring

theorem abstractKummerRelation_of_succ (al : (L₂ ≃ₐ[F₂] L₂) ≃ₜ* (L₁ ≃ₐ[F₁] L₁))
    (hl : l.Prime) (z : ℕ → L₂) (z' : ℕ → L₁)
    (hz : ∀ a, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a)
    (hz' : ∀ a, IsPrimitiveRoot (z' a) (l ^ a) ∧ z' (a + 1) ^ l = z' a)
    (hD₂ : ∀ (f : L₂) (a : ℕ), ∃ y : L₂, y ^ (l ^ a) = f)
    (hD₁ : ∀ (f : L₁) (a : ℕ), ∃ y : L₁, y ^ (l ^ a) = f)
    (S : Subgroup (L₂ ≃ₐ[F₂] L₂)) (a : ℕ) (f : L₂) (f' : L₁)
    (h : AbstractKummerRelation (l := l) al z z' S (a + 1) f f') : AbstractKummerRelation (l := l) al z z' S a f f' := by
  obtain ⟨hf0, hf'0, h⟩ := h
  refine ⟨hf0, hf'0, ?_⟩
  intro g hg y y' hy hy' i hi
  have hn : 0 < l ^ a := pow_pos hl.pos a
  have hn1 : 0 < l ^ (a + 1) := pow_pos hl.pos (a + 1)
  obtain ⟨Y, hY⟩ := hD₂ y 1
  obtain ⟨Y', hY'⟩ := hD₁ y' 1
  rw [pow_one] at hY hY'
  have hy0 : y ≠ 0 := fun h0 => hf0 (by rw [← hy, h0, zero_pow hn.ne'])
  have hY0 : Y ≠ 0 := fun h0 => hy0 (by rw [← hY, h0, zero_pow hl.ne_zero])
  have hYf : Y ^ (l ^ (a + 1)) = f := by rw [pow_succ', pow_mul, hY, hy]
  have hY'f : Y' ^ (l ^ (a + 1)) = f' := by rw [pow_succ', pow_mul, hY', hy']
  have hgyl : (g Y) ^ l = z a ^ i * y := by rw [← map_pow, hY, hi]
  have hzi : (z a ^ i) ^ (l ^ a) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, (hz a).1.pow_eq_one, one_pow]
  have hgY : (g Y) ^ (l ^ (a + 1)) = Y ^ (l ^ (a + 1)) := by
    rw [hYf, pow_succ', pow_mul, hgyl, mul_pow, hzi, one_mul, hy]
  obtain ⟨j, hj⟩ := exists_eq_primitiveRoot_pow_mul (hz (a + 1)).1 hn1 hY0 hgY
  have e := h g hg Y Y' hYf hY'f j hj
  have hzj : z a ^ j = z a ^ i := by
    have h1 : (g Y) ^ l = z a ^ j * y := by
      rw [hj, mul_pow, ← pow_mul, mul_comm j, pow_mul, (hz a).2, hY]
    exact mul_right_cancel₀ hy0 (h1.symm.trans hgyl)
  have hzj' := pow_eq_pow_of_primitiveRoot_pow_eq (hz a).1 (hz' a).1 hn hzj
  rw [← hY', map_pow, e, mul_pow, ← pow_mul, mul_comm j, pow_mul, (hz' a).2, hzj']

end

end G
end PadicSections
