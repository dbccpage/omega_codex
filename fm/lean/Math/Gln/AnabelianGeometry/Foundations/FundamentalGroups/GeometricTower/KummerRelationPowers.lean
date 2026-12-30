import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.KummerRelation
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimitiveRootPowers

namespace PadicSections
namespace G

section
variable {F₁ L₁ F₂ L₂ : Type} [Field F₁] [Field L₁] [Algebra F₁ L₁] [Field F₂] [Field L₂]
  [Algebra F₂ L₂] {l : ℕ}

theorem abstractKummerRelation_pow (al : (L₂ ≃ₐ[F₂] L₂) ≃ₜ* (L₁ ≃ₐ[F₁] L₁))
    (hl : l.Prime) (z : ℕ → L₂) (z' : ℕ → L₁)
    (hz : ∀ a, IsPrimitiveRoot (z a) (l ^ a)) (hz' : ∀ a, IsPrimitiveRoot (z' a) (l ^ a))
    (hD₂ : ∀ (f : L₂) (a : ℕ), ∃ y : L₂, y ^ (l ^ a) = f)
    (hD₁ : ∀ (f : L₁) (a : ℕ), ∃ y : L₁, y ^ (l ^ a) = f)
    (S : Subgroup (L₂ ≃ₐ[F₂] L₂)) (a : ℕ) (f : L₂) (hf : f ∈ IntermediateField.fixedField S)
    (f' : L₁) (hf' : f' ∈ IntermediateField.fixedField (S.map al.toMulEquiv.toMonoidHom))
    (h : AbstractKummerRelation (l := l) al z z' S a f f') :
    ((∃ c ∈ IntermediateField.fixedField S, c ^ (l ^ a) = f) ↔
      (∃ c' ∈ IntermediateField.fixedField (S.map al.toMulEquiv.toMonoidHom), c' ^ (l ^ a) = f')) := by
  obtain ⟨hf0, hf'0, h⟩ := h
  have hn : 0 < l ^ a := pow_pos hl.pos a
  constructor
  · rintro ⟨c, hc, hcf⟩
    obtain ⟨y', hy'⟩ := hD₁ f' a
    refine ⟨y', ?_, hy'⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hg'
    have hgc : g c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc g hg
    have := h g hg c y' hcf hy' 0 (by rw [pow_zero, one_mul, hgc])
    rw [pow_zero, one_mul] at this
    exact this
  · rintro ⟨c', hc', hcf'⟩
    obtain ⟨y, hy⟩ := hD₂ f a
    refine ⟨y, ?_, hy⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have hy0 : y ≠ 0 := fun h0 => hf0 (by rw [← hy, h0, zero_pow hn.ne'])
    have hc'0 : c' ≠ 0 := fun h0 => hf'0 (by rw [← hcf', h0, zero_pow hn.ne'])
    have hgf : g f = f := (IntermediateField.mem_fixedField_iff _ _).1 hf g hg
    have hgy : (g y) ^ (l ^ a) = y ^ (l ^ a) := by rw [← map_pow, hy, hgf]
    obtain ⟨i, hi⟩ := exists_eq_primitiveRoot_pow_mul (hz a) hn hy0 hgy
    have h1 := h g hg y c' hy hcf' i hi
    have hgc' : al g c' = c' :=
      (IntermediateField.mem_fixedField_iff _ _).1 hc' (al g) (Subgroup.mem_map_of_mem _ hg)
    rw [hgc'] at h1
    have h2 : z' a ^ i = z' a ^ 0 := by
      rw [pow_zero]
      exact mul_right_cancel₀ hc'0 (h1.symm.trans (one_mul c').symm)
    have h3 := pow_eq_pow_of_primitiveRoot_pow_eq (hz' a) (hz a) hn h2
    rw [hi, h3, pow_zero, one_mul]

theorem abstractKummerRelation_conj (al : (L₂ ≃ₐ[F₂] L₂) ≃ₜ* (L₁ ≃ₐ[F₁] L₁)) (z : ℕ → L₂) (z' : ℕ → L₁)
    (hF₂ : ∀ (g : L₂ ≃ₐ[F₂] L₂) (a : ℕ) (ζ : L₂), ζ ^ (l ^ a) = 1 → g ζ = ζ)
    (hF₁ : ∀ (g : L₁ ≃ₐ[F₁] L₁) (a : ℕ) (ζ : L₁), ζ ^ (l ^ a) = 1 → g ζ = ζ)
    (hz : ∀ a, (z a) ^ (l ^ a) = 1) (hz' : ∀ a, (z' a) ^ (l ^ a) = 1)
    (S : Subgroup (L₂ ≃ₐ[F₂] L₂)) (a : ℕ) (ga : L₂ ≃ₐ[F₂] L₂) (f : L₂) (f' : L₁)
    (h : AbstractKummerRelation (l := l) al z z' S a f f') :
    AbstractKummerRelation (l := l) al z z' (S.map (MulAut.conj ga).toMonoidHom) a (ga f) (al ga f') := by
  obtain ⟨hf0, hf'0, h⟩ := h
  refine ⟨(map_ne_zero ga).2 hf0, (map_ne_zero (al ga)).2 hf'0, ?_⟩
  intro g hg y y' hy hy' i hi
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
  have hinv : ∀ x, ga⁻¹ (ga x) = x := fun x => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hinv' : ∀ x, (al ga) ((al ga)⁻¹ x) = x := fun x => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hu : (ga⁻¹ y) ^ (l ^ a) = f := by rw [← map_pow, hy, hinv]
  have hu' : ((al ga)⁻¹ y') ^ (l ^ a) = f' := by
    rw [← map_pow, hy', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hza : ga⁻¹ (z a ^ i) = z a ^ i := by rw [map_pow, hF₂ _ a _ (hz a)]
  have hza' : al ga (z' a ^ i) = z' a ^ i := by rw [map_pow, hF₁ _ a _ (hz' a)]
  have hku : k (ga⁻¹ y) = z a ^ i * ga⁻¹ y := by
    have h1 : ga⁻¹ ((ga * k * ga⁻¹) y) = ga⁻¹ (z a ^ i * y) := by
      rw [← hi]; rfl
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hinv, map_mul, hza] at h1
    exact h1
  have e1 := h k hk (ga⁻¹ y) ((al ga)⁻¹ y') hu hu' i hku
  show al (ga * k * ga⁻¹) y' = z' a ^ i * y'
  rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, map_mul,
    hinv', hza']

end

end G
end PadicSections
