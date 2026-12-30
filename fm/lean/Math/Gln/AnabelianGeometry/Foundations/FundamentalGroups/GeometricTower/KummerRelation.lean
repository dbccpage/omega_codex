import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Total

namespace PadicSections
namespace G

section
variable {F₁ L₁ F₂ L₂ : Type} [Field F₁] [Field L₁] [Algebra F₁ L₁] [Field F₂] [Field L₂]
  [Algebra F₂ L₂] {l : ℕ}

def AbstractKummerRelation (al : (L₂ ≃ₐ[F₂] L₂) ≃ₜ* (L₁ ≃ₐ[F₁] L₁)) (z : ℕ → L₂) (z' : ℕ → L₁)
    (S : Subgroup (L₂ ≃ₐ[F₂] L₂)) (a : ℕ) (f : L₂) (f' : L₁) : Prop :=
  f ≠ 0 ∧ f' ≠ 0 ∧ ∀ g ∈ S, ∀ (y : L₂) (y' : L₁), y ^ (l ^ a) = f →
    y' ^ (l ^ a) = f' → ∀ i : ℕ, g y = z a ^ i * y → al g y' = z' a ^ i * y'

theorem exists_abstractKummerRelation_right [Algebra.IsIntegral F₂ L₂] (al : (L₂ ≃ₐ[F₂] L₂) ≃ₜ* (L₁ ≃ₐ[F₁] L₁))
    (hl : l.Prime) (z : ℕ → L₂) (z' : ℕ → L₁)
    (hz : ∀ a, IsPrimitiveRoot (z a) (l ^ a)) (hz' : ∀ a, IsPrimitiveRoot (z' a) (l ^ a))
    (hF₂ : ∀ (g : L₂ ≃ₐ[F₂] L₂) (a : ℕ) (ζ : L₂), ζ ^ (l ^ a) = 1 → g ζ = ζ)
    (hF₁ : ∀ (g : L₁ ≃ₐ[F₁] L₁) (a : ℕ) (ζ : L₁), ζ ^ (l ^ a) = 1 → g ζ = ζ)
    (hD₂ : ∀ (f : L₂) (a : ℕ), ∃ y : L₂, y ^ (l ^ a) = f)
    (S : Subgroup (L₂ ≃ₐ[F₂] L₂)) (a : ℕ) (f : L₂) (hf : f ∈ IntermediateField.fixedField S)
    (hf0 : f ≠ 0) :
    ∃ f' ∈ IntermediateField.fixedField (S.map al.toMulEquiv.toMonoidHom),
      AbstractKummerRelation (l := l) al z z' S a f f' := by
  have hn : 0 < l ^ a := pow_pos hl.pos a
  obtain ⟨y, hyf⟩ := hD₂ f a
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hyf
    exact hf0 hyf.symm
  have hyT : ∀ g ∈ S, g (y ^ (l ^ a)) = y ^ (l ^ a) := by
    intro g hg
    rw [hyf]
    exact (IntermediateField.mem_fixedField_iff _ f).1 hf g hg
  obtain ⟨y', hy'0, hrel, hfix⟩ := exists_root_kummer_character_transport al S hn (hz a) (hz' a)
    (fun g _ => hF₂ g a _ (hz a).pow_eq_one) (fun g _ => hF₁ (al g) a _ (hz' a).pow_eq_one)
    hy0 hyT
  refine ⟨y' ^ (l ^ a), ?_, hf0, pow_ne_zero _ hy'0, ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    rintro σ ⟨g, hg, rfl⟩
    exact hfix g hg
  · intro g hg y₀ y₀' h₀ h₀' i hi
    rw [← hyf] at h₀
    have e1 : g y = z a ^ i * y := (apply_eq_mul_iff_of_pow_eq hn g hy0 h₀ (fun ζ hζ => hF₂ g a ζ hζ)).1 hi
    exact (apply_eq_mul_iff_of_pow_eq hn (al g) hy'0 h₀' (fun ζ hζ => hF₁ (al g) a ζ hζ)).2 (hrel g hg i e1)

theorem exists_abstractKummerRelation_left [Algebra.IsIntegral F₁ L₁] (al : (L₂ ≃ₐ[F₂] L₂) ≃ₜ* (L₁ ≃ₐ[F₁] L₁))
    (hl : l.Prime) (z : ℕ → L₂) (z' : ℕ → L₁)
    (hz : ∀ a, IsPrimitiveRoot (z a) (l ^ a)) (hz' : ∀ a, IsPrimitiveRoot (z' a) (l ^ a))
    (hF₂ : ∀ (g : L₂ ≃ₐ[F₂] L₂) (a : ℕ) (ζ : L₂), ζ ^ (l ^ a) = 1 → g ζ = ζ)
    (hF₁ : ∀ (g : L₁ ≃ₐ[F₁] L₁) (a : ℕ) (ζ : L₁), ζ ^ (l ^ a) = 1 → g ζ = ζ)
    (hD₁ : ∀ (f : L₁) (a : ℕ), ∃ y : L₁, y ^ (l ^ a) = f)
    (S : Subgroup (L₂ ≃ₐ[F₂] L₂)) (a : ℕ) (f' : L₁)
    (hf' : f' ∈ IntermediateField.fixedField (S.map al.toMulEquiv.toMonoidHom)) (hf0 : f' ≠ 0) :
    ∃ f ∈ IntermediateField.fixedField S, AbstractKummerRelation (l := l) al z z' S a f f' := by
  have hn : 0 < l ^ a := pow_pos hl.pos a
  obtain ⟨y', hyf⟩ := hD₁ f' a
  have hy0 : y' ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hyf
    exact hf0 hyf.symm
  set T := S.map al.toMulEquiv.toMonoidHom with hTdef
  have hP : ∀ σ, σ ∈ T → al.symm σ ∈ S := by
    rintro σ ⟨g, hg, rfl⟩
    show al.symm (al g) ∈ _
    rw [al.symm_apply_apply]
    exact hg
  have hyT : ∀ σ ∈ T, σ (y' ^ (l ^ a)) = y' ^ (l ^ a) := by
    intro σ hσ
    rw [hyf]
    exact (IntermediateField.mem_fixedField_iff _ f').1 hf' σ hσ
  obtain ⟨y, hy'0, hrel, hfix⟩ := exists_root_kummer_character_transport al.symm T hn (hz' a) (hz a)
    (fun σ _ => hF₁ σ a _ (hz' a).pow_eq_one) (fun σ _ => hF₂ _ a _ (hz a).pow_eq_one)
    hy0 hyT
  have hmem : ∀ g ∈ S, al g ∈ T := fun g hg => ⟨g, hg, rfl⟩
  refine ⟨y ^ (l ^ a), ?_, pow_ne_zero _ hy'0, hf0, ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have := hfix (al g) (hmem g hg)
    rwa [al.symm_apply_apply] at this
  · intro g hg y₀ y₀' h₀ h₀' i hi
    rw [← hyf] at h₀'
    have e1 : g y = z a ^ i * y := (apply_eq_mul_iff_of_pow_eq hn g hy'0 h₀ (fun ζ hζ => hF₂ g a ζ hζ)).1 hi
    have hfg : al g (y' ^ (l ^ a)) = y' ^ (l ^ a) := hyT _ (hmem g hg)
    obtain ⟨j, hj⟩ := exists_apply_eq_primitiveRoot_pow_mul hn (hz' a) hy0 (al g) hfg
    have e2 := hrel (al g) (hmem g hg) j hj
    rw [al.symm_apply_apply] at e2
    have e3 : z a ^ i = z a ^ j := mul_right_cancel₀ hy'0 (e1.symm.trans e2)
    have e4 : z' a ^ i = z' a ^ j := pow_transfer hn (hz a) (hz' a) e3
    apply (apply_eq_mul_iff_of_pow_eq hn (al g) hy0 h₀' (fun ζ hζ => hF₁ (al g) a ζ hζ)).2
    rw [hj, e4]

end

end G
end PadicSections
