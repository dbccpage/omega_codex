import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.CharacterTransport

namespace PadicSections
namespace G

theorem div_pow_eq_one_of_pow_eq {F : Type} [Field F] {n : ℕ} {y y₀ : F} (hy : y ≠ 0) (h : y₀ ^ n = y ^ n) :
    (y₀ / y) ^ n = 1 ∧ y₀ = (y₀ / y) * y := by
  refine ⟨?_, (div_mul_cancel₀ _ hy).symm⟩
  rw [div_pow, h, div_self (pow_ne_zero _ hy)]

theorem apply_eq_mul_iff_of_pow_eq {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} (hn : 0 < n) (g : L ≃ₐ[K] L)
    {y y₀ c : L} (hy : y ≠ 0) (h : y₀ ^ n = y ^ n)
    (hfix : ∀ ζ : L, ζ ^ n = 1 → g ζ = ζ) : g y₀ = c * y₀ ↔ g y = c * y := by
  obtain ⟨h1, h2⟩ := div_pow_eq_one_of_pow_eq hy h
  have hζ0 : y₀ / y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at h1
    exact zero_ne_one h1
  rw [h2, map_mul, hfix _ h1]
  constructor
  · intro e
    have : y₀ / y * g y = y₀ / y * (c * y) := by rw [e]; ring
    exact mul_left_cancel₀ hζ0 this
  · intro e
    rw [e]; ring

theorem kummerRelationTotalSecondToFirst_of (hG : MaxProLIsGalois) (hD : MaxProLIsDivisible) (hC : CyclotomicCharacterPreserved) : KummerRelationTotalSecondToFirst := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al hH z z' hz hz' S hS a f hf hf0
  have hn : 0 < l ^ a := pow_pos hH.1.pos a
  obtain ⟨H, -, rfl⟩ := hS
  obtain ⟨y, hyf⟩ := hD l ka₂ K₂ hH.1 hH.2.2.1 f a
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hyf
    exact hf0 hyf.symm
  have hD2 : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, ∀ ζ : M ka₂ K₂ l, ζ ^ (l ^ a) = 1 → g ζ = ζ :=
    fun g hg ζ hζ => geometricSubgroup_fixes_rootOfUnity hH.1 hH.2.2.1 a g hg.2 ζ hζ
  have hD1 : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, ∀ ζ : M ka₁ K₁ l, ζ ^ (l ^ a) = 1 → al g ζ = ζ :=
    fun g hg ζ hζ => geometricSubgroup_fixes_rootOfUnity hH.1 hH.2.1 a (al g) ((mem_delta_iff_map_mem_delta al hH g).1 hg.2) ζ hζ
  have hyT : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, g (y ^ (l ^ a)) = y ^ (l ^ a) := by
    intro g hg
    rw [hyf]
    exact (IntermediateField.mem_fixedField_iff _ f).1 hf g hg
  obtain ⟨y', hy'0, hrel, hfix⟩ := exists_root_kummer_character_transport al (H ⊓ Delta ka₂ K₂ l) hn (hz a).1 (hz' a).1
    (fun g hg => hD2 g hg _ (hz a).1.pow_eq_one) (fun g hg => hD1 g hg _ (hz' a).1.pow_eq_one)
    hy0 hyT
  refine ⟨y' ^ (l ^ a), ?_, hf0, pow_ne_zero _ hy'0, ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    rintro σ ⟨g, hg, rfl⟩
    exact hfix g hg
  · intro g hg y₀ y₀' h₀ h₀' i hi
    rw [← hyf] at h₀
    have e1 : g y = z a ^ i * y := (apply_eq_mul_iff_of_pow_eq hn g hy0 h₀ (hD2 g hg)).1 hi
    exact (apply_eq_mul_iff_of_pow_eq hn (al g) hy'0 h₀' (hD1 g hg)).2 (hrel g hg i e1)

theorem kummerRelationTotalSecondToFirst'_of (hG : MaxProLIsGalois) (hD : MaxProLIsDivisible) (hC : CyclotomicCharacterPreserved) : KummerRelationTotalFirstToSecond := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al hH z z' hz hz' S hS a f' hf' hf0
  have hn : 0 < l ^ a := pow_pos hH.1.pos a
  obtain ⟨H, -, rfl⟩ := hS
  obtain ⟨y', hyf⟩ := hD l ka₁ K₁ hH.1 hH.2.1 f' a
  have hy0 : y' ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hyf
    exact hf0 hyf.symm
  have hD2 : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, ∀ ζ : M ka₂ K₂ l, ζ ^ (l ^ a) = 1 → g ζ = ζ :=
    fun g hg ζ hζ => geometricSubgroup_fixes_rootOfUnity hH.1 hH.2.2.1 a g hg.2 ζ hζ
  have hD1 : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, ∀ ζ : M ka₁ K₁ l, ζ ^ (l ^ a) = 1 → al g ζ = ζ :=
    fun g hg ζ hζ => geometricSubgroup_fixes_rootOfUnity hH.1 hH.2.1 a (al g) ((mem_delta_iff_map_mem_delta al hH g).1 hg.2) ζ hζ
  have hP : ∀ σ, σ ∈ partner al (H ⊓ Delta ka₂ K₂ l) → al.symm σ ∈ H ⊓ Delta ka₂ K₂ l := by
    rintro σ ⟨g, hg, rfl⟩
    show al.symm (al g) ∈ _
    rw [al.symm_apply_apply]
    exact hg
  have hyT : ∀ σ ∈ partner al (H ⊓ Delta ka₂ K₂ l), σ (y' ^ (l ^ a)) = y' ^ (l ^ a) := by
    intro σ hσ
    rw [hyf]
    exact (IntermediateField.mem_fixedField_iff _ f').1 hf' σ hσ
  obtain ⟨y, hy'0, hrel, hfix⟩ := exists_root_kummer_character_transport al.symm (partner al (H ⊓ Delta ka₂ K₂ l)) hn
    (hz' a).1 (hz a).1
    (fun σ hσ => by
      have := hD1 _ (hP σ hσ) _ (hz' a).1.pow_eq_one
      rwa [al.apply_symm_apply] at this)
    (fun σ hσ => hD2 _ (hP σ hσ) _ (hz a).1.pow_eq_one)
    hy0 hyT
  have hmem : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, al g ∈ partner al (H ⊓ Delta ka₂ K₂ l) :=
    fun g hg => ⟨g, hg, rfl⟩
  refine ⟨y ^ (l ^ a), ?_, pow_ne_zero _ hy'0, hf0, ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have := hfix (al g) (hmem g hg)
    rwa [al.symm_apply_apply] at this
  · intro g hg y₀ y₀' h₀ h₀' i hi
    rw [← hyf] at h₀'
    have e1 : g y = z a ^ i * y := (apply_eq_mul_iff_of_pow_eq hn g hy'0 h₀ (hD2 g hg)).1 hi
    have hfg : al g (y' ^ (l ^ a)) = y' ^ (l ^ a) := hyT _ (hmem g hg)
    obtain ⟨j, hj⟩ := exists_apply_eq_primitiveRoot_pow_mul hn (hz' a).1 hy0 (al g) hfg
    have e2 := hrel (al g) (hmem g hg) j hj
    rw [al.symm_apply_apply] at e2
    have e3 : z a ^ i = z a ^ j := mul_right_cancel₀ hy'0 (e1.symm.trans e2)
    have e4 : z' a ^ i = z' a ^ j := pow_transfer hn (hz a).1 (hz' a).1 e3
    apply (apply_eq_mul_iff_of_pow_eq hn (al g) hy0 h₀' (hD1 g hg)).2
    rw [hj, e4]

end G
end PadicSections
