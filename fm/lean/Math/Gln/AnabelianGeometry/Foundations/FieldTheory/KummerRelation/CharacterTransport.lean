import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Resolvent
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.GeometricSubgroup

namespace PadicSections
namespace G

theorem pow_transfer {R S : Type} [CommMonoid R] [CommMonoid S] {ζ : R} {ζ' : S} {n : ℕ}
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n) {i j : ℕ}
    (h : ζ ^ i = ζ ^ j) : ζ' ^ i = ζ' ^ j := by
  rw [pow_eq_pow_mod_of_pow_eq_one₈ hζ.pow_eq_one i, pow_eq_pow_mod_of_pow_eq_one₈ hζ.pow_eq_one j] at h
  have e : i % n = j % n := hζ.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  rw [pow_eq_pow_mod_of_pow_eq_one₈ hζ'.pow_eq_one i, pow_eq_pow_mod_of_pow_eq_one₈ hζ'.pow_eq_one j, e]

theorem exists_apply_eq_primitiveRoot_pow_mul {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} (hn : 0 < n)
    {ζ : L} (hζ : IsPrimitiveRoot ζ n) {y : L} (hy : y ≠ 0) (g : L ≃ₐ[K] L)
    (hg : g (y ^ n) = y ^ n) : ∃ i : ℕ, g y = ζ ^ i * y := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (g y / y) ^ n = 1 := by
    rw [div_pow, ← map_pow, hg, div_self (pow_ne_zero _ hy)]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hy]⟩

theorem exists_root_kummer_character_transport {K₁ L₁ K₂ L₂ : Type} [Field K₁] [Field L₁] [Algebra K₁ L₁] [Field K₂]
    [Field L₂] [Algebra K₂ L₂] [Algebra.IsIntegral K₂ L₂]
    (al : (L₂ ≃ₐ[K₂] L₂) ≃ₜ* (L₁ ≃ₐ[K₁] L₁)) (T : Subgroup (L₂ ≃ₐ[K₂] L₂)) {n : ℕ} (hn : 0 < n)
    {ζ : L₂} {ζ' : L₁} (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n)
    (hT : ∀ g ∈ T, g ζ = ζ) (hT' : ∀ g ∈ T, al g ζ' = ζ')
    {y : L₂} (hy : y ≠ 0) (hyT : ∀ g ∈ T, g (y ^ n) = y ^ n) :
    ∃ y' : L₁, y' ≠ 0 ∧ (∀ g ∈ T, ∀ i : ℕ, g y = ζ ^ i * y → al g y' = ζ' ^ i * y') ∧
      ∀ g ∈ T, al g (y' ^ n) = y' ^ n := by
  classical
  let e : (L₂ ≃ₐ[K₂] L₂) → ℕ := fun g => if h : ∃ i : ℕ, g y = ζ ^ i * y then h.choose else 0
  have he : ∀ g ∈ T, g y = ζ ^ e g * y := by
    intro g hg
    have h := exists_apply_eq_primitiveRoot_pow_mul hn hζ hy g (hyT g hg)
    simp only [e, dif_pos h]
    exact h.choose_spec
  have uniq : ∀ g ∈ T, ∀ i, g y = ζ ^ i * y → ζ' ^ e g = ζ' ^ i := by
    intro g hg i hi
    apply pow_transfer hn hζ hζ'
    have := (he g hg).symm.trans hi
    exact mul_right_cancel₀ hy this
  let T₁ : Subgroup (L₁ ≃ₐ[K₁] L₁) := T.map al.toMulEquiv.toMonoidHom
  have memT₁ : ∀ σ, σ ∈ T₁ ↔ al.symm σ ∈ T := by
    intro σ
    constructor
    · rintro ⟨g, hg, rfl⟩
      show al.symm (al g) ∈ T
      rw [al.symm_apply_apply]
      exact hg
    · intro h
      exact ⟨al.symm σ, h, al.apply_symm_apply σ⟩
  let c : (L₁ ≃ₐ[K₁] L₁) → L₁ := fun σ => ζ' ^ e (al.symm σ)
  have hζ'0 : ζ' ≠ 0 := hζ'.ne_zero hn.ne'
  have hc0 : ∀ σ ∈ T₁, c σ ≠ 0 := fun σ _ => pow_ne_zero _ hζ'0
  have hcm : ∀ σ ∈ T₁, ∀ τ ∈ T₁, c (σ * τ) = c σ * c τ := by
    intro σ hσ τ hτ
    rw [memT₁] at hσ hτ
    simp only [c, map_mul, ← pow_add]
    apply uniq _ (T.mul_mem hσ hτ)
    rw [AlgEquiv.mul_apply, he _ hτ, map_mul, map_pow, hT _ hσ, he _ hσ, pow_add]
    ring
  have hcf : ∀ σ ∈ T₁, ∀ τ ∈ T₁, σ (c τ) = c τ := by
    intro σ hσ τ _
    rw [memT₁] at hσ
    have h1 := hT' _ hσ
    simp only [ContinuousMulEquiv.apply_symm_apply] at h1
    simp only [c, map_pow, h1]
  have hopen : IsOpen ((fun σ => al.symm σ) ⁻¹' (MulAction.stabilizer (L₂ ≃ₐ[K₂] L₂) y : Set _)) :=
    (stabilizer_isOpen_of_isIntegral y).preimage al.symm.continuous
  have h1mem : al.symm 1 ∈ MulAction.stabilizer (L₂ ≃ₐ[K₂] L₂) y := by
    rw [map_one]; exact MulAction.mem_stabilizer_iff.2 (one_smul _ y)
  have hnhds := hopen.mem_nhds h1mem
  obtain ⟨E, hEf, hEs⟩ := (krullTopology_mem_nhds_one_iff K₁ L₁ _).1 hnhds
  have hE : ∀ σ ∈ T₁, (∀ x : E, σ (x : L₁) = x) → c σ = 1 := by
    intro σ hσ hfix
    rw [memT₁] at hσ
    have hs : σ ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hfix ⟨x, hx⟩
    have h2 : al.symm σ y = y := MulAction.mem_stabilizer_iff.1 (hEs hs)
    have := uniq _ hσ 0 (by rw [pow_zero, one_mul]; exact h2)
    simpa [c] using this
  obtain ⟨y', hy'0, hy'⟩ := exists_ne_zero_apply_eq_mul_resolvent T₁ c hc0 hcm hcf E hE
  refine ⟨y', hy'0, ?_, ?_⟩
  · intro g hg i hi
    have hg1 : al g ∈ T₁ := ⟨g, hg, rfl⟩
    rw [hy' _ hg1]
    show ζ' ^ e (al.symm (al g)) * y' = ζ' ^ i * y'
    rw [al.symm_apply_apply, uniq g hg i hi]
  · intro g hg
    have hg1 : al g ∈ T₁ := ⟨g, hg, rfl⟩
    rw [map_pow, hy' _ hg1, mul_pow, ← pow_mul, mul_comm _ n, pow_mul, hζ'.pow_eq_one, one_pow,
      one_mul]

end G
end PadicSections
