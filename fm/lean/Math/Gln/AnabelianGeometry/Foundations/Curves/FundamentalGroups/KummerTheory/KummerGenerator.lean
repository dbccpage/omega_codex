import Mathlib

noncomputable section

namespace PadicSections
namespace K
namespace KummerGeneratorOfCharacter

variable {F : Type} [Field F]

def chi (n : ℕ) [NeZero n] (u : Fˣ) (hu : u ^ n = 1) : Multiplicative (ZMod n) →* Fˣ where
  toFun a := u ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) n]
    rw [pow_add, pow_mul, hu, one_pow, mul_one]

theorem chi_apply (n : ℕ) [NeZero n] (u : Fˣ) (hu : u ^ n = 1) (a : Multiplicative (ZMod n)) :
    chi n u hu a = u ^ (Multiplicative.toAdd a).val := rfl

theorem h90 {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
    (f : (L ≃ₐ[F] L) → Fˣ) (hf : ∀ g h, f (g * h) = f g * f h) :
    ∃ β : Lˣ, ∀ g : L ≃ₐ[F] L, g (β : L) = algebraMap F L (f g : F) * β := by
  let f' : (L ≃ₐ[F] L) → Lˣ := fun g => Units.map (algebraMap F L : F →* L) (f g)
  have hcoc : groupCohomology.IsMulCocycle₁ f' := by
    intro g h
    ext
    simp only [f', AlgEquiv.smul_units_def, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      hf, map_mul, AlgEquiv.commutes]
    ring
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f' hcoc
  refine ⟨β, fun g => ?_⟩
  have h1 := congrArg (fun x : Lˣ => (x : L)) (hβ g)
  simp only [AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map,
    MonoidHom.coe_coe, f'] at h1
  rw [← h1, div_mul_cancel₀ _ β.ne_zero]

variable {M : Type} [Field M] [Algebra F M]

open IntermediateField in
theorem res_eq_imp [IsGalois F M] {n : ℕ} (φ : (M ≃ₐ[F] M) →* Multiplicative (ZMod n))
    (hφ : IsClosed (φ.ker : Set (M ≃ₐ[F] M))) [Normal F (fixedField φ.ker)]
    (σ σ' : M ≃ₐ[F] M)
    (h : AlgEquiv.restrictNormalHom (fixedField φ.ker) σ =
      AlgEquiv.restrictNormalHom (fixedField φ.ker) σ') : φ σ = φ σ' := by
  have hfix : (fixedField φ.ker).fixingSubgroup = φ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨φ.ker, hφ⟩
  have hk : σ'⁻¹ * σ ∈ (AlgEquiv.restrictNormalHom (fixedField φ.ker)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rw [IntermediateField.restrictNormalHom_ker, hfix, MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one] at hk
  exact hk.symm

open IntermediateField in
theorem kummer_root [IsGalois F M] (n : ℕ) [NeZero n] (ζ : F) (hζ : ζ ^ n = 1)
    (φ : (M ≃ₐ[F] M) →* Multiplicative (ZMod n)) (hφ : IsOpen (φ.ker : Set (M ≃ₐ[F] M))) :
    ∃ w : M, w ≠ 0 ∧ ∀ σ : M ≃ₐ[F] M,
      σ w = algebraMap F M (ζ ^ (Multiplicative.toAdd (φ σ)).val) * w := by
  have hc : IsClosed (φ.ker : Set (M ≃ₐ[F] M)) := Subgroup.isClosed_of_isOpen _ hφ
  have : φ.ker.Normal := φ.normal_ker
  have : IsGalois F (fixedField φ.ker) := IsGalois.of_fixedField_normal_subgroup φ.ker
  have hfix : (fixedField φ.ker).fixingSubgroup = φ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨φ.ker, hc⟩
  have : FiniteDimensional F (fixedField φ.ker) :=
    (InfiniteGalois.isOpen_iff_finite (fixedField φ.ker)).1 (by
      change IsOpen ((fixedField φ.ker).fixingSubgroup : Set (M ≃ₐ[F] M))
      rw [hfix]; exact hφ)
  have hsurj := AlgEquiv.restrictNormalHom_surjective (F := F) (E := M) (K₁ := fixedField φ.ker)
  set res := AlgEquiv.restrictNormalHom (F := F) (K₁ := M) (fixedField φ.ker) with hres
  set s := Function.surjInv hsurj with hs
  have hn0 : n ≠ 0 := NeZero.ne n
  set u : Fˣ := Units.ofPowEqOne ζ n hζ hn0 with hu
  have hun : u ^ n = 1 := by ext; simp [hu]
  set c := chi n u hun with hcdef
  have hsφ : ∀ σ, φ (s (res σ)) = φ σ := fun σ =>
    res_eq_imp φ hc _ _ (Function.surjInv_eq hsurj (res σ))
  have hmulφ : ∀ g h, φ (s (g * h)) = φ (s g) * φ (s h) := by
    intro g h
    rw [← map_mul]
    apply res_eq_imp φ hc
    rw [map_mul, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj]
  let f : ((fixedField φ.ker) ≃ₐ[F] (fixedField φ.ker)) → Fˣ := fun τ => c (φ (s τ))
  have hf : ∀ g h, f (g * h) = f g * f h := fun g h => by simp only [f, hmulφ, map_mul]
  obtain ⟨β, hβ⟩ := h90 f hf
  refine ⟨((β : fixedField φ.ker) : M), by simp, fun σ => ?_⟩
  have h1 := congrArg (fun x : fixedField φ.ker => (x : M)) (hβ (res σ))
  simp only [f] at h1
  rw [hsφ σ, hres, AlgEquiv.restrictNormalHom_apply] at h1
  rw [h1]
  simp [hcdef, chi_apply, hu]

theorem pow_mem [IsGalois F M] (n : ℕ) (ζ : F) (hζ : ζ ^ n = 1) (e : (M ≃ₐ[F] M) → ℕ) (w : M)
    (hw : ∀ σ : M ≃ₐ[F] M, σ w = algebraMap F M (ζ ^ e σ) * w) :
    ∃ h : F, w ^ n = algebraMap F M h := by
  obtain ⟨h, hh⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (w ^ n)).2 fun σ => by
    rw [map_pow, hw σ, mul_pow, ← map_pow, ← pow_mul, mul_comm (e σ), pow_mul, hζ, one_pow,
      map_one, one_mul]
  exact ⟨h, hh.symm⟩

end KummerGeneratorOfCharacter
end K
end PadicSections

end
