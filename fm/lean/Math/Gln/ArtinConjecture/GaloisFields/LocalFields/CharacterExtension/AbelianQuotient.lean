import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.charExt

theorem root_ex (z : ℂˣ) {n : ℤ} (hn : n ≠ 0) : ∃ y : ℂˣ, y ^ n = z := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hk : 0 < k := by omega
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) hk
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hy
      exact z.ne_zero hy.symm
    refine ⟨Units.mk0 y hy0, ?_⟩
    ext
    simp [hy]
  · have hk : 0 < k := by omega
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((z⁻¹ : ℂˣ) : ℂ) hk
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hy
      exact (z⁻¹).ne_zero hy.symm
    refine ⟨Units.mk0 y hy0, ?_⟩
    have h1 : (Units.mk0 y hy0) ^ k = z⁻¹ := by ext; simp [hy]
    rw [zpow_neg, zpow_natCast, h1, inv_inv]

instance divC : DivisibleBy (Additive ℂˣ) ℤ :=
  divisibleByOfSMulRightSurj (Additive ℂˣ) ℤ fun {n} hn x => by
    obtain ⟨y, hy⟩ := root_ex (Additive.toMul x) hn
    exact ⟨Additive.ofMul y, by
      show Additive.ofMul (y ^ n) = x
      rw [hy]; rfl⟩

theorem ext_char {G R : Type} [Group G] [Group R] (N : Subgroup G)
    (hN : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N) (π : R →* G) (ψ : R →* ℂˣ)
    (hψ : ∀ r, π r ∈ N → ψ r = 1) :
    ∃ χ : G →* ℂˣ, (∀ g ∈ N, χ g = 1) ∧ ∀ r, χ (π r) = ψ r := by
  have hNn : N.Normal := ⟨fun n hn g => by
    have := N.mul_mem (hN g n) hn
    simpa [mul_assoc] using this⟩
  letI : CommGroup (G ⧸ N) :=
    { (inferInstance : Group (G ⧸ N)) with
      mul_comm := fun x y => by
        induction x using QuotientGroup.induction_on with
        | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have := hN b a
        have e : (a * b)⁻¹ * (b * a) = (b⁻¹ * a⁻¹ * b * a) := by group
        rw [e]
        have h2 := hN b⁻¹ a⁻¹
        simpa using h2 }
  let φ : R →* G ⧸ N := (QuotientGroup.mk' N).comp π
  have hk : φ.ker ≤ ψ.ker := fun r hr => by
    rw [MonoidHom.mem_ker] at hr ⊢
    apply hψ
    simpa [φ, QuotientGroup.eq_one_iff] using hr
  let ψ₀ : φ.range →* ℂˣ := (QuotientGroup.lift φ.ker ψ hk).comp (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
  have hψ₀ : ∀ r, ψ₀ (φ.rangeRestrict r) = ψ r := fun r => by
    have : (QuotientGroup.quotientKerEquivRange φ).symm (φ.rangeRestrict r) = (r : R ⧸ φ.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [ψ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, QuotientGroup.lift_mk]
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible (Additive ℂˣ))
    (MonoidHom.toAdditive φ.range.subtype) (fun a b hab =>
      Additive.toMul.injective (Subtype.val_injective (congrArg Additive.toMul hab))) (MonoidHom.toAdditive ψ₀)
  refine ⟨(MonoidHom.toAdditive.symm h).comp (QuotientGroup.mk' N), fun g hg => ?_, fun r => ?_⟩
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg, map_one]
  · have := DFunLike.congr_fun hh (Additive.ofMul (φ.rangeRestrict r))
    rw [← hψ₀ r]
    exact this

end ArtinGaloisProofs.charExt
