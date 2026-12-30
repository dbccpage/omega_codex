import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.Additivity
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.SplittingField

noncomputable section

namespace PadicSections
namespace G
namespace KummerPairingNondegenerate

open B V K UnramifiedGaloisCover KummerValueOnTorsion KummerPairingAdditive KummerSplittingField Polynomial

attribute [local instance] Classical.propDecidable

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]
variable {n : ℕ} [NeZero n] [Fintype (Pic0Tors k F n)]

abbrev KummerRootField₂ (f : Pic0Tors k F n → F) : IntermediateField F Om :=
  IntermediateField.adjoin F ((kummerPolynomial n f).rootSet Om)

theorem r_mem (f : Pic0Tors k F n → F) (r : Pic0Tors k F n → Om)
    (hr : ∀ x, r x ^ n = algebraMap F Om (f x)) (x : Pic0Tors k F n) : r x ∈ KummerRootField₂ (Om := Om) f :=
  IntermediateField.subset_adjoin F _
    ((mem_kummerPolynomial_rootSet (Nat.pos_of_ne_zero (NeZero.ne n)) f (r x)).2 ⟨x, hr x⟩)

theorem root_form {ζ : k} (hζ : IsPrimitiveRoot ζ n) (f : Pic0Tors k F n → F)
    (r : Pic0Tors k F n → Om) (hr : ∀ x, r x ^ n = algebraMap F Om (f x)) (hf : ∀ x, f x ≠ 0)
    {y : Om} (hy : y ∈ (kummerPolynomial n f).rootSet Om) :
    ∃ x, ∃ i : ℕ, y = algebraMap F Om (algebraMap k F ζ) ^ i * r x := by
  obtain ⟨x, hx⟩ := (mem_kummerPolynomial_rootSet (Nat.pos_of_ne_zero (NeZero.ne n)) f y).1 hy
  have hr0 : r x ≠ 0 := r_ne (hf x) (hr x)
  have hw : (y / r x) ^ n = 1 := by
    rw [div_pow, hx, ← hr x, div_self (pow_ne_zero _ hr0)]
  have hζ' : IsPrimitiveRoot (algebraMap F Om (algebraMap k F ζ)) n :=
    hζ.map_of_injective ((algebraMap F Om).comp (algebraMap k F)).injective
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
  exact ⟨x, i, by rw [hi, div_mul_cancel₀ _ hr0]⟩

theorem fix_of {ζ : k} (hζ : IsPrimitiveRoot ζ n) (f : Pic0Tors k F n → F)
    (r : Pic0Tors k F n → Om) (hr : ∀ x, r x ^ n = algebraMap F Om (f x)) (hf : ∀ x, f x ≠ 0)
    (σ : Om ≃ₐ[F] Om) (h : ∀ x, σ (r x) = r x) : ∀ z : KummerRootField₂ (Om := Om) f, σ z = z := by
  have hext : ((σ : Om →ₐ[F] Om).comp (KummerRootField₂ (Om := Om) f).val) = (KummerRootField₂ (Om := Om) f).val := by
    apply IntermediateField.adjoin_algHom_ext F
    intro y hy
    obtain ⟨x, i, rfl⟩ := root_form hζ f r hr hf hy
    show σ (algebraMap F Om (algebraMap k F ζ) ^ i * r x) = algebraMap F Om (algebraMap k F ζ) ^ i * r x
    rw [map_mul, map_pow, AlgEquiv.commutes, h x]
  intro z
  exact AlgHom.congr_fun hext z

end KummerPairingNondegenerate
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerPairingNondegenerate

open B V K UnramifiedGaloisCover KummerValueOnTorsion KummerPairingAdditive KummerSplittingField Polynomial

attribute [local instance] Classical.propDecidable

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]
variable {n : ℕ} [NeZero n] [Fintype (Pic0Tors k F n)]

theorem E_split [IsAlgClosed Om] (f : Pic0Tors k F n → F) :
    IsSplittingField F (KummerRootField₂ (Om := Om) f) (kummerPolynomial n f) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

theorem E_fin [IsAlgClosed Om] (f : Pic0Tors k F n → F) : FiniteDimensional F (KummerRootField₂ (Om := Om) f) := by
  have := E_split (Om := Om) f
  exact IsSplittingField.finiteDimensional _ (kummerPolynomial n f)

theorem E_gal [IsAlgClosed Om] (f : Pic0Tors k F n → F) (hn : (n : F) ≠ 0) (hf : ∀ x, f x ≠ 0) :
    IsGalois F (KummerRootField₂ (Om := Om) f) := by
  have := E_split (Om := Om) f
  exact IsGalois.of_separable_splitting_field (kummerPolynomial_sep hn f hf)

variable [IsAlgClosed k] [IsAlgClosed Om]

theorem fix_iff (hF : IsFunField k F) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (D : Pic0Tors k F n → DegreeZeroDivisors k F) (f : Pic0Tors k F n → F) (r : Pic0Tors k F n → Om)
    (hD : ∀ x, (QuotientAddGroup.mk (D x) : PicardZero k F) = (x : PicardZero k F)) (hf : ∀ x, f x ≠ 0)
    (hfD : ∀ x, IsDivOf k F (f x) (n • (D x : HDiv k F)))
    (hr : ∀ x, r x ^ n = algebraMap F Om (f x)) (σ : Om ≃ₐ[F] Om) :
    kp hF hζ σ = 0 ↔ ∀ z : KummerRootField₂ (Om := Om) f, σ z = z := by
  constructor
  · intro h
    apply fix_of hζ f r hr hf σ
    intro x
    exact (kummerPairing_eq_zero_iff hF hζ σ x (D x) (f x) (r x) (hD x) (hf x) (hfD x) (hr x)).1
      (by rw [h]; rfl)
  · intro h
    ext x
    exact (kummerPairing_eq_zero_iff hF hζ σ x (D x) (f x) (r x) (hD x) (hf x) (hfD x) (hr x)).2
      (h ⟨r x, r_mem f r hr x⟩)

theorem kummerPairing_eq_of_agree_on_rootField (hF : IsFunField k F) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (D : Pic0Tors k F n → DegreeZeroDivisors k F) (f : Pic0Tors k F n → F) (r : Pic0Tors k F n → Om)
    (hD : ∀ x, (QuotientAddGroup.mk (D x) : PicardZero k F) = (x : PicardZero k F)) (hf : ∀ x, f x ≠ 0)
    (hfD : ∀ x, IsDivOf k F (f x) (n • (D x : HDiv k F)))
    (hr : ∀ x, r x ^ n = algebraMap F Om (f x)) (σ τ : Om ≃ₐ[F] Om)
    (h : ∀ z : KummerRootField₂ (Om := Om) f, σ z = τ z) : kp hF hζ σ = kp hF hζ τ := by
  ext x
  apply val_unique (F := F) (Om := Om) hζ (r_ne (hf x) (hr x))
  rw [← kummerPairing_apply_root hF hζ σ x (D x) (f x) (r x) (hD x) (hf x) (hfD x) (hr x),
    ← kummerPairing_apply_root hF hζ τ x (D x) (f x) (r x) (hD x) (hf x) (hfD x) (hr x)]
  exact h ⟨r x, r_mem f r hr x⟩

end KummerPairingNondegenerate
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerPairingNondegenerate

open B V K UnramifiedGaloisCover KummerValueOnTorsion KummerPairingAdditive KummerSplittingField Polynomial

attribute [local instance] Classical.propDecidable

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]
variable {n : ℕ} [NeZero n] [Fintype (Pic0Tors k F n)]

theorem div_root {f b : F} {D : HDiv k F} (hb : b ^ n = f) (hfD : IsDivOf k F f (n • D)) :
    IsDivOf k F b D := by
  intro V t ht
  have h := hfD V t ht
  rw [← hb, map_pow, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast] at h
  exact (pow_left_inj (NeZero.ne n)).1 h

variable [IsAlgClosed k] [IsAlgClosed Om] [Normal F Om]

theorem nondeg (hF : IsFunField k F) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (D : Pic0Tors k F n → DegreeZeroDivisors k F) (f : Pic0Tors k F n → F) (r : Pic0Tors k F n → Om)
    (hD : ∀ x, (QuotientAddGroup.mk (D x) : PicardZero k F) = (x : PicardZero k F)) (hf : ∀ x, f x ≠ 0)
    (hfD : ∀ x, IsDivOf k F (f x) (n • (D x : HDiv k F)))
    (hr : ∀ x, r x ^ n = algebraMap F Om (f x)) (hn : (n : F) ≠ 0) (x : Pic0Tors k F n)
    (h : ∀ σ : Om ≃ₐ[F] Om, kp hF hζ σ x = 0) : x = 0 := by
  have := E_fin (Om := Om) f
  have := E_gal (Om := Om) f hn hf
  set E := KummerRootField₂ (Om := Om) f
  have hfix : (⟨r x, r_mem f r hr x⟩ : E) ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro ψ _
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) Om ψ
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes σ E (⟨r x, r_mem f r hr x⟩ : E)
    have h2 := (kummerPairing_eq_zero_iff hF hζ σ x (D x) (f x) (r x) (hD x) (hf x) (hfD x) (hr x)).1 (h σ)
    exact h1.trans h2
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
  obtain ⟨b, hb⟩ := hfix
  have hb' : algebraMap F Om b = r x := congrArg Subtype.val hb
  have hbn : b ^ n = f x := by
    apply (algebraMap F Om).injective
    rw [map_pow, hb', hr x]
  have hdiv := div_root hbn (hfD x)
  have hb0 : b ≠ 0 := by rintro rfl; exact hf x (by rw [← hbn, zero_pow (NeZero.ne n)])
  have hmem : D x ∈ (Prin k F).addSubgroupOf (DegreeZeroDivisors k F) := by
    rw [AddSubgroup.mem_addSubgroupOf]; exact ⟨b, hb0, hdiv⟩
  have h0 : (x : PicardZero k F) = 0 := by
    rw [← hD x]; exact (QuotientAddGroup.eq_zero_iff _).2 hmem
  exact Subtype.ext h0

end KummerPairingNondegenerate
end G
end PadicSections
