import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.Nondegeneracy
import Gln.AnabelianGeometry.Foundations.Curves.KummerPairing.HomomorphismCount

noncomputable section

namespace PadicSections
namespace G
namespace KummerPairingSurjective

open B V K UnramifiedGaloisCover KummerValueOnTorsion KummerPairingAdditive KummerSplittingField KummerPairingNondegenerate HomZModCardBound Polynomial

attribute [local instance] Classical.propDecidable

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]
variable {n : ℕ} [NeZero n] [Fintype (Pic0Tors k F n)]
variable [IsAlgClosed k] [IsAlgClosed Om] [Normal F Om]

theorem kummerPairing_one (hF : IsFunField k F) {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    kp (Om := Om) hF hζ 1 = 0 := by
  have h := kummerPairing_mul (Om := Om) hF hζ 1 1
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem kummerPairing_inv (hF : IsFunField k F) {ζ : k} (hζ : IsPrimitiveRoot ζ n) (σ : Om ≃ₐ[F] Om) :
    kp hF hζ σ⁻¹ = -kp hF hζ σ := by
  have h := kummerPairing_mul hF hζ σ⁻¹ σ
  rw [inv_mul_cancel, kummerPairing_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem tors (x : Pic0Tors k F n) : n • x = 0 := Subtype.ext (by
  rw [AddSubgroup.coe_nsmul]; exact x.2)

instance finHom : Finite (Pic0Tors k F n →+ ZMod n) :=
  Finite.of_injective (fun χ : Pic0Tors k F n →+ ZMod n => (χ : Pic0Tors k F n → ZMod n))
    DFunLike.coe_injective

def KummerPairingValues (hF : IsFunField k F) {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    AddSubgroup (Pic0Tors k F n →+ ZMod n) where
  carrier := {χ | ∃ σ : Om ≃ₐ[F] Om, kp hF hζ σ = χ}
  zero_mem' := ⟨1, kummerPairing_one hF hζ⟩
  add_mem' := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ⟨σ * τ, kummerPairing_mul hF hζ σ τ⟩
  neg_mem' := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ⁻¹, kummerPairing_inv hF hζ σ⟩

end KummerPairingSurjective
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerPairingSurjective

open B V K UnramifiedGaloisCover KummerValueOnTorsion KummerPairingAdditive KummerSplittingField KummerPairingNondegenerate HomZModCardBound Polynomial

attribute [local instance] Classical.propDecidable

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {Om : Type} [Field Om] [Algebra F Om]
variable {n : ℕ} [NeZero n] [Fintype (Pic0Tors k F n)]
variable [IsAlgClosed k] [IsAlgClosed Om] [Normal F Om]

theorem count (hF : IsFunField k F) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (D : Pic0Tors k F n → DegreeZeroDivisors k F) (f : Pic0Tors k F n → F) (r : Pic0Tors k F n → Om)
    (hD : ∀ x, (QuotientAddGroup.mk (D x) : PicardZero k F) = (x : PicardZero k F)) (hf : ∀ x, f x ≠ 0)
    (hfD : ∀ x, IsDivOf k F (f x) (n • (D x : HDiv k F)))
    (hr : ∀ x, r x ^ n = algebraMap F Om (f x)) (hn : (n : F) ≠ 0) :
    Module.finrank F (KummerRootField₂ (Om := Om) f) = Nat.card (Pic0Tors k F n) ∧
      Function.Surjective (kp (Om := Om) hF hζ) := by
  have := E_fin (Om := Om) f
  have := E_gal (Om := Om) f hn hf
  set E := KummerRootField₂ (Om := Om) f with hE
  choose lift hlift using AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) Om
  have hco : ∀ (ψ : E ≃ₐ[F] E) (z : E), (ψ z : Om) = lift ψ z := by
    intro ψ z
    conv_lhs => rw [← hlift ψ]
    exact AlgEquiv.restrictNormal_commutes (lift ψ) E z
  let Φ : (E ≃ₐ[F] E) → (Pic0Tors k F n →+ ZMod n) := fun ψ => kp hF hζ (lift ψ)
  have hΦσ : ∀ σ : Om ≃ₐ[F] Om, Φ (σ.restrictNormal E) = kp hF hζ σ := by
    intro σ
    apply kummerPairing_eq_of_agree_on_rootField hF hζ D f r hD hf hfD hr
    intro z
    rw [← hco]
    exact AlgEquiv.restrictNormal_commutes σ E z
  have hΦinj : Function.Injective Φ := by
    intro ψ ψ' h
    have h0 : kp hF hζ ((lift ψ')⁻¹ * lift ψ) = 0 := by
      rw [kummerPairing_mul, kummerPairing_inv]
      change -Φ ψ' + Φ ψ = 0
      rw [h, neg_add_cancel]
    have hfix := (fix_iff hF hζ D f r hD hf hfD hr _).1 h0
    ext z
    rw [hco, hco]
    have e1 := hfix z
    rw [AlgEquiv.mul_apply] at e1
    have e2 : lift ψ' ((lift ψ')⁻¹ (lift ψ z)) = lift ψ' z := by rw [e1]
    rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at e2
  have c1 : Nat.card (E ≃ₐ[F] E) ≤ Nat.card (Pic0Tors k F n →+ ZMod n) :=
    Nat.card_le_card_of_injective Φ hΦinj
  have c2 : Nat.card (Pic0Tors k F n →+ ZMod n) ≤ Nat.card (Pic0Tors k F n) := card_hom_le tors
  set Hs' := KummerPairingValues (Om := Om) hF hζ
  have : Finite (Hs' →+ ZMod n) :=
    Finite.of_injective (fun χ : Hs' →+ ZMod n => (χ : Hs' → ZMod n)) DFunLike.coe_injective
  let Ψ : Pic0Tors k F n → (Hs' →+ ZMod n) := fun x =>
    { toFun := fun χ => (χ : Pic0Tors k F n →+ ZMod n) x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hΨ : Function.Injective Ψ := by
    intro x y hxy
    have h1 : ∀ σ : Om ≃ₐ[F] Om, kp hF hζ σ x = kp hF hζ σ y := fun σ =>
      DFunLike.congr_fun hxy ⟨kp hF hζ σ, σ, rfl⟩
    have h2 := nondeg hF hζ D f r hD hf hfD hr hn (x - y) (fun σ => by rw [map_sub, h1, sub_self])
    exact sub_eq_zero.1 h2
  have c3 : Nat.card (Pic0Tors k F n) ≤ Nat.card (Hs' →+ ZMod n) :=
    Nat.card_le_card_of_injective Ψ hΨ
  have c4 : Nat.card (Hs' →+ ZMod n) ≤ Nat.card Hs' := by
    apply card_hom_le
    intro χ
    apply Subtype.ext
    ext x
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, AddMonoidHom.zero_apply]
    rw [AddMonoidHom.nsmul_apply, ← map_nsmul, tors, map_zero]
  have c5 : Nat.card Hs' ≤ Nat.card (E ≃ₐ[F] E) := by
    apply Nat.card_le_card_of_surjective (fun ψ => (⟨Φ ψ, lift ψ, rfl⟩ : Hs'))
    rintro ⟨χ, σ, rfl⟩
    exact ⟨σ.restrictNormal E, Subtype.ext (hΦσ σ)⟩
  have hcard : Nat.card (E ≃ₐ[F] E) = Nat.card (Pic0Tors k F n) := by omega
  refine ⟨(IsGalois.card_aut_eq_finrank F E).symm.trans hcard, ?_⟩
  have hbij := Function.Injective.bijective_of_nat_card_le hΦinj (by omega)
  intro χ
  obtain ⟨ψ, rfl⟩ := hbij.2 χ
  exact ⟨lift ψ, rfl⟩

end KummerPairingSurjective
end G
end PadicSections
