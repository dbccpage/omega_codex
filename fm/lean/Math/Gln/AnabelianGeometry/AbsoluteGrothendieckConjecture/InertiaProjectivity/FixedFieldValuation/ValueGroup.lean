import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.FixedFieldValuation.PthRootNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicReduction.IrreducibleReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MaximalUnramifiedNorm.Norm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_maxUnramified_of_fixed_by_inertia (a : PadicAlgebraicClosure p) (ha : ∀ σ : padicInertiaSubgroup p, (σ : padicAbsGaloisGroup p) a = a) :
    a ∈ maxUnramified p := by
  have h := InfiniteGalois.fixedField_fixingSubgroup (maxUnramified p)
  have hmem : a ∈ IntermediateField.fixedField (maxUnramified p).fixingSubgroup := by
    intro σ
    exact ha σ
  rw [h] at hmem
  exact hmem

theorem inertia_apply_eq_of_mk_eq {H : Subgroup (padicInertiaSubgroup p)} {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H) {a b : padicInertiaSubgroup p}
    (hab : (QuotientGroup.mk a : padicInertiaSubgroup p ⧸ H) = QuotientGroup.mk b) :
    (b : padicAbsGaloisGroup p) x = (a : padicAbsGaloisGroup p) x := by
  have h := QuotientGroup.eq.1 hab
  have e : b = a * (a⁻¹ * b) := (mul_inv_cancel_left a b).symm
  rw [e, Subgroup.coe_mul, AlgEquiv.mul_apply, hx _ h]

theorem finite_inertia_quotient_of_isOpen (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    Finite (padicInertiaSubgroup p ⧸ H) :=
  Subgroup.quotient_finite_of_isOpen H hH

def cosetNorm (H : Subgroup (padicInertiaSubgroup p)) [Fintype (padicInertiaSubgroup p ⧸ H)] (x : PadicAlgebraicClosure p) : PadicAlgebraicClosure p :=
  ∏ q : padicInertiaSubgroup p ⧸ H, ((Quotient.out q : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x

theorem cosetNorm_fix (H : Subgroup (padicInertiaSubgroup p)) [Fintype (padicInertiaSubgroup p ⧸ H)] {x : PadicAlgebraicClosure p}
    (hx : x ∈ InertiaFixedElements₂ p H) (τ : padicInertiaSubgroup p) : (τ : padicAbsGaloisGroup p) (cosetNorm H x) = cosetNorm H x := by
  unfold cosetNorm
  rw [map_prod]
  have key : ∀ q : padicInertiaSubgroup p ⧸ H,
      (τ : padicAbsGaloisGroup p) (((Quotient.out q : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x)
        = ((Quotient.out (τ • q) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x := by
    intro q
    rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul]
    apply inertia_apply_eq_of_mk_eq hx
    rw [QuotientGroup.out_eq']
    nth_rewrite 1 [← QuotientGroup.out_eq' q]
    rfl
  simp_rw [key]
  exact Fintype.prod_equiv (MulAction.toPerm τ) _ _ (fun q => rfl)

theorem cosetNorm_norm (H : Subgroup (padicInertiaSubgroup p)) [Fintype (padicInertiaSubgroup p ⧸ H)] (x : PadicAlgebraicClosure p) :
    ‖cosetNorm H x‖ = ‖x‖ ^ Fintype.card (padicInertiaSubgroup p ⧸ H) := by
  unfold cosetNorm
  rw [norm_prod]
  simp only [isom_bar, Finset.prod_const, Finset.card_univ]

theorem exists_norm_pow_card_eq_zpow (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {x : PadicAlgebraicClosure p}
    (hx : x ∈ InertiaFixedElements₂ p H) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ Nat.card (padicInertiaSubgroup p ⧸ H) = (p : ℝ) ^ k := by
  have := finite_inertia_quotient_of_isOpen H hH
  let _ := Fintype.ofFinite (padicInertiaSubgroup p ⧸ H)
  have hK : cosetNorm H x ∈ maxUnramified p := mem_maxUnramified_of_fixed_by_inertia _ (cosetNorm_fix H hx)
  have h0 : cosetNorm H x ≠ 0 := by
    rw [← norm_ne_zero_iff, cosetNorm_norm]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hx0)
  obtain ⟨k, hk⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p) _ hK h0
  exact ⟨k, by rw [Nat.card_eq_fintype_card, ← cosetNorm_norm, hk]⟩

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
