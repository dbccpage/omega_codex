import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveDivisorCountStatement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.RiemannRochSpaces

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

theorem dg_eq_deg_of_deg_one {k F : Type} [Field k] [Field F] [Algebra k F]
    (hdeg : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) : dg E = HDiv.deg E := by
  unfold dg HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [hdeg V]
  simp

noncomputable def RiemannRochSpacePush {k F : Type} [Field k] [Field F] [Algebra k F] (β : ConstantPreservingAut₃ k F)
    (D : HDiv k F) : LSp D ≃+ LSp (HDiv.push β D) where
  toFun f := ⟨β.σ f, PadicSections.V.mem_of_InL (PadicSections.O.inL_push_map β (PadicSections.V.inL_of_mem_LSp₂ f.2))⟩
  invFun g := ⟨(ConstantPreservingAut₃.inv β).σ g, by
    have h := PadicSections.O.inL_push_map (ConstantPreservingAut₃.inv β) (PadicSections.V.inL_of_mem_LSp₂ g.2)
    rw [PadicSections.O.divisor_push_inv_push₄] at h
    exact PadicSections.V.mem_of_InL h⟩
  left_inv f := by
    apply Subtype.ext
    change β.σ.symm (β.σ f) = f
    exact RingEquiv.symm_apply_apply _ _
  right_inv g := by
    apply Subtype.ext
    change β.σ (β.σ.symm g) = g
    exact RingEquiv.apply_symm_apply _ _
  map_add' f g := by
    apply Subtype.ext
    change β.σ ((f : F) + g) = β.σ f + β.σ g
    exact map_add _ _ _

theorem finrank_riemannRochSpace_push {k F : Type} [Field k] [Field F] [Algebra k F] (β : ConstantPreservingAut₃ k F)
    (D : HDiv k F) : Module.finrank k (LSp (HDiv.push β D)) = Module.finrank k (LSp D) := by
  let i : k → k := fun c => Classical.choose (β.keep c)
  have hi : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (i c) := fun c =>
    Classical.choose_spec (β.keep c)
  have hinj : Function.Injective i := by
    intro a b hab
    apply (algebraMap k F).injective
    apply β.σ.injective
    rw [hi, hi, hab]
  have hsurj : Function.Surjective i := by
    intro c
    obtain ⟨c0, hc0⟩ := β.keep_symm c
    refine ⟨c0, (algebraMap k F).injective ?_⟩
    rw [← hi, ← hc0]
    exact RingEquiv.apply_symm_apply _ _
  have hc : ∀ (c : k) (f : LSp D), RiemannRochSpacePush β D (c • f) = i c • RiemannRochSpacePush β D f := by
    intro c f
    apply Subtype.ext
    change β.σ (c • (f : F)) = i c • β.σ f
    rw [Algebra.smul_def, map_mul, hi, ← Algebra.smul_def]
  have h := rank_eq_of_equiv_equiv i (RiemannRochSpacePush β D) ⟨hinj, hsurj⟩ hc
  exact (congrArg Cardinal.toNat h).symm

theorem finrank_LSp_le_of_sub_mem_prin {k F : Type} [Field k] [Field F] [Algebra k F]
    (hfin : ∀ D : HDiv k F, FiniteDimensional k (LSp D)) {A B : HDiv k F} (h : A - B ∈ Prin k F) :
    Module.finrank k (LSp A) ≤ Module.finrank k (LSp B) := by
  obtain ⟨u, hu0, hu⟩ := h
  have hmem : ∀ f : LSp A, u * (f : F) ∈ LSp B := by
    intro f
    have := PadicSections.O.inL_sub_mul_of_inL_of_isDivOf (PadicSections.V.inL_of_mem_LSp₂ f.2) hu
    rw [sub_sub_cancel] at this
    exact PadicSections.V.mem_of_InL this
  let φ : LSp A →ₗ[k] LSp B :=
    { toFun := fun f => ⟨u * f, hmem f⟩
      map_add' := fun f g => Subtype.ext (by simp [mul_add])
      map_smul' := fun c f => Subtype.ext (by simp) }
  have hφ : Function.Injective φ := by
    intro f g hfg
    have := congrArg Subtype.val hfg
    exact Subtype.ext (mul_left_cancel₀ hu0 this)
  have := hfin B
  exact LinearMap.finrank_le_finrank_of_injective hφ

theorem finrank_LSp_eq_of_sub_mem_prin {k F : Type} [Field k] [Field F] [Algebra k F]
    (hfin : ∀ D : HDiv k F, FiniteDimensional k (LSp D)) {A B : HDiv k F} (h : A - B ∈ Prin k F) :
    Module.finrank k (LSp A) = Module.finrank k (LSp B) := by
  refine le_antisymm (finrank_LSp_le_of_sub_mem_prin hfin h) (finrank_LSp_le_of_sub_mem_prin hfin ?_)
  have := (Prin k F).neg_mem h
  rwa [neg_sub] at this

end K
end PadicSections
