import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointRestriction.RestrictionIsGaussPoint
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem restrictionResidueMap_holds : RestrictionResidueMap := by
  intro l _ Ω κ F _ _ _ _ b M F' _ _ M' q i i' hV
  have hmem : ∀ a : F', a ∈ M'.V i' ↔ q a ∈ M.V i := fun a => by
    rw [← hV, ValuationSubring.mem_comap]; rfl
  let φ0 : M'.V i' →+* M.V i :=
    { toFun := fun a => ⟨q a, (hmem a).1 a.2⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun a c => Subtype.ext (map_mul q (a : F') (c : F'))
      map_zero' := Subtype.ext (map_zero q)
      map_add' := fun a c => Subtype.ext (map_add q (a : F') (c : F')) }
  let φ : M'.V i' →+* M.Fb i := (M.R i).comp φ0
  have hker : RingHom.ker (M'.R i') ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    by_contra h
    have hu := isUnit_of_componentResidue_ne_zero M i (φ0 a) h
    have hv1 : (M.V i).valuation (q a) = 1 := ((M.V i).valuation_eq_one_iff (φ0 a)).1 hu
    have ha0 : (a : F') ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero] at hv1; exact zero_ne_one hv1
    have hinv : (a : F')⁻¹ ∈ M'.V i' := by
      rw [hmem, map_inv₀, ← (M.V i).valuation_le_one_iff, map_inv₀, hv1, inv_one]
    have hau : IsUnit a := ⟨Units.mk a ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))
      (Subtype.ext (inv_mul_cancel₀ ha0)), rfl⟩
    exact (hau.map (M'.R i')).ne_zero ha
  set q'r : M'.Fb i' →+* M.Fb i := (M'.R i').liftOfSurjective (M'.rd i').2.2.1 ⟨φ, hker⟩ with hq'r
  have hcomp : ∀ a, q'r (M'.R i' a) = φ a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ ⟨φ, hker⟩ a
  have hG' : LiesOverGaussPoint₂ b M'.t (M'.V i') := (M'.ff.2.2.2 (M'.V i')).2 ⟨i', rfl⟩
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  let q' : M'.Fb i' →ₐ[κ] M.Fb i :=
    { q'r with
      commutes' := fun x => by
        obtain ⟨c, rfl⟩ := b.ok.2.1 x
        have h' : algebraMap Ω F' c ∈ M'.V i' := (hG'.1 c).2 c.2
        have h : algebraMap Ω F c ∈ M.V i := (hG.1 c).2 c.2
        change q'r _ = _
        rw [← (M'.rd i').2.2.2 c h', hcomp, ← (M.rd i).2.2.2 c h]
        change M.R i _ = _
        congr 1
        exact Subtype.ext (q.commutes c) }
  refine ⟨q', fun a => ?_⟩
  unfold GaussModel.red
  by_cases ha : a ∈ M'.V i'
  · rw [dif_pos ha, dif_pos ((hmem a).1 ha)]
    exact (hcomp ⟨a, ha⟩).symm
  · rw [dif_neg ha, dif_neg (mt (hmem a).2 ha), map_zero]

end PadicSections.G.LocalCurveModels
