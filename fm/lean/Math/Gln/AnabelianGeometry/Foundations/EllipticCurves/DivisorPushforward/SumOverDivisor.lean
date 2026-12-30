import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.ValueAtPlace
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E2_B
open LtL_E2_A
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

def sv (u : PtL a L) : HDiv K L →+ Pt a := Finsupp.liftAddHom (fun Q => zmultiplesHom (Pt a) (vp a u Q))

theorem sv_single_eq_smul_vp (u : PtL a L) (Q : HPlace K L) (n : ℤ) : sv a u (Finsupp.single Q n) = n • vp a u Q := by
  simp [sv]

theorem pu_of_sv_prin_eq_zero (u : PtL a L) (h : ∀ D ∈ Prin K L, sv a u D = 0) : IsPointPushforward a u (pu a u) := by
  have hle : Prin K L ≤ (sv a u).ker := fun D hD => h D hD
  let ψ : Pic K L →+ Pt a := QuotientAddGroup.lift (Prin K L) (sv a u) hle
  have hψ : IsPointPushforward a u ψ := fun Q => by
    show QuotientAddGroup.lift (Prin K L) (sv a u) hle (QuotientAddGroup.mk (Finsupp.single Q 1)) = _
    rw [QuotientAddGroup.lift_mk, sv_single_eq_smul_vp, one_smul]
  exact Classical.epsilon_spec ⟨ψ, hψ⟩

theorem pu_mk_single (u : PtL a L) (h : IsPointPushforward a u (pu a u)) (Q : HPlace K L) (n : ℤ) :
    pu a u (QuotientAddGroup.mk (Finsupp.single Q n)) = n • vp a u Q := by
  rw [← Finsupp.smul_single_one, QuotientAddGroup.mk_zsmul, map_zsmul, h Q]

theorem hom_ext {φ ψ : Pic K L →+ Pt a} (h : ∀ Q, φ (QuotientAddGroup.mk (Finsupp.single Q 1)) = ψ (QuotientAddGroup.mk (Finsupp.single Q 1))) :
    φ = ψ := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply Finsupp.addHom_ext
  intro Q n
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
  rw [← Finsupp.smul_single_one, QuotientAddGroup.mk_zsmul, map_zsmul, map_zsmul, h Q]

variable [IsAlgClosed K]

theorem E2_of_ab (hE1 : E1) (hIz : H.PointMapFibreStatement) (hF : IsFunField K L) (ha : IsLegendreParameter a)
    (hab : ∀ u : PtL a L, ∀ D ∈ Prin K L, sv a u D = 0) (u : PtL a L) :
    IsPointPushforward a u (pu a u) ∧ (∀ v, pu a (u + v) = pu a u + pu a v) ∧ (¬ IsNonconstantPoint a u ↔ ∀ x ∈ P0 K L, pu a u x = 0) := by
  have hP : ∀ w : PtL a L, IsPointPushforward a w (pu a w) := fun w => pu_of_sv_prin_eq_zero a w (hab w)
  refine ⟨hP u, fun v => ?_, ?_⟩
  · apply hom_ext a
    intro Q
    rw [AddMonoidHom.add_apply, hP, hP, hP, pointValue_add a hF hE1 ha]
  · constructor
    · intro hn
      simp only [IsNonconstantPoint, Set.mem_range, not_not] at hn
      obtain ⟨P, rfl⟩ := hn
      have hle : P0 K L ≤ (pu a (ct a P : PtL a L)).ker := by
        rw [P0, AddSubgroup.closure_le]
        rintro x ⟨Q, Q', rfl⟩
        show pu a _ (df Q Q') = 0
        rw [df, QuotientAddGroup.mk_sub, map_sub, hP, hP, pointValue_constPoint, pointValue_constPoint, sub_self]
      exact fun x hx => hle hx
    · intro h0
      have hq : ∀ Q Q' : HPlace K L, vp a u Q = vp a u Q' := by
        intro Q Q'
        have := h0 (df Q Q') (AddSubgroup.subset_closure ⟨Q, Q', rfl⟩)
        rw [df, QuotientAddGroup.mk_sub, map_sub, hP, hP, sub_eq_zero] at this
        exact this
      have hinf : Infinite (HPlace K L) := (PadicSections.V.CBaseT_base K L hF).2.2.2.2.1
      obtain ⟨Q0⟩ : Nonempty (HPlace K L) := inferInstance
      have hz : u - ct a (vp a u Q0) = 0 := by
        refine (hIz K L a hF ha (u - ct a (vp a u Q0))).1 ?_
        have : {Q | vp a (u - ct a (vp a u Q0)) Q = 0} = Set.univ := by
          ext Q
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          rw [pointValue_sub a hF hE1 ha, pointValue_constPoint, hq Q Q0, sub_self]
        rw [this]; exact Set.infinite_univ
      intro hn; apply hn
      exact ⟨vp a u Q0, (sub_eq_zero.1 hz).symm⟩

end LtL_E2_B
end PadicSections.G.LocalCurveModels
