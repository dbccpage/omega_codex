import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

open H

universe u

section
variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

theorem at_push_of_lifts (C : KCurve Om F f) (σ : Om ≃+* Om) (s : B.ConstantPreservingAut₃ Om F)
    (hs : C.Lifts σ s.σ) (V : B.HPlace Om F) (a b : Om) (h : C.IsFirstChartPoint V a b) :
    C.IsFirstChartPoint (B.HPlace.push s V) (σ a) (σ b) := by
  have hx : s.σ.symm C.x = C.x := by rw [RingEquiv.symm_apply_eq]; exact hs.2.1.symm
  have hy : s.σ.symm C.y = C.y := by rw [RingEquiv.symm_apply_eq]; exact hs.2.2.symm
  have hc : ∀ c : Om, s.σ.symm (algebraMap Om F (σ c)) = algebraMap Om F c := fun c => by
    rw [RingEquiv.symm_apply_eq]; exact (hs.1 c).symm
  constructor
  · have h1 := (B.HPlace.push_lt_iff s V (C.x - algebraMap Om F (σ a)) 1).2
      (by simp only [map_sub, hx, hc, map_one]; exact h.1)
    rwa [map_one] at h1
  · have h1 := (B.HPlace.push_lt_iff s V (C.y - algebraMap Om F (σ b)) 1).2
      (by simp only [map_sub, hy, hc, map_one]; exact h.2)
    rwa [map_one] at h1

theorem lifts_symm_inv (C : KCurve Om F f) (σ : Om ≃+* Om) (s : B.ConstantPreservingAut₃ Om F)
    (hs : C.Lifts σ s.σ) : C.Lifts σ.symm s.inv.σ := by
  refine ⟨fun c => ?_, ?_, ?_⟩
  · show s.σ.symm (algebraMap Om F c) = algebraMap Om F (σ.symm c)
    rw [RingEquiv.symm_apply_eq, hs.1, RingEquiv.apply_symm_apply]
  · show s.σ.symm C.x = C.x
    rw [RingEquiv.symm_apply_eq]; exact hs.2.1.symm
  · show s.σ.symm C.y = C.y
    rw [RingEquiv.symm_apply_eq]; exact hs.2.2.symm

theorem ptDiv_map_eq_push (C : KCurve Om F f) (σ : Om ≃+* Om) (s : B.ConstantPreservingAut₃ Om F)
    (hs : C.Lifts σ s.σ) (a b : Om)
    (hu : ∀ V W : B.HPlace Om F, C.IsFirstChartPoint V (σ a) (σ b) → C.IsFirstChartPoint W (σ a) (σ b) → V = W) :
    C.ptDiv (σ a) (σ b) = B.HDiv.push s (C.ptDiv a b) := by
  unfold KCurve.ptDiv
  by_cases h : ∃ V, C.IsFirstChartPoint V a b
  · have hp := at_push_of_lifts C σ s hs _ a b h.choose_spec
    have h' : ∃ V, C.IsFirstChartPoint V (σ a) (σ b) := ⟨_, hp⟩
    rw [dif_pos h, dif_pos h']
    simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    rw [hu _ _ h'.choose_spec hp]
  · have h' : ¬ ∃ V, C.IsFirstChartPoint V (σ a) (σ b) := by
      rintro ⟨W, hW⟩
      have := at_push_of_lifts C σ.symm s.inv (lifts_symm_inv C σ s hs) W _ _ hW
      simp only [RingEquiv.symm_apply_apply] at this
      exact h ⟨_, this⟩
    rw [dif_neg h, dif_neg h', map_zero]

end

theorem kTEquiv_of (h : ∀ T : OcticCurveData, KPtUniq T.C) : OcticClassMapEquivariant := by
  intro T σ q hq
  have hq1 : q.2 ^ 2 = q.1 ^ 8 + 14 * q.1 ^ 4 + 1 := hq
  have hm : ∀ b : TOm, b ^ 2 = q.1 ^ 8 + 14 * q.1 ^ 4 + 1 →
      ((σ q.1, σ b) : TOm × TOm) ∈ testPts TOm := fun b hb => by
    show (σ b) ^ 2 = (σ q.1) ^ 8 + 14 * (σ q.1) ^ 4 + 1
    have := congrArg σ hb
    simpa [map_ofNat] using this
  have e1 : T.C.ptDiv (σ q.1) (σ q.2) = B.HDiv.push (T.lift σ) (T.C.ptDiv q.1 q.2) :=
    ptDiv_map_eq_push T.C σ.toRingEquiv (T.lift σ) (T.hlift σ) q.1 q.2 (h T _ (hm q.2 hq1))
  have e2 : T.C.ptDiv (σ q.1) (σ (-q.2)) = B.HDiv.push (T.lift σ) (T.C.ptDiv q.1 (-q.2)) :=
    ptDiv_map_eq_push T.C σ.toRingEquiv (T.lift σ) (T.hlift σ) q.1 (-q.2)
      (h T _ (hm (-q.2) (by rw [neg_sq]; exact hq1)))
  show T.C.kap (tAct σ q) = T.act σ (T.C.kap q)
  rw [T.hact]
  simp only [KCurve.kap, tAct]
  rw [← map_neg σ q.2, e1, e2, ← map_sub]
  rfl

end K
end PadicSections

end
