import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace GaloisBlockDivisor

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem push_lift_pnt (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) :
    B.HDiv.push (C.lift σ) (C.pnt V) = C.pnt (C.gp σ V) := by
  simp [B.HDiv.push, Cv.pnt, Cv.gp, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

theorem gs_nsmul_pnt_sub_sum_pnt (σ : Ω ≃ₐ[K] Ω) (N : ℕ) (W : C.CurvePlace₂) (Q : ℕ → C.CurvePlace₂) (hW : C.gp σ W = W)
    (hQ : ∀ j, C.gp σ (Q j) = Q j) :
    C.gs σ (N • C.pnt W - ∑ j ∈ Finset.range N, C.pnt (Q j)) =
      N • C.pnt W - ∑ j ∈ Finset.range N, C.pnt (Q j) := by
  show B.HDiv.push (C.lift σ) _ = _
  rw [map_sub, map_nsmul, map_sum, push_lift_pnt, hW]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [push_lift_pnt, hQ]

theorem deg_blk (hd : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (C.pnt V) = 1) (N : ℕ) (W : C.CurvePlace₂) (Q : ℕ → C.CurvePlace₂) :
    B.degHom Ω C.F (N • C.pnt W - ∑ j ∈ Finset.range N, C.pnt (Q j)) = 0 := by
  rw [map_sub, map_nsmul, map_sum, hd]
  simp [hd]

theorem fix_bot (σ : Ω ≃ₐ[K] Ω) : ∀ c ∈ (⊥ : IntermediateField K Ω), σ c = c := by
  intro c hc
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hc
  exact σ.commutes r

end GaloisBlockDivisor

end PadicSections.G.ThetaVarieties
