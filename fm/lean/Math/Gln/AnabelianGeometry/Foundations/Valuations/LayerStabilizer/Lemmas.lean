import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.Statements
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.LayerBounds

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2StabFDer_h0_le {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] {l n : ℕ} {S : Fin n → HPlace k₁ L}
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) [FiniteDimensional L N] :
    grdOneH0 (l := l) N ≤ grdOneH N := by
  unfold grdOneH0
  apply Subgroup.topologicalClosure_minimal _ _ (IntermediateField.fixingSubgroup_isClosed N)
  rw [Subgroup.closure_le]
  rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨hx, -⟩)
  · exact pow_mem hh l
  · exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · exact hx

theorem grdOne2StabFFun_of (h : LayerReductionIsGood) : LayerReductionGood := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW N hN hred
  obtain ⟨gW, hgood⟩ := h hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N hN hred
  refine ⟨gW, ?_, hgood⟩
  obtain ⟨hov, hF, hgen⟩ := hgood
  let := (grdOneResHom (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) hov).toAlgebra
  exact UltralimitFunctionField.genus_nonneg₂ hF hgen

end G
end PadicSections
