import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.TwoFieldStatements

noncomputable section

namespace PadicSections
namespace G

open B

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
  {l n : ℕ} {S : Fin n → HPlace k₁ L}

theorem grdOne2R4HeartGalA_le (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) (h0 : grdOneH0 (l := l) N ≤ grdOneH N) :
    grdOne2R4HeartStmts_K (l := l) O N ≤ grdOneH N :=
  sup_le h0 (iSup₂_le fun _ _ => inf_le_right)

theorem grdOne2R4HeartGalA_open (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) [FiniteDimensional L N]
    (h0 : grdOneH0 (l := l) N ≤ grdOneH N) (hfin : (grdOneH0 (l := l) N).relIndex (grdOneH N) ≠ 0) :
    IsOpen (grdOne2R4HeartStmts_K (l := l) O N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := by
  have hH : IsOpen (grdOneH N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
    IntermediateField.fixingSubgroup_isOpen N
  have hc : IsClosed (grdOneH0 (l := l) N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
    Subgroup.isClosed_topologicalClosure _
  haveI : ((grdOneH0 (l := l) N).subgroupOf (grdOneH N)).FiniteIndex := ⟨hfin⟩
  have hc' : IsClosed (((grdOneH0 (l := l) N).subgroupOf (grdOneH N)) : Set (grdOneH N)) :=
    hc.preimage continuous_subtype_val
  have ho' := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc'
  have ho : IsOpen (grdOneH0 (l := l) N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := by
    have := hH.isOpenMap_subtype_val _ ho'
    convert this using 1
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_subgroupOf]
    constructor
    · intro hx; exact ⟨⟨x, h0 hx⟩, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  exact Subgroup.isOpen_mono le_sup_left ho

theorem grdOne2R4HeartGalA_normal (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) (h0 : grdOneH0 (l := l) N ≤ grdOneH N)
    (hcomm : ∀ a ∈ grdOneH N, ∀ b ∈ grdOneH N, a * b * a⁻¹ * b⁻¹ ∈ grdOneH0 (l := l) N)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hσ : σ ∈ grdOneH N) (k : towerGaloisGroup₂ k₁ L A l (Set.range S))
    (hk : k ∈ grdOne2R4HeartStmts_K (l := l) O N) :
    σ * k * σ⁻¹ ∈ grdOne2R4HeartStmts_K (l := l) O N := by
  have hkH := grdOne2R4HeartGalA_le O N h0 hk
  have e : σ * k * σ⁻¹ = (σ * k * σ⁻¹ * k⁻¹) * k := by group
  rw [e]
  exact Subgroup.mul_mem _ (le_sup_left (a := grdOneH0 (l := l) N) (hcomm σ hσ k hkH)) hk

end G
end PadicSections
