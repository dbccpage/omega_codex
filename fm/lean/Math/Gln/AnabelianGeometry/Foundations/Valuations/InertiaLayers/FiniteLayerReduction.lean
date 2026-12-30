import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.FiniteLayerStatements

namespace PadicSections
namespace G

open B

theorem towerStabilizers_gen {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (x : towerGaloisGroup₂ k₁ L A l (Set.range S))
    (hx : x ∈ ({x | ∃ h ∈ grdOneH N, x = h ^ l} ∪
      {x | ∃ a ∈ grdOneH N, ∃ b ∈ grdOneH N, x = a * b * a⁻¹ * b⁻¹} ∪
      {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W} :
        Set (towerGaloisGroup₂ k₁ L A l (Set.range S)))) : x ∈ grdOneH0 (l := l) N :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)

theorem decompositionImageBoundFiniteLayer_of_abelianLayer (hT : InertiaConditionPassesToLayer) (hL : DecompositionImageBoundAbelianLayer) : DecompositionImageBoundFiniteLayer := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW N hN gW hgood
    U hU h0 hUH hUn
  have hset : DecompositionImageBoundData p l n g k₁ L A S O N U :=
    ⟨hPic, hp, hl, hpl, hfin, hC, hG, hO, hIn, hN, hU, hUH, hUn⟩
  refine hL p l n g k₁ L A S O N U hset (fun a ha => h0 ?_) (fun a ha b hb => h0 ?_)
    (fun V hV σ hσ h1 h2 => hT p l n g k₁ L A S O N U hset h0 V hV σ hσ h1 h2) W hW gW hgood
  · exact towerStabilizers_gen N _ (Or.inl (Or.inl ⟨a, ha, rfl⟩))
  · exact towerStabilizers_gen N _ (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))

end G
end PadicSections
