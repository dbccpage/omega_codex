import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniGenericInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericInertia

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem towerBase_of_isBaseChangeFunctionField (hFun : BaseChangeCurveIsFunctionField)
    {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (hAlg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) : twBase A F AA l := by
  have hlA : (l : A) ≠ 0 := by
    rw [← map_natCast (algebraMap k A)]
    exact fun h => hlk ((map_eq_zero_iff _ (algebraMap k A).injective).1 h)
  exact ⟨hB.2.2.1, hFun k L A F hB, hAA, hAlg, hl, hlA⟩

theorem mem_closure_generic_inertia (hIo : TowerEmbeddingExists) (hFun : BaseChangeCurveIsFunctionField)
    {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (hAlg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) (S : Set (HPlace k L)) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (hj : j ∈ EmbeddingFixingSubgroup io) :
    j ∈ (Subgroup.closure (⋃ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), ⋃ (_ : ∃ V ∈
      ConstantAndGenericPlaces k L A F S \ ConstantPlacesOver k L A F S, W.1.comap (algebraMap F _) = V.1),
      (twStab W : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))))).topologicalClosure := by
  have hbase := towerBase_of_isBaseChangeFunctionField hFun l hB hAA hAlg hl hlk
  obtain ⟨io0, hio0, -, hT⟩ := hIo k L A F AA l hB hAA hAlg hl hlk S hS
  refine (tower_restriction_kernel A F AA l (ConstantPlacesOver k L A F S) (ConstantAndGenericPlaces k L A F S) hbase
    (fun P hP => Or.inl hP) j).mp ?_
  intro y y' hyy
  obtain ⟨w, hw, hwy⟩ := (hT (y : AA)).mp y.2
  have e : y' = w := Subtype.ext (hyy.trans hwy.symm)
  rw [e, fixes_adjoin_range_embedding io io0 hio hio0 j hj w hw]

end G
end PadicSections
