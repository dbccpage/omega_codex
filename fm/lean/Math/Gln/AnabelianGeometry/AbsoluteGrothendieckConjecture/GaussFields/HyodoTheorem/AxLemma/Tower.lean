import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.RootStabilizer

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

theorem axLemmaTowerLimit_of_isKummerData {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (hK : isKummerData S ε r κ) : axLemmaTowerLimit S r κ := by
  intro x e he
  set L0 := Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))
    with hL0
  set L := L0.topologicalClosure with hL
  have hLc : IsClosed (L : Set CC) := L0.isClosed_topologicalClosure
  have hL0L : L0 ≤ L := L0.le_topologicalClosure
  have hFFL : S.FF ≤ L := fun a ha => hL0L (Subfield.subset_closure (Or.inl ha))
  have hrL : ∀ i n, r i n ∈ L := fun i n =>
    hL0L (Subfield.subset_closure (Or.inr ⟨(i, n), rfl⟩))
  obtain ⟨y, hyL, hy⟩ := ax_lemma_of_dense_algebraic L hLc S.norm_p (dense_isAlgebraic_of_gaussField_le S L hFFL) x e
    (fun σ hσn hσL => he ⟨σ, hσn, fun a ha => hσL a (hFFL ha)⟩
      ((kummerKernelEqRootStabilizer_thm p CC S ε r κ hK _).mpr (fun i n => hσL _ (hrL i n))))
  exact ⟨y, hyL, hy⟩

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
