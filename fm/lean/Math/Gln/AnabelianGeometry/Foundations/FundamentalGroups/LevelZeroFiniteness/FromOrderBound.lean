import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.BoundStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G
namespace LevelZeroFinitenessProof

open B FrattiniFrame LabelledGroupData LevelZeroFiniteness FrattiniQuotientBounds

lemma ncard_rng_le {α : Type} {n : ℕ} (f : Fin n → α) : (Set.range f).ncard ≤ n := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)

lemma labelledPlaces_fin {k L : Type} [Field k] [Field L] [Algebra k L] {n s : ℕ}
    (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) :
    (labelledPlaces S P).Finite ∧ (labelledPlaces S P).ncard ≤ n + s :=
  ⟨(Set.finite_range S).union (Set.finite_range P),
    (Set.ncard_union_le _ _).trans (Nat.add_le_add (ncard_rng_le S) (ncard_rng_le P))⟩

lemma l_ne_p {k : Type} [Field k] {p l : ℕ} [CharP k p] (h : (l : k) ≠ 0) : l ≠ p := by
  rintro rfl
  exact h (CharP.cast_eq_zero k l)

lemma finQuot (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (p l : ℕ) (T : Set (HPlace k L)) (hk : IsAlgClosed k) (hc : CharP k p)
    (hp : p.Prime) (hl : l.Prime) (hlk : (l : k) ≠ 0) (hL : IsFunField k L) (hA : IsAlgClosed A)
    (hAL : Algebra.IsAlgebraic L A) (hT : T.Finite) (j : ℕ) :
    Finite (towerGaloisGroup₂ k L A l T ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j) := by
  have hcpt : CompactSpace (towerGaloisGroup₂ k L A l T) :=
    (galois_towerGroup_isProL k L A l T ⟨hk, hL, hA, hAL, hl, hlk⟩).2.1
  exact Subgroup.quotient_finite_of_isOpen _
    (hOp k L A p l hk hc hp hl (l_ne_p hlk) hL hA hAL T hT j)

lemma boundHypotheses_of_family_object (F : Fam) (hF : FamHyp F ∧ F.p.Prime) (o : MarkedFamilyMember F) :
    BdHyp F.k (F.L o.i) (F.A o.i) F.p F.g F.l (F.n + o.s) (labelledPlaces (F.S o.i) o.P) := by
  obtain ⟨⟨hk, hc, hci, hl, hlk, hi⟩, hp⟩ := hF
  obtain ⟨hL, hg, -, -, hA, hAL, -⟩ := hi o.i
  exact ⟨hk, hc, hp, hci, hl, hlk, hL, hg, hA, hAL, (labelledPlaces_fin _ _).1, (labelledPlaces_fin _ _).2⟩

lemma finite_targetGroup_of_frattiniSeriesIsOpen (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (F : Fam) (hF : FamHyp F ∧ F.p.Prime) (i : F.I) : Finite F.Q := by
  obtain ⟨⟨hk, hc, -, hl, hlk, hi⟩, hp⟩ := hF
  obtain ⟨hL, -, -, hS, hA, hAL, hsurj, hker, -⟩ := hi i
  have hf := finQuot hOp F.k (F.L i) (F.A i) F.p F.l (Set.range (F.S i)) hk hc hp hl hlk hL hA hAL
    hS.1 F.m
  rw [← hker] at hf
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv

lemma le_comap_mk {G : Type} [Group G] (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    N ≤ H.comap (QuotientGroup.mk' N) := fun x hx => by
  rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
  exact H.one_mem

theorem fin0Leaf_of (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hGp : FrattiniQuotientOrderBound) (hRk : PicardTorsionOrderBound) : Fin0Leaf := by
  intro F hF
  refine ⟨fun ⟨i⟩ => finite_targetGroup_of_frattiniSeriesIsOpen hOp F hF i, fun j s => ?_⟩
  obtain ⟨N, hN⟩ := hGp F.p F.g F.l (F.n + s) (max j F.m)
  obtain ⟨R, hR⟩ := hRk F.p F.g F.l (F.n + s) (max j F.m)
  refine ⟨N, R, fun o ho => ?_⟩
  subst ho
  have hB := boundHypotheses_of_family_object F hF o
  obtain ⟨hk, hc, hp, -, hl, hlk, hL, -, hA, hAL, hT, -⟩ := id hB
  refine ⟨finQuot hOp _ _ _ F.p F.l _ hk hc hp hl hlk hL hA hAL hT _, hN _ _ _ _ hB, fun H => ?_⟩
  exact hR _ _ _ _ hB _ (le_comap_mk _ H)

end LevelZeroFinitenessProof
end G
end PadicSections
