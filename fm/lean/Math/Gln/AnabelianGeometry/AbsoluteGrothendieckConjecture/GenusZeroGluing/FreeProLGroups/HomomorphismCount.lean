import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.FreeFinitelyGenerated

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable (l : ℕ) [Fact l.Prime]

theorem open_normal_quotient_isPGroup {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (hP : ProP l F)
    (N : Subgroup F) [N.Normal] (ho : IsOpen (N : Set F)) :
    Finite (F ⧸ N) ∧ IsPGroup l (F ⧸ N) ∧ IsLocallyConstant (QuotientGroup.mk' N) := by
  obtain ⟨n, hn⟩ := hP N ho inferInstance
  have hc : Nat.card (F ⧸ N) = l ^ n := by rw [← Subgroup.index_eq_card]; exact hn
  refine ⟨Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero),
    IsPGroup.of_card hc, ?_⟩
  exact AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.isLocallyConstant_of_open_le_ker _ N ho fun k hk => (QuotientGroup.eq_one_iff k).2 hk

theorem exists_open_normal_subset {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {U : Set F} (hU : IsOpen U) (h1 : (1 : F) ∈ U) :
    ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ (N : Set F) ⊆ U := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  exact ⟨H.toSubgroup, H.isNormal', H.isOpen', hH⟩

theorem locallyConstant_hom_ext_of_basis {F : Type} [Group F] [TopologicalSpace F] {r : ℕ} {b : Fin r → F} (hF : Fre l b)
    (P : Type) [Group P] [Finite P] (hp : IsPGroup l P) (t1 t2 : F →* P) (h1 : IsLocallyConstant t1)
    (h2 : IsLocallyConstant t2) (he : ∀ i, t1 (b i) = t2 (b i)) : t1 = t2 :=
  (hF.2 P hp fun i => t2 (b i)).unique ⟨h1, he⟩ ⟨h2, fun _ => rfl⟩

theorem card_locallyConstant_hom {F : Type} [Group F] [TopologicalSpace F] {r : ℕ} {b : Fin r → F} (hF : Fre l b)
    (P : Type) [Group P] [Finite P] (hp : IsPGroup l P) :
    Finite {t : F →* P // IsLocallyConstant t} ∧
      Nat.card {t : F →* P // IsLocallyConstant t} = Nat.card P ^ r := by
  let e : {t : F →* P // IsLocallyConstant t} → (Fin r → P) := fun t i => t.1 (b i)
  have hi : Function.Injective e := fun t1 t2 h =>
    Subtype.ext (locallyConstant_hom_ext_of_basis l hF P hp t1.1 t2.1 t1.2 t2.2 fun i => congrFun h i)
  have hs : Function.Surjective e := fun a => by
    obtain ⟨t, ht, -⟩ := hF.2 P hp a
    exact ⟨⟨t, ht.1⟩, funext ht.2⟩
  refine ⟨Finite.of_injective e hi, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective e ⟨hi, hs⟩), Nat.card_fun, Nat.card_fin]

end AbsoluteGrothendieck.GenusZeroProLGluing
