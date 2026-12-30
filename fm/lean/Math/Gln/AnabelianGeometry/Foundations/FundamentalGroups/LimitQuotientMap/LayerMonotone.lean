import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.NormalIntermediateFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.FrattiniSurjection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniLayerQuotientMap

open B FrattiniFrame

theorem isClosed_frattini_series (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, IsClosed (frattiniSeries₂ G l j : Set G)
  | 0 => by simp only [frattiniSeries₂, Subgroup.coe_top]; exact isClosed_univ
  | _ + 1 => Subgroup.isClosed_topologicalClosure _

theorem frattini_series_succ_le (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l j : ℕ) :
    frattiniSeries₂ G l (j + 1) ≤ frattiniSeries₂ G l j := by
  have hc := isClosed_frattini_series G l j
  rw [frattiniSeries₂]
  refine Subgroup.topologicalClosure_minimal _ ?_ hc
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc', rfl⟩)
  · exact Subgroup.pow_mem _ hy l
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hc') (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hc')

theorem frattini_series_antitone (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ)
    {j j' : ℕ} (h : j ≤ j') : frattiniSeries₂ G l j' ≤ frattiniSeries₂ G l j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (frattini_series_succ_le G l _).trans ih

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem res_spec (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) :
    (∀ si, IsRes l si (res (A := A) l S₀ S₁ si)) ∧ Continuous (res (A := A) l S₀ S₁) ∧
      Function.Surjective (res (A := A) l S₀ S₁) := by
  have hm := RestrictionExistence₂.unramifiedTower_le_of_subset (A := A) l h
  have := RestrictionExistence₂.normal_unramifiedTower (A := A) l S₀
  obtain ⟨f, hf, hc, hs⟩ := RestrictionExistence₂.exists_continuous_restriction_of_normal_le (twT k L A l S₀) (twT k L A l S₁) hm
  have hex : ∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, ∀ si, IsRes l si (f si) :=
    ⟨f, fun si y y' hy => hf si y y' hy⟩
  have heq : res (A := A) l S₀ S₁ = f := by
    have hr : res (A := A) l S₀ S₁ = hex.choose := by unfold res; rw [dif_pos hex]
    rw [hr]
    refine MonoidHom.ext fun si => AlgEquiv.ext fun y => Subtype.ext ?_
    exact (hex.choose_spec si y ⟨(y : A), hm y.2⟩ rfl).trans (hf si y ⟨(y : A), hm y.2⟩ rfl).symm
  rw [heq]
  exact ⟨fun si y y' hy => hf si y y' hy, hc, hs (RestrictionExistence₂.normal_unramifiedTower (A := A) l S₁)⟩

theorem dat_nu {n s : ℕ} {Q : Type} [Group Q] (l m b j : ℕ) (S : Fin n → HPlace k L)
    (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k) (P : Fin s → HPlace k L)
    (hk : nuS.ker = frattiniSeries₂ (towerGaloisGroup₂ k L A l (Set.range S)) l m) (g : towerGaloisGroup₂ k L A l (labelledPlaces S P)) :
    (FrattiniFrame.dat k L A l m b j S nuS ze P).nu (QuotientGroup.mk' _ g) =
      nuS (res l (Set.range S) (labelledPlaces S P) g) := by
  have hsub : Set.range S ⊆ labelledPlaces S P := Set.subset_union_left
  obtain ⟨_, hc, hs⟩ := res_spec (A := A) l hsub
  have := isGalois_proLTower k L A l (Set.range S)
  have := (compact_totallyDisconnected_towerGroup k L A l (labelledPlaces S P)).1
  have : T2Space (towerGaloisGroup₂ k L A l (Set.range S)) := krullTopology_t2
  have hN : frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m) ≤
      (nuS.comp (res l (Set.range S) (labelledPlaces S P))).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hk]
    have h1 : res (A := A) l (Set.range S) (labelledPlaces S P) x ∈
        (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)).map (res l (Set.range S) (labelledPlaces S P)) :=
      ⟨x, hx, rfl⟩
    rw [FrattiniImageInduction.map_frattiniSeries_of_surjective _ _ _ hc hs] at h1
    exact frattini_series_antitone _ l (le_max_right j m) h1
  unfold FrattiniFrame.dat
  simp only []
  rw [dif_pos hN]
  rfl

theorem mem_fixedField_frattini_of_mem_fixedField (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) {m j' : ℕ} (hj : m ≤ j')
    (y : twT k L A l S₀) (y' : twT k L A l S₁) (hy : (y' : A) = (y : A))
    (hm : y ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S₀) l m)) :
    y' ∈ IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ k L A l S₁) l j') := by
  obtain ⟨hr, hc, hs⟩ := res_spec (A := A) l h
  have := isGalois_proLTower k L A l S₀
  have := (compact_totallyDisconnected_towerGroup k L A l S₁).1
  have : T2Space (towerGaloisGroup₂ k L A l S₀) := krullTopology_t2
  rw [IntermediateField.mem_fixedField_iff] at hm ⊢
  intro si hsi
  have h1 : res (A := A) l S₀ S₁ si ∈ (frattiniSeries₂ (towerGaloisGroup₂ k L A l S₁) l j').map (res l S₀ S₁) := ⟨si, hsi, rfl⟩
  rw [FrattiniImageInduction.map_frattiniSeries_of_surjective _ _ _ hc hs] at h1
  have h2 := hm _ (frattini_series_antitone _ l hj h1)
  apply Subtype.ext
  rw [← hr si y y' hy, h2, hy]

end FrattiniLayerQuotientMap
end G
end PadicSections
