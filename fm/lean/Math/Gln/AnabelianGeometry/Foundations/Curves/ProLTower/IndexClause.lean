import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.CriterionHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.KernelFixedField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace LevelIndexProof

open TowerFixedFieldGalois

theorem levelIndexPrimePower_of (hG : PadicSections.G.GaloisTowerGroupIsProL) : LevelIndexPrimePower := by
  intro p l _ _ K _ _ k _ _ _ F _ _ A _ _ G _ d ρ hH J
  obtain ⟨hlp, hK, hb, ha, hbk, ⟨J₀, hc⟩, hlift⟩ := hH
  have hTw := hG k F A l ∅ hb
  have hgal : IsGalois F (TT k A F l) := hTw.1
  have hb' : ∀ g : G, d g = 1 → ∀ x : F,
      ρ g (algebraMap F (TT k A F l) x) = algebraMap F (TT k A F l) x := hbk
  let E : IntermediateField F (TT k A F l) :=
    IntermediateField.adjoin F ((J₀ : Set (TT k A F l)) ∪ (J : Set (TT k A F l)))
  haveI hE : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let E' : IntermediateField F (TT k A F l) := IntermediateField.normalClosure F E (TT k A F l)
  have hE'n : E'.fixingSubgroup.Normal := IsGalois.fixingSubgroup_normal_of_isGalois E'
  have hE'o : IsOpen (E'.fixingSubgroup : Set ((TT k A F l) ≃ₐ[F] (TT k A F l))) :=
    IntermediateField.fixingSubgroup_isOpen E'
  obtain ⟨a, ha⟩ := hTw.2.2.2 E'.fixingSubgroup hE'n hE'o
  have hN_le : E'.fixingSubgroup ≤ GaloisImage₂ d ρ hb' (Sab d ρ (J : Set (TT k A F l))) := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    have hσE : ∀ y ∈ E, σ y = y := fun y hy => hσ y (IntermediateField.le_normalClosure E hy)
    obtain ⟨g, hg1, hg2⟩ := hc σ.toRingEquiv (fun x => σ.commutes x)
      (fun y hy => hσE y (IntermediateField.subset_adjoin F _ (Or.inl hy)))
    refine (mem_Gm d ρ hb' _ σ).2 ⟨g, (mem_Sab d ρ _ g).2 ⟨hg1, fun y hy => ?_⟩, hg1,
      fun y => by rw [hg2]; rfl⟩
    rw [hg2]
    exact hσE y (IntermediateField.subset_adjoin F _ (Or.inr hy))
  have hGm_le : GaloisImage₂ d ρ hb' (Sab d ρ (J : Set (TT k A F l))) ≤ (toGal d ρ hb').range :=
    Subgroup.map_le_range _ _
  have hker : (Sab d ρ (J : Set (TT k A F l))).subgroupOf d.ker =
      (GaloisImage₂ d ρ hb' (Sab d ρ (J : Set (TT k A F l)))).comap (toGal d ρ hb') := by
    ext g
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    constructor
    · intro hg
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g', hg', he⟩
      have hg'S : (g' : G) ∈ Sab d ρ (J : Set (TT k A F l)) := hg'
      refine (mem_Sab d ρ _ _).2 ⟨g.2, fun y hy => ?_⟩
      have h1 : ρ g' y = ρ g y := by
        have := congrArg (fun σ : (TT k A F l) ≃ₐ[F] (TT k A F l) => σ y) he
        exact this
      rw [← h1]
      exact ((mem_Sab d ρ _ _).1 hg'S).2 y hy
  have hdvd : (Sab d ρ (J : Set (TT k A F l))).relIndex d.ker ∣ l ^ a := by
    rw [Subgroup.relIndex, hker, Subgroup.index_comap, ← ha]
    exact (Subgroup.relIndex_dvd_of_le_left (toGal d ρ hb').range hN_le).trans
      (Subgroup.relIndex_dvd_index_of_le (hN_le.trans hGm_le))
  obtain ⟨b, -, hb2⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).1 hdvd
  exact ⟨b, hb2⟩

end LevelIndexProof

end PadicSections.G.Mv
