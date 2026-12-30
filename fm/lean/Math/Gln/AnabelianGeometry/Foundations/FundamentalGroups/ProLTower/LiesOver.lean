import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.PreservesConstants

noncomputable section

namespace PadicSections
namespace G
namespace PlaceLyingOver

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat CompositumOrbitFinite TowerPreservesConstants

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}

theorem over1 (h : Stab p l X) (g : X.G) (hk : PreservesConstantField (p := p) g.1) (W : ValuationSubring (ProLTowerField p l X))
    (hW : twOverSet (kF (K := K) p) (CompositumWithConstants₂ p X.F) (PlacesOverExcludedSet p X) _ W) :
    twOverSet (kF (K := K) p) (CompositumWithConstants₂ p X.F) (PlacesOverExcludedSet p X) _ (W.comap (rs p l X h g).toRingHom) := by
  obtain ⟨V, ⟨w, hw1, hw2⟩, hWV⟩ := hW
  have hkc : ∀ c : kF (K := K) p, algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c ∈
      (W.comap (rs p l X h g).toRingHom).comap (algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X)) := by
    intro c
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change rs p l X h g (algebraMap _ _ _) ∈ W
    rw [fwd h g hk]
    have hc : g.1 (c : HE.Cl K) ∈ kF (K := K) p := map_mem_constantField g.1 (fun c hc => (hk c hc).1) _ c.2
    have e : (⟨g.1 (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c), mapL g hk _⟩ : CompositumWithConstants₂ p X.F) =
        algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) ⟨g.1 c, hc⟩ := by
      apply Subtype.ext
      have h1 := compat p X.F c
      have h2 := compat p X.F ⟨g.1 c, hc⟩
      rw [Subfield.algebraMap_ofSubfield, Subfield.coe_subtype] at h1 h2
      change g.1 ((algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c : CompositumWithConstants₂ p X.F) : HE.Cl K) = _
      rw [h1, h2]
    rw [e, ← ValuationSubring.mem_comap, hWV]
    exact V.2.1 _
  have hne : (W.comap (rs p l X h g).toRingHom).comap (algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X)) ≠ ⊤ := by
    intro htop
    apply V.2.2
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    rw [← hWV, ValuationSubring.mem_comap]
    have hx : (⟨g.1⁻¹ x, mapL g⁻¹ (ks_inv_of_ks hk) x⟩ : CompositumWithConstants₂ p X.F) ∈
        (W.comap (rs p l X h g).toRingHom).comap (algebraMap (CompositumWithConstants₂ p X.F) (ProLTowerField p l X)) := by
      rw [htop]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap] at hx
    change rs p l X h g _ ∈ W at hx
    rw [fwd h g hk] at hx
    convert hx using 2
    apply Subtype.ext
    change (x : HE.Cl K) = g.1 (g.1⁻¹ x)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨⟨_, hkc, hne⟩, ⟨w.comap (g.1 : HE.Cl K →+* HE.Cl K), ?_, ?_⟩, rfl⟩
  · ext x
    change g.1 (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K) x) ∈ w ↔ rs p l X h g (algebraMap _ _ x) ∈ W
    rw [fwd h g hk, ← ValuationSubring.mem_comap, hWV, ← hw1, ValuationSubring.mem_comap,
      Subfield.algebraMap_ofSubfield, Subfield.coe_subtype]
  · have e : (w.comap (g.1 : HE.Cl K →+* HE.Cl K)).comap (algebraMap X.F (HE.Cl K)) =
        w.comap (algebraMap X.F (HE.Cl K)) := by
      ext x
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      change g.1 (algebraMap X.F (HE.Cl K) x) ∈ w ↔ _
      rw [IntermediateField.algebraMap_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ x.2]
    rw [e]; exact hw2

end PlaceLyingOver
end G
end PadicSections
