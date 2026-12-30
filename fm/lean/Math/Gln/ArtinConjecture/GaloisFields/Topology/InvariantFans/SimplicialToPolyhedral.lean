import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.SimplicialFaces

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.SimplicialToPolyhedralFan
open Classical Pointwise ArtinGalois.TFan

theorem main : ArtinGalois.TFanR.SFanToPFan := by
  unfold ArtinGalois.TFanR.SFanToPFan
  intro E _ _ _ Ω G _ act F _ hF hI
  have hn : ∀ g ∈ F, Function.Injective g.get := fun g hg => (hF.gens g hg).2.1.injective
  have hne : ∀ g ∈ F, g.toFinset.Nonempty := by
    intro g hg
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil g (hF.gens g hg).1
    exact ⟨v, List.mem_toFinset.2 hv⟩
  have hiff : ∀ g ∈ F, ∀ x : E, x ∈ openConeOf g ↔
      ∃ t : ℝ, 0 < t ∧ t • x ∈ intrinsicInterior ℝ (convexHull ℝ (↑g.toFinset : Set E)) := by
    intro g hg x
    obtain ⟨φ, hφ⟩ := exists_coord g (hF.gens g hg).2.1
    exact (mem_openConeOf g (hn g hg) x).trans (openCone_iff (hne g hg) hφ x)
  refine ⟨(fun g : List E => g.toFinset) '' F, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_coord g (hF.gens g hg).2.1
    exact ⟨hne g hg, fun v hv => (hF.gens g hg).2.2 v (List.mem_toFinset.1 hv), zero_notMem hφ⟩
  · rintro _ ⟨g, hg, rfl⟩ v hv
    obtain ⟨φ, hφ⟩ := exists_coord g (hF.gens g hg).2.1
    exact notMem_hull_erase hφ hv
  · rintro _ ⟨g, hg, rfl⟩ ℓ c _ ⟨v, hv, hvc⟩
    refine ⟨g.filter (fun u => decide (ℓ u = c)), sublist_mem hF _ g hg rfl _ List.filter_sublist ?_, ?_⟩
    · exact List.ne_nil_of_mem (a := v) (List.mem_filter.2 ⟨List.mem_toFinset.1 hv, by simpa using hvc⟩)
    · ext u; simp
  · intro x hx
    obtain ⟨g, ⟨hg, hxg⟩, huniq⟩ := hF.cover x hx
    refine ⟨g.toFinset, ⟨⟨g, hg, rfl⟩, (hiff g hg x).1 hxg⟩, ?_⟩
    rintro _ ⟨⟨g', hg', rfl⟩, ht⟩
    exact congrArg List.toFinset (huniq g' ⟨hg', (hiff g' hg' x).2 ht⟩)
  · intro x hx
    obtain ⟨N, hN, hfin⟩ := hF.locfin x hx
    refine ⟨N, hN, (hfin.image (fun g : List E => g.toFinset)).subset ?_⟩
    rintro _ ⟨⟨g, hg, rfl⟩, t, ht, y, hy, hyN⟩
    exact ⟨g, ⟨hg, y, smul_hull_subset_coneOf g (hn g hg) ht hy, hyN⟩, rfl⟩
  · rintro γ _ ⟨g, hg, rfl⟩
    obtain ⟨g', hg', hp⟩ := hI.1 γ g hg
    refine ⟨g', hg', ?_⟩
    ext u
    simp [hp.mem_iff]

end ArtinGaloisProofs.SimplicialToPolyhedralFan

theorem ArtinGalois.TFanR.sFanToPFan_holds : ArtinGalois.TFanR.SFanToPFan := ArtinGaloisProofs.SimplicialToPolyhedralFan.main
