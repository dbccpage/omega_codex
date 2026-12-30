import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.PreservesConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPreservesConstants

variable {K : Type} [Field K] {p : ℕ}

theorem ks_of_galois_element (g : HE.GK K) : PreservesConstantField (p := p) g := by
  have h : ∀ g' : HE.GK K, ∀ c ∈ HE.kSet (K := K) p, g' c ∈ HE.kSet (K := K) p := by
    rintro g' c ⟨n, hn, hc⟩
    exact ⟨n, hn, by rw [← map_pow, hc]⟩
  exact fun c hc => ⟨h g c hc, h g⁻¹ c hc⟩

theorem pStab_holds : TowerStable := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hXS g t ht
  have hk := ks_of_galois_element (p := p) g.1
  let s : CompositumWithConstants₂ p X.F ≃+* CompositumWithConstants₂ p X.F :=
    { toFun := fun x => ⟨g.1 x, mapL g hk x⟩
      invFun := fun x => ⟨g.1⁻¹ x, mapL g⁻¹ (ks_inv_of_ks hk) x⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (map_mul g.1 _ _)
      map_add' := fun x y => Subtype.ext (map_add g.1 _ _) }
  have hτ : ∀ x : CompositumWithConstants₂ p X.F, g.1.toRingEquiv (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K) x) =
      algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K) (s x) := fun x => rfl
  have hconst : ∀ (h : HE.GK K) (c : kF (K := K) p) (y : CompositumWithConstants₂ p X.F),
      (y : HE.Cl K) = h (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K) (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c)) →
      ∃ c' : kF (K := K) p, y = algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c' := by
    intro h c y hy
    refine ⟨⟨h c, map_mem_constantField h (fun c hc => (ks_of_galois_element (p := p) h c hc).1) c c.2⟩, ?_⟩
    apply (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)).injective
    rw [CompositumPlaceCompat.compat]
    show (y : HE.Cl K) = _
    rw [hy, CompositumPlaceCompat.compat]
  have hk' : ∀ c : kF (K := K) p, ∃ c' : kF (K := K) p,
      s (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c) = algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c' :=
    fun c => hconst g.1 c _ rfl
  have hS' : ∀ V ∈ PlacesOverExcludedSet p X, ∃ V' ∈ PlacesOverExcludedSet p X, V'.1 = V.1.comap s.symm.toRingHom := by
    rintro V ⟨w, hw, hwS⟩
    have hmem : ∀ c : kF (K := K) p, s.symm (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c) ∈ V.1 := by
      intro c
      obtain ⟨c', hc'⟩ := hconst g.1⁻¹ c (s.symm (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c)) rfl
      rw [hc']; exact V.2.1 c'
    have hne : V.1.comap s.symm.toRingHom ≠ ⊤ := by
      intro h
      apply V.2.2
      rw [eq_top_iff]
      intro x _
      have : s x ∈ V.1.comap s.symm.toRingHom := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this
    refine ⟨⟨V.1.comap s.symm.toRingHom, hmem, hne⟩,
      ⟨w.comap ((g.1⁻¹ : HE.GK K) : HE.Cl K →+* HE.Cl K), ?_, ?_⟩, rfl⟩
    · ext x
      show (g.1⁻¹ : HE.GK K) (x : HE.Cl K) ∈ w ↔ s.symm x ∈ V.1
      rw [← hw]
      rfl
    · have e : (w.comap ((g.1⁻¹ : HE.GK K) : HE.Cl K →+* HE.Cl K)).comap (algebraMap X.F (HE.Cl K)) =
          w.comap (algebraMap X.F (HE.Cl K)) := by
        ext x
        show (g.1⁻¹ : HE.GK K) (x : HE.Cl K) ∈ w ↔ (x : HE.Cl K) ∈ w
        have hfx : (g.1⁻¹ : HE.GK K) (x : HE.Cl K) = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (g⁻¹).2 x x.2
        rw [hfx]
      rw [e]; exact hwS
  exact HR.map_mem_tower_of_lies_over l (PlacesOverExcludedSet p X) g.1.toRingEquiv s hτ hk' hS' t ht

end TowerKernelAdmissible
end G
end PadicSections
