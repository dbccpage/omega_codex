import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem layerElementRootOfSplitProduct_holds : LayerElementRootOfSplitProduct := by
  intro k₁ L A _ _ _ _ _ l n S W hW N hN a ha
  classical
  have : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  have : FiniteDimensional L N := hN.1
  have : IsGalois L N := hN.2
  let M := ↥(twT k₁ L A l (Set.range S))
  let x : N := ⟨(a : M), ha⟩
  have hxi : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  have hspl : Splits ((minpoly L x).map (algebraMap L N)) := Normal.splits inferInstance x
  have hne : (minpoly L x).map (algebraMap L N) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hxi)
  have hroot : ∀ r ∈ ((minpoly L x).map (algebraMap L N)).roots, ((r : M)) ∈ W := by
    intro r hr
    have hr' : aeval r (minpoly L x) = 0 := by
      have := (mem_roots hne).1 hr
      rwa [IsRoot, eval_map, ← aeval_def] at this
    have hpr : minpoly L r = minpoly L x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxi) hr' (minpoly.monic hxi)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := L) (E := N)).1 hpr
    have hσ' : σ x = r := hσ
    have h1 : σ.liftNormal M (algebraMap N M x) = algebraMap N M r := by
      rw [AlgEquiv.liftNormal_commutes, hσ']
    have h2 : (σ.liftNormal M) (a : M) ∈ W := (hW _ _).2 a.2
    have h3 : algebraMap N M x = (a : M) := rfl
    rw [h3] at h1
    rw [h1] at h2
    exact h2
  let f : N → W := fun r => if h : ((r : M)) ∈ W then ⟨r, h⟩ else 0
  have hf : ∀ r ∈ ((minpoly L x).map (algebraMap L N)).roots, ((f r : W) : M) = algebraMap N M r := by
    intro r hr
    simp only [f, dif_pos (hroot r hr)]
    rfl
  let s : Multiset W := ((minpoly L x).map (algebraMap L N)).roots.map f
  let Q : Polynomial W := (s.map fun b => X - C b).prod
  have hkey : Q.map W.subtype = (minpoly L x).map (algebraMap L M) := by
    have e1 : (minpoly L x).map (algebraMap L M) =
        ((minpoly L x).map (algebraMap L N)).map (algebraMap N M) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [e1, hspl.eq_prod_roots_of_monic ((minpoly.monic hxi).map _)]
    simp only [Q, s, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 1
    apply Multiset.map_congr rfl
    intro r hr
    rw [← hf r hr]
    rfl
  let loc := grdOneLoc (algebraMap L M) (towerRingComapBase W) W (fun _ => Iff.rfl)
  have hlift : Q ∈ Polynomial.lifts loc := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m
    have hc : ((Q.coeff m : W) : M) = algebraMap L M ((minpoly L x).coeff m) := by
      have := congrArg (fun q => Polynomial.coeff q m) hkey
      simpa [Polynomial.coeff_map] using this
    have hmem : ((minpoly L x).coeff m) ∈ towerRingComapBase W := by
      show algebraMap L M ((minpoly L x).coeff m) ∈ W
      rw [← hc]; exact (Q.coeff m).2
    refine ⟨⟨_, hmem⟩, ?_⟩
    apply Subtype.ext
    exact hc.symm
  obtain ⟨P, hP⟩ := Polynomial.mem_lifts Q |>.1 hlift
  refine ⟨s, P, ?_, ?_, hP⟩
  · have hx : x ∈ ((minpoly L x).map (algebraMap L N)).roots := by
      rw [mem_roots hne, IsRoot, eval_map, ← aeval_def]
      exact minpoly.aeval L x
    refine Multiset.mem_map.2 ⟨x, hx, ?_⟩
    apply Subtype.ext
    rw [hf x hx]
    rfl
  · intro b hb
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb
    rw [hf r hr]
    exact r.2

end G
end PadicSections
