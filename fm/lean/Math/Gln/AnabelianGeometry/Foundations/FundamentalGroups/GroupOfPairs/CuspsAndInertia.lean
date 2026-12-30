import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {K : Type} [Field K] {l : ℕ} {n : ℕ} {a : Fin n → Option (HE.Cl K)}

theorem exists_towerPlace_over_point (l : ℕ) (a : Fin n → Option (HE.Cl K)) (i : Fin n) :
    ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ W.1 := by
  obtain ⟨V, hV⟩ := exists_place_over_point (HE.Cl K) (a i)
  obtain ⟨W, hW⟩ := PadicSections.K.PlaceExtensionExistence.ext_exists (F := RatFunc (HE.Cl K)) (K := MarkedLineTower l a) V.1
  refine ⟨⟨W, ?_, fun c => (hW _).2 (V.2.1 c)⟩, V, hV, ?_⟩
  · rintro rfl
    apply V.2.2
    exact eq_top_iff.2 fun x _ => (hW x).1 trivial
  · ext x
    exact hW x

theorem exists_twStab_eq_closure_zpowers (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    ∃ σ : MarkedLineGaloisGroup l a, twStab W = (Subgroup.zpowers σ).topologicalClosure := by
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := HE.Cl K) l hl hl0
  have hb : twBase (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l :=
    towerBase_ratFunc l hl hl0
  have h := canonical_inertia_generators (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l
    (ptS a) hb z hz W
  obtain ⟨si, hsi, -⟩ := h.1
  exact ⟨si, h.2 si hsi⟩

theorem exists_cuspsGenerateInertia [IsTopologicalGroup (TowerAutPairGroup l a)] (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) :
    ∃ c0 : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c0 := by
  choose W hW using exists_towerPlace_over_point (K := K) l a
  choose σ hσ using fun i => exists_twStab_eq_closure_zpowers (a := a) hl hl0 (W i)
  let m : MarkedLineGaloisGroup l a ≃* (towerPairProj l a).ker := MulEquiv.ofBijective _ (deckToTowerPairKer_bijective l a)
  let h : MarkedLineGaloisGroup l a ≃ₜ (towerPairProj l a).ker :=
    m.toEquiv.toHomeomorphOfContinuousOpen (continuous_deckToTowerPairKer l a) (isOpenMap_deckToTowerPairKer l a)
  refine ⟨fun i => deckToTowerPairKer l a (σ i), fun i => ⟨W i, hW i, ?_⟩⟩
  rw [hσ i]
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    ← MonoidHom.map_zpowers, Subgroup.coe_map]
  exact h.image_closure _

theorem inertiaInnerOutside_towerPairProj {S₀ : Set (ValuationSubring K)} (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a))
    (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (hF : ∀ g, FixesLineCoordinate l a (s g)) (hc : ∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x))
    (hin : ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∀ g, HE.InertAt g u →
      ∀ (σ : MarkedLineGaloisGroup l a) x, s g (σ x) = σ (s g x)) :
    InertiaInnerOutside (towerPairProj l a) S₀ := by
  intro u hu hb e he
  let t := towerPairSection s hm hF hc (towerPairProj l a e)
  refine ⟨e * t⁻¹, ?_, fun x hx => ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv]
    show towerPairProj l a e * (towerPairProj l a e)⁻¹ = 1
    exact mul_inv_cancel _
  · obtain ⟨σ, hσ⟩ := deckToTowerPairKer_surjective l a ⟨x, hx⟩
    have hx' : x = ((deckToTowerPairKer l a σ : (towerPairProj l a).ker) : TowerAutPairGroup l a) := by rw [hσ]
    have hcm : t * x = x * t := by
      rw [hx']
      apply Subtype.ext
      refine Prod.ext ?_ (RingEquiv.ext fun z => ?_)
      · show towerPairProj l a e * 1 = 1 * towerPairProj l a e
        rw [mul_one, one_mul]
      · show s (towerPairProj l a e) (σ z) = σ (s (towerPairProj l a e) z)
        exact hin u hu hb _ he σ z
    calc e * x * e⁻¹ = (e * t⁻¹) * (t * x) * t⁻¹ * (e * t⁻¹)⁻¹ := by group
      _ = (e * t⁻¹) * (x * t) * t⁻¹ * (e * t⁻¹)⁻¹ := by rw [hcm]
      _ = (e * t⁻¹) * x * (e * t⁻¹)⁻¹ := by group

end HR
end G
end PadicSections
