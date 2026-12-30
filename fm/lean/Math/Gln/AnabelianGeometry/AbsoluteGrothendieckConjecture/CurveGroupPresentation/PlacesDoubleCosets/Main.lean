import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.PlacesDoubleCosets.DoubleCosetOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.PlacesDoubleCosets.ValuationRingsOverPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension

namespace AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ClassGroupPTorsion Pointwise
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem placesDoubleCosets_statement : Dbl_Cut := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ m y S π ζ ν U ρ n1 b hy hS hc hs hζ hν hU hv hb
  have : Algebra.IsAlgebraic (RatFunc k) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans _ M _
  have : IsAlgClosure (RatFunc k) (AlgebraicClosure M) := ⟨inferInstance, this⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := compactSpace_geometricGroup (k := k) (Ω := AlgebraicClosure M)
  choose O o1 o2 using exists_valuationSubring_stabiliser_eq_procyclic hζ hν
  have lift : ∀ γ : GaM M, ∃ g : Geo k (AlgebraicClosure M), ∀ z : AlgebraicClosure M, g.1 z = γ z := fun γ =>
    ⟨⟨γ.restrictScalars (RatFunc k), mem_geometricGroup_of_isAlgClosed _⟩, fun _ => rfl⟩
  let P : Fin n1 → ValuationSubring (AlgebraicClosure M) → Prop := fun j A =>
    A.comap (algebraMap M (AlgebraicClosure M)) = (b j).1
  have h1 : ∀ j : Fin n1, ∃ (c : Fin (m + 1)) (g : Geo k (AlgebraicClosure M)), P j (g • O c) := fun j => by
    obtain ⟨c, hj⟩ := (liesOver_iff_singlePoleFunction_not_mem y (b j)).1 ((hS _).1 ((hb.2 _).2 ⟨j, rfl⟩))
    obtain ⟨A, hA⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := AlgebraicClosure M) (b j).1
    have a1 : liesOverPoleOf (singlePoleFunction y c) A := ⟨fun a => by
      have := (b j).2.1 a
      rwa [← hA, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this, by
      rwa [← hA, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at hj⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_liesOverPoleOf y c (o1 c) a1
    exact ⟨c, g, hA⟩
  choose cb t h1 using h1
  have h2 : ∀ (j : Fin n1) (A B : ValuationSubring (AlgebraicClosure M)), P j A →
      (P j B ↔ ∃ g : Geo k (AlgebraicClosure M), π g ∈ U ∧ g • A = B) := fun j A B hA => by
    constructor
    · intro hB
      obtain ⟨γ, hγ⟩ := valuationSubring_conj_of_isGalois (L := M) A B fun x => Iff.of_eq (congrArg (x ∈ ·) (hA.trans hB.symm))
      obtain ⟨g, hg⟩ := lift γ
      exact ⟨g, (hv.2 g).2 ⟨γ, hg⟩, (smul_valuationSubring_eq_iff₃ _ _ _).2 fun z => by rw [hg]; exact hγ z⟩
    · rintro ⟨g, hg, e⟩
      obtain ⟨γ, hγ⟩ := (hv.2 g).1 hg
      refine Eq.trans (ValuationSubring.ext _ _ fun x => ?_) hA
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, (smul_valuationSubring_eq_iff₃ _ _ _).1 e, hγ, γ.commutes]
  have h3 : ∀ (c : Fin (m + 1)) (g : Geo k (AlgebraicClosure M)), ∃ j : Fin n1, P j (g • O c) := fun c g => by
    have a1 := valuationSubring_over_smul (o1 c) g
    have a2 : algebraMap (RatFunc k) M (singlePoleFunction y c) ∉ (g • O c).comap (algebraMap M (AlgebraicClosure M)) := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact a1.2
    let V : Place k M := ⟨(g • O c).comap (algebraMap M (AlgebraicClosure M)), fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact a1.1 a, fun e => a2 (e ▸ ValuationSubring.mem_top _)⟩
    obtain ⟨j, hj⟩ := (hb.2 V).1 ((hS V).2 ((liesOver_iff_singlePoleFunction_not_mem y V).2 ⟨c, a2⟩))
    exact ⟨j, (congrArg Subtype.val hj).symm⟩
  refine ⟨cb, fun j => π (t j), doubleCoset_listing_of_orbit_representatives hc hs o2 h1 h2 h3 (fun j j' A a a' => hb.1 (Subtype.ext (a.symm.trans a')))
    fun c c' g e => index_eq_of_valuationSubring_over_points hy (valuationSubring_over_smul (o1 c) g) (e ▸ o1 c'), fun x hx j => ?_⟩
  obtain ⟨A, a1, a2⟩ := exists_point_stabiliser_image_iff_mem_procyclic hc hs hU o2 h1 h2 x hx j
  refine ⟨A, a1, fun f => Iff.trans ⟨?_, ?_⟩ (a2 f)⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨g, hg⟩ := lift γ
    exact ⟨g, (smul_valuationSubring_eq_iff₃ _ _ _).2 fun z => by rw [hg]; exact hγ.2 z, (hv.1 γ g hg).symm⟩
  · rintro ⟨g, hg, e⟩
    obtain ⟨γ, hγ⟩ := (hv.2 g).1 (e ▸ f.2)
    exact ⟨γ, ⟨a1, fun z => by rw [← hγ]; exact (smul_valuationSubring_eq_iff₃ _ _ _).1 hg z⟩, Subtype.ext ((hv.1 γ g hγ).trans e)⟩

end
end AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
