import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.LocalIdeles
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

section
open scoped NumberField.LiesOver
theorem inf_map (u : InfinitePlace K) : ∃ f : (u.comap (algebraMap F K)).Completion →+* u.Completion,
    Continuous f ∧ ∀ y : F, f (algebraMap F _ y) = algebraMap K _ (algebraMap F K y) := by
  have : u.LiesOver (u.comap (algebraMap F K)) := ⟨rfl⟩
  refine ⟨NumberField.LiesOver.completionMap, NumberField.LiesOver.continuous_completionMap, fun y => ?_⟩
  have h := (IsScalarTower.algebraMap_apply F (u.comap (algebraMap F K)).Completion u.Completion y).symm
  rw [RingHom.algebraMap_toAlgebra] at h
  rw [h]
  rfl
end

def AdeleInclusionCompatible (ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K) : Prop :=
  (∀ (a : RamanujanSelberg.Ad F) (u : RamanujanSelberg.Pl K) (e : Ext (lf (u.under (𝓞 F))) (lf u)), e.Over → (ι a).2 u = e.f (a.2 (u.under (𝓞 F)))) ∧
  (∀ (a : RamanujanSelberg.Ad F) (u : InfinitePlace K) (f : (u.comap (algebraMap F K)).Completion →+* u.Completion), Continuous f →
    (∀ y : F, f (algebraMap F _ y) = algebraMap K _ (algebraMap F K y)) → (ι a).1 u = f (a.1 (u.comap (algebraMap F K))))

def cpI (p : InfinitePlace K) : RamanujanSelberg.Ad K →* p.Completion where
  toFun a := a.1 p
  map_one' := rfl
  map_mul' _ _ := rfl
def cpF (p : RamanujanSelberg.Pl K) : RamanujanSelberg.Ad K →* p.adicCompletion K where
  toFun a := a.2 p
  map_one' := rfl
  map_mul' _ _ := rfl

theorem prod_fst {ι' : Type} (s : Finset ι') (X : ι' → RamanujanSelberg.Ad K) (p : InfinitePlace K) :
    (∏ i ∈ s, X i).1 p = ∏ i ∈ s, (X i).1 p := map_prod (cpI p) X s
theorem prod_snd {ι' : Type} (s : Finset ι') (X : ι' → RamanujanSelberg.Ad K) (p : RamanujanSelberg.Pl K) :
    (∏ i ∈ s, X i).2 p = ∏ i ∈ s, (X i).2 p := map_prod (cpF p) X s

theorem iota_inf_one {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hι : AdeleInclusionCompatible ι) (a : RamanujanSelberg.Ad F) (ha : a.1 = 1) (p : InfinitePlace K) :
    (ι a).1 p = 1 := by
  obtain ⟨f, hf, hf'⟩ := inf_map (F := F) p
  rw [hι.2 a p f hf hf', ha]
  exact map_one f

theorem iota_fin_one (hS : LocalCorrespondence.LocalDataNonempty) {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hι : AdeleInclusionCompatible ι) (a : RamanujanSelberg.Ad F) (p : RamanujanSelberg.Pl K)
    (ha : a.2 (p.under (𝓞 F)) = 1) : (ι a).2 p = 1 := by
  obtain ⟨e, he⟩ := ArtinGaloisProofs.WeilDeligneProjectionFormula.ext_at (F := F) hS p (p.under (𝓞 F)) rfl
  rw [hι.1 a p e he, ha, map_one]

theorem iota_fin_at {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hι : AdeleInclusionCompatible ι) (p : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (h : p.under (𝓞 F) = v)
    (e : Ext (lf v) (lf p)) (he : e.Over) (b : (lf v).Kˣ) : (ι (finitePlaceIdele₂ v b : RamanujanSelberg.Ad F)).2 p = e.f b := by
  subst h
  rw [hι.1 _ p e he, jF_finite_component_self]

theorem map_finiteIdele_eq_prod (hS : LocalCorrespondence.LocalDataNonempty) {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hι : AdeleInclusionCompatible ι)
    (v : RamanujanSelberg.Pl F) {k : ℕ} (u : Fin k ≃ {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}) (e : ∀ i, Ext (lf v) (lf (u i).1))
    (he : ∀ i, (e i).Over) (b : (lf v).Kˣ) :
    Units.map ι.toMonoidHom (finitePlaceIdele₂ v b) = ∏ i, finitePlaceIdele₂ (u i).1 (Units.map (e i).f.toMonoidHom b) := by
  apply Units.ext
  rw [Units.coe_map, Units.coe_prod]
  refine Prod.ext (α := InfiniteAdeleRing K) (β := IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ?_ ?_
  · funext p
    show (ι (finitePlaceIdele₂ v b : RamanujanSelberg.Ad F)).1 p = (∏ i, (finitePlaceIdele₂ (u i).1 (Units.map (e i).f.toMonoidHom b) : RamanujanSelberg.Ad K)).1 p
    rw [iota_inf_one hι _ (finiteIdele_fst v b), prod_fst]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rw [finiteIdele_fst]; rfl
  · apply RestrictedProduct.ext
    intro p
    show (ι (finitePlaceIdele₂ v b : RamanujanSelberg.Ad F)).2 p = (∏ i, (finitePlaceIdele₂ (u i).1 (Units.map (e i).f.toMonoidHom b) : RamanujanSelberg.Ad K)).2 p
    rw [prod_snd]
    by_cases hp : p.under (𝓞 F) = v
    · obtain ⟨i, hui⟩ : ∃ i, (u i).1 = p := ⟨u.symm ⟨p, hp⟩, by rw [Equiv.apply_symm_apply]⟩
      rw [Finset.prod_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
      · subst hui
        rw [iota_fin_at hι _ v (u i).2 (e i) (he i), jF_finite_component_self]; rfl
      · refine jF_finite_component_of_ne _ _ (fun h' => hj (u.injective (Subtype.ext ?_))) _
        rw [hui, h']
    · rw [iota_fin_one hS hι _ p (jF_finite_component_of_ne _ _ hp b)]
      refine (Finset.prod_eq_one fun i _ => jF_finite_component_of_ne _ _ (fun h' => hp ?_) _).symm
      rw [h']; exact (u i).2

end ArtinGaloisProofs.DeterminantRankOneFamily
