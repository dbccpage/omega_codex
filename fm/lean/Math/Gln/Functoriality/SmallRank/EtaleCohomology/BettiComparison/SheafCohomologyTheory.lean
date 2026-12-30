import Gln.Functoriality.SmallRank.HomologicalAlgebra.CohomologyTheories.Syzygies
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.SheafMaps
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace AbstractCohomologySyzygies
open UniformisedCohomology UniformisedCohomology.SheafMapCohomologyBijective
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

variable (Λ X) in
def shD : CohomologicalDeltaFunctor Λ (C := Sh Λ X) (fun F m => EtaleHypercohomology ((singleTerm₂ Λ X).obj F) m) where
  act a m := (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).actLinearMap m m
  act_comp a b m x := shAct_comp a b m x
  dl hS m m' h := (Tri.ofSES hS).c.actLinearMap m m' h
  exA hS m m' h x := ⟨exA (Tri.ofSES hS) m m' h x, fun ⟨y, hy⟩ => by rw [← hy]; exact ac (Tri.ofSES hS) m m' h y⟩
  exB hS m x := ⟨exB (Tri.ofSES hS) m x, fun ⟨y, hy⟩ => by rw [← hy]; exact ba (Tri.ofSES hS) m y⟩
  exC hS m m' h x := exC (Tri.ofSES hS) m m' h x

theorem sheafCohomology_connecting_naturality {S S' : ShortComplex (Sh Λ X)} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (m m' : ℤ)
    (h : 1 + m = m') (x : EtaleHypercohomology ((singleTerm₂ Λ X).obj S.X₃) m) :
    (shD Λ X).act φ.τ₁ m' ((shD Λ X).dl hS m m' h x) = (shD Λ X).dl hS' m m' h ((shD Λ X).act φ.τ₃ m x) := by
  have e := congrArg (extEquiv _ _ 1) (ShortComplex.ShortExact.extClass_naturality hS hS' φ)
  rw [extEquiv_comp, extEquiv_comp, extEquiv_mk₀, extEquiv_mk₀, extEquiv_extClass, extEquiv_extClass] at e
  show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map φ.τ₁)).act ((Tri.ofSES hS).c.act x m') m' =
    (Tri.ofSES hS').c.act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map φ.τ₃)).act x m) m'
  rw [DerivedArrowOver.act_act _ _ x (Category.comp_id _) h (by omega) (zero_add 1),
    DerivedArrowOver.act_act _ _ x (Category.id_comp _) (by omega) h (add_zero 1)]
  exact congrArg (fun z : DerivedArrowOver (𝟙 X) 1 _ _ => z.act x m' h) e

theorem c_nat (f : Y ⟶ X) {S : ShortComplex (Sh Λ X)} {S' : ShortComplex (Sh Λ Y)} (hS : S.ShortExact)
    (hS' : S'.ShortExact) (u₁ : (pb Λ f).obj S.X₁ ⟶ S'.X₁) (u₂ : (pb Λ f).obj S.X₂ ⟶ S'.X₂)
    (u₃ : (pb Λ f).obj S.X₃ ⟶ S'.X₃) (w₁ : (pb Λ f).map S.f ≫ u₂ = u₁ ≫ S'.f)
    (w₂ : (pb Λ f).map S.g ≫ u₃ = u₂ ≫ S'.g) :
    (DerivedArrowOver.ofSh u₁).comp (Tri.ofSES hS).c f 1 = (Tri.ofSES hS').c.comp (DerivedArrowOver.ofSh u₃) f 1 := by
  have e := congrArg (extEquiv _ _ 1) (ext_nat (pb Λ f) hS hS' u₁ u₂ u₃ w₁ w₂)
  rw [extEquiv_comp, extEquiv_comp, extEquiv_mk₀, extEquiv_mk₀, extEquiv_extClass] at e
  have e0 : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map u₁)).comp
    (extEquiv _ _ 1 (hS.extClass.mapExactFunctor (pb Λ f))) (𝟙 _) 1 =
    (Tri.ofSES hS').c.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map u₃)) (𝟙 _) 1 := e
  have eZ : DerivedArrowOver.ofSh u₁ = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map u₁)).comp (DerivedArrowOver.ofSh (𝟙 _)) f 0 := by
    rw [ofD_single_map_comp_ofSh, Category.id_comp]
  have eC : DerivedArrowOver.ofSh u₃ = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map u₃)).comp (DerivedArrowOver.ofSh (𝟙 _)) f 0 := by
    rw [ofD_single_map_comp_ofSh, Category.id_comp]
  have em : (extEquiv ((pb Λ f).obj S.X₃) ((pb Λ f).obj S.X₁) 1
      (hS.extClass.mapExactFunctor (pb Λ f))).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj S.X₃))) f 1 =
      (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj S.X₁))).comp (Tri.ofSES hS).c f 1 := by
    have := extEquiv_map (Λ := Λ) f hS.extClass
    rw [extEquiv_extClass] at this
    exact this
  rw [eZ, eC, DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp f) (Category.comp_id f) (Category.comp_id f) (add_zero 0)
    (zero_add 1) (zero_add 1), ← em, ← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp f)
    (Category.id_comp f) (zero_add 1) (add_zero 1) (add_zero 1), e0,
    DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp f) (Category.id_comp f) (add_zero 1) (add_zero 0)
    (add_zero 1)]

theorem sheafCohomology_actionOverFunctor (f : Y ⟶ X) : CohomologyActionOverFunctor (shD Λ X) (shD Λ Y) (pb Λ f) (fun _ _ u m x => (DerivedArrowOver.ofSh u).act x m) where
  zero _ _ u m := ((DerivedArrowOver.ofSh u).actLinearMap m m).map_zero
  sq {A B A' B' a b u v} h m x := by
    show (DerivedArrowOver.ofSh v).act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).act x m) m =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map b)).act ((DerivedArrowOver.ofSh u).act x m) m
    rw [DerivedArrowOver.act_act _ _ x (Category.comp_id f) (by omega) (by omega) (add_zero 0),
      DerivedArrowOver.act_act _ _ x (Category.id_comp f) (by omega) (by omega) (add_zero 0), ofSh_comp_ofD_single_map, ofD_single_map_comp_ofSh, h]
  dn hS hS' u₁ u₂ u₃ w₁ w₂ m m' h x := by
    show (DerivedArrowOver.ofSh u₁).act ((Tri.ofSES hS).c.act x m') m' = (Tri.ofSES hS').c.act ((DerivedArrowOver.ofSh u₃).act x m) m'
    rw [DerivedArrowOver.act_act _ _ x (Category.comp_id f) h (by omega) (zero_add 1),
      DerivedArrowOver.act_act _ _ x (Category.id_comp f) (by omega) h (add_zero 1), c_nat f hS hS' u₁ u₂ u₃ w₁ w₂]

end AbstractCohomologySyzygies
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace AbstractCohomologySyzygies
open UniformisedCohomology UniformisedCohomology.SheafMapCohomologyBijective
variable {Λ : Type} [CommRing Λ] {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] {n : ℕ}

theorem hyp_etale_sheaf_cohomology [CHaus T] (hCP : VanishingOfZeroAtClosedPoints Λ) (hB : ∃ B, CohomologicalDimLE T Λ B) (X : AcyclicResolutionData Λ T n) :
    Hyp (shD Λ (SpecContinuousFunctions T)) n X.P X.d X.A X.ε :=
  Hyp.ofPts (fun t : T => pb Λ (evalPoint t)) (fun a _ h m => shAct_bij hCP a h m) X.dd X.dε X.ex0 X.ex X.van hB

theorem delta_eq (X : AcyclicResolutionData Λ T n) : X.δ = fun k => (shD Λ (SpecContinuousFunctions T)).act (X.d k) n := rfl

def etaleCohomologyComparisonIso [CHaus T] (hCP : VanishingOfZeroAtClosedPoints Λ) (hB : ∃ B, CohomologicalDimLE T Λ B) (X : AcyclicResolutionData Λ T n) (k : ℕ) :
    EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) (n - (k + 1)) ≃ₗ[Λ]
      (LinearMap.ker (X.δ k) ⧸ (LinearMap.range (X.δ (k + 1))).comap (LinearMap.ker (X.δ k)).subtype) :=
  (hyp_etale_sheaf_cohomology hCP hB X).θ X.δ (delta_eq X) k (n - (k + 1)) (by omega)

theorem comparisonIso_naturality_map [CHaus T] (hCP : VanishingOfZeroAtClosedPoints Λ) (hB : ∃ B, CohomologicalDimLE T Λ B) (X Y : AcyclicResolutionData Λ T n) (g : X.Map Y) (k : ℕ)
    (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) (n - (k + 1))) (x : LinearMap.ker (X.δ k))
    (h : etaleCohomologyComparisonIso hCP hB X k c = Submodule.Quotient.mk x) :
    ∃ hx : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (g.f (k + 1)))).act x.1 n ∈ LinearMap.ker (Y.δ k),
      etaleCohomologyComparisonIso hCP hB Y k ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map g.a)).act c (n - (k + 1))) = Submodule.Quotient.mk ⟨_, hx⟩ :=
  Hyp.nat_id sheafCohomology_connecting_naturality (hyp_etale_sheaf_cohomology hCP hB X) (hyp_etale_sheaf_cohomology hCP hB Y) X.δ (delta_eq X) Y.δ (delta_eq Y) g.f g.a g.wd g.wε k
    (n - (k + 1)) (by omega) c x h _ _ rfl rfl

theorem comparisonIso_naturality_mapOver [CHaus T] [CHaus T'] (hCP : VanishingOfZeroAtClosedPoints Λ) (hB : ∃ B, CohomologicalDimLE T Λ B) (hB' : ∃ B, CohomologicalDimLE T' Λ B) (φ : C(T', T))
    (X : AcyclicResolutionData Λ T n) (Y : AcyclicResolutionData Λ T' n) (g : AcyclicResolutionData.MapOver Λ φ X Y) (k : ℕ)
    (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) (n - (k + 1))) (x : LinearMap.ker (X.δ k))
    (h : etaleCohomologyComparisonIso hCP hB X k c = Submodule.Quotient.mk x) :
    ∃ hx : (g.f (k + 1)).act x.1 n ∈ LinearMap.ker (Y.δ k),
      etaleCohomologyComparisonIso hCP hB' Y k (g.a.act c (n - (k + 1))) = Submodule.Quotient.mk ⟨_, hx⟩ := by
  obtain ⟨u, α, hu, hα, wd, wε⟩ := resolutionMapFromSheafMaps_holds Λ T T' n φ X Y g
  exact Hyp.nat (sheafCohomology_actionOverFunctor (spc φ)) (hyp_etale_sheaf_cohomology hCP hB X) (hyp_etale_sheaf_cohomology hCP hB' Y) X.δ (delta_eq X) Y.δ (delta_eq Y) u α wd wε k
    (n - (k + 1)) (by omega) c x h _ _ (by rw [hu]) (by rw [hα])

theorem resolutionComputesCohomology_of_stCP (Λ : Type) [CommRing Λ] (hCP : UniformisedCohomology.VanishingOfZeroAtClosedPoints Λ) : UniformisedCohomology.ResolutionComputesCohomology Λ := fun _ =>
  ⟨fun _ _ _ B hB X m hm => (hyp_etale_sheaf_cohomology hCP ⟨B, hB⟩ X).subsingleton_cohomology_of_lt₃ m hm,
    fun _ _ _ B hB X => ⟨(hyp_etale_sheaf_cohomology hCP ⟨B, hB⟩ X).surj, (hyp_etale_sheaf_cohomology hCP ⟨B, hB⟩ X).ker⟩,
    fun _ _ _ hB X k => etaleCohomologyComparisonIso hCP hB X k, fun _ _ _ hB X Y g k c x h => comparisonIso_naturality_map hCP hB X Y g k c x h,
    fun _ _ _ _ _ _ hB hB' φ X Y g k c x h => comparisonIso_naturality_mapOver hCP hB hB' φ X Y g k c x h⟩

end AbstractCohomologySyzygies
end UniformisedCompactification
end
end
