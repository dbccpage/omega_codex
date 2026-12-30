import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.StalkBounds
open CategoryTheory Limits AlgebraicGeometry Opposite CoproductsFromFiniteFiltered
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

section generic
variable {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E] [HasFiniteCoproducts C]
  {ι : Type} (S : ι → C)

theorem finsum_zero (P : C ⥤ E) (P' : E ⥤ E) [P.Additive] [P'.Additive] (A : E)
    (h : ∀ i (d : A ⟶ P'.obj (P.obj (S i))), d = 0) (j : Finset (Discrete ι))
    (c : A ⟶ P'.obj (P.obj ((liftToFinsetObj (Discrete.functor S)).obj j))) : c = 0 := by
  classical
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
  let S' : j → C := fun x => S x.1.as
  have key : ∀ c : A ⟶ P'.obj (P.obj (∐ S')), c = 0 := by
    intro c
    let e := biproduct.isoCoproduct S'
    have e1 : 𝟙 (∐ S') = ∑ i, (e.inv ≫ biproduct.π S' i) ≫ (biproduct.ι S' i ≫ e.hom) := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.inv_hom_id]
    rw [← Category.comp_id c, ← P'.map_id, ← P.map_id, e1, Functor.map_sum, Functor.map_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, h i.1.as (c ≫ _), zero_comp]
  exact key c

theorem exists_filt [HasColimitsOfSize.{0,0} C] (P : C ⥤ E) (P' : E ⥤ E) [P.Additive] [P'.Additive] (A : E)
    (h : ∀ i, Subsingleton (A ⟶ P'.obj (P.obj (S i)))) {F : C} (m : ∀ i, S i ⟶ F) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (G : J ⥤ C) (c : Cocone G) (_ : IsColimit c)
      (Φ : c.pt ⟶ F), (∀ j, Subsingleton (A ⟶ P'.obj (P.obj (G.obj j)))) ∧ ∀ i, ∃ a, a ≫ Φ = m i := by
  classical
  exact ⟨Finset (Discrete ι), inferInstance, inferInstance, _, _, isColimitFiniteSubproductsCocone S, Sigma.desc m,
    fun j => sub_of_all_zero (finsum_zero S P P' A (fun i d => Subsingleton.elim _ _) j),
    fun i => ⟨Sigma.ι S i, Sigma.ι_desc m i⟩⟩
end generic

theorem exists_sheaf_factor_subsingleton_cohomology [IsQuasiCompactSeparated X] {ι : Type} (S : ι → Sh Λ X) (n : ℤ)
    (h : ∀ i, Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj (S i)) n)) {F : Sh Λ X} (m : ∀ i, S i ⟶ F) :
    ∃ (G : Sh Λ X) (Φ : G ⟶ F), Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj G) n) ∧ ∀ i, ∃ a, a ≫ Φ = m i := by
  obtain ⟨J, _, _, G, c, hc, Φ, h1, h2⟩ := exists_filt S (singleTerm₂ Λ X) (shiftFunctor (D Λ X) n)
    ((derivedEtalePullback Λ (𝟙 X)).obj (done Λ X)) h m
  refine ⟨c.pt, Φ, sub_of_all_zero fun x => ?_, h2⟩
  obtain ⟨j, y, hy⟩ := colim_surj G c hc n x
  have : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj (G.obj j)) n) := h1 j
  obtain rfl : y = 0 := Subsingleton.elim _ _
  exact hy.symm.trans (DerivedArrowOver.actLinearMap _ n n (by simp)).map_zero

end EtaleCohomologyTheory
