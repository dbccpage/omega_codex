import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.FilteredColimitSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PullbackLongExactSequence
variable {Λ : Type} [CommRing Λ] {S Y V : SmallScheme₂}
section les
variable {K₁ K₂ K₃ : D Λ S} (R : Tri K₁ K₂ K₃) (t : V ⟶ S)
def tp : Tri ((derivedEtalePullback Λ t).obj K₁) ((derivedEtalePullback Λ t).obj K₂) ((derivedEtalePullback Λ t).obj K₃) :=
  ⟨pl R.a t t (Category.comp_id _), pl R.b t t (Category.comp_id _), pl R.c t t (Category.comp_id _), Base.To.isDist_pl_triangle R t⟩
abbrev pa : PullbackHypercohomology K₁ t 0 →+ PullbackHypercohomology K₂ t 0 := hypercohomologyMapOfArrow R.a t t (Category.comp_id _) 0 0
abbrev pb' : PullbackHypercohomology K₂ t 0 →+ PullbackHypercohomology K₃ t 0 := hypercohomologyMapOfArrow R.b t t (Category.comp_id _) 0 0
abbrev pc : PullbackHypercohomology K₃ t 0 →+ PullbackHypercohomology K₁ t 1 := hypercohomologyMapOfArrow R.c t t (Category.comp_id _) 0 1
theorem ex2 (x : PullbackHypercohomology K₂ t 0) (h : pb' R t x = 0) : ∃ y, pa R t y = x :=
  ((tp R t).hypercohomology_exact_second 0 x).1 h
theorem ex3 (x : PullbackHypercohomology K₃ t 0) (h : pc R t x = 0) : ∃ y, pb' R t y = x :=
  ((tp R t).hypercohomology_exact_three 0 1 (by simp) x).1 h
theorem ba (y : PullbackHypercohomology K₁ t 0) : pb' R t (pa R t y) = 0 :=
  ((tp R t).hypercohomology_exact_second 0 (pa R t y)).2 ⟨y, rfl⟩
theorem cb (y : PullbackHypercohomology K₂ t 0) : pc R t (pb' R t y) = 0 :=
  ((tp R t).hypercohomology_exact_three 0 1 (by simp) (pb' R t y)).2 ⟨y, rfl⟩
theorem eq_zero_of_pa_eq_zero (h : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ t).obj K₃) (-1))) (y : PullbackHypercohomology K₁ t 0) (hy : pa R t y = 0) : y = 0 := by
  obtain ⟨z, rfl⟩ := ((tp R t).hypercohomology_exact_first (-1) 0 (by simp) y).1 hy
  rw [Subsingleton.elim z 0]
  exact map_zero ((tp R t).c.aw (-1) 0 (by simp))
end les
section glue
variable {X : SmallScheme₂} {ι : Type}
theorem sep_4lc (G : Sh Λ X) {U : X.Etale} {W : ι → X.Etale} (g : ∀ i, W i ⟶ U)
    (hg : ∀ x : U.left, ∃ i, x ∈ Set.range (g i).left) (τ τ' : G.obj.obj (op U))
    (h : ∀ i, G.obj.map (g i).op τ = G.obj.map (g i).op τ') : τ = τ' := by
  have hS : Sieve.ofArrows W g ∈ X.smallEtaleTopology U := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).2
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hg x))
  have hsh := ((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget (ModuleCat.{0} Λ))).obj G).property) _ hS
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hsh
  refine (hsh (fun i => G.obj.map (g i).op τ) (fun i i' Z gi gi' e => ?_)).unique (fun i => rfl) (fun i => (h i).symm)
  show G.obj.map gi.op (G.obj.map (g i).op τ) = G.obj.map gi'.op (G.obj.map (g i').op τ)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e]
variable (G : Sh Λ S) (t : Y ⟶ S)
abbrev ca : DerivedArrowOver t 0 ((singleTerm₂ Λ Y).obj ((pb Λ t).obj G)) ((singleTerm₂ Λ S).obj G) := DerivedArrowOver.ofSh (𝟙 _)
abbrev ka {v : V ⟶ Y} {s : V ⟶ S} (h : v ≫ t = s) : PullbackHypercohomology ((singleTerm₂ Λ S).obj G) s 0 →+ PullbackHypercohomology ((singleTerm₂ Λ Y).obj ((pb Λ t).obj G)) v 0 :=
  hypercohomologyMapOfArrow (ca G t) v s h 0 0
theorem ka_injective {v : V ⟶ Y} {s : V ⟶ S} (h : v ≫ t = s) : Function.Injective (ka G t h) :=
  (plw_bijective (ofSh_id_isCartesianOfDegree t G) v s h (by simp)).1
theorem ka_surjective {v : V ⟶ Y} {s : V ⟶ S} (h : v ≫ t = s) : Function.Surjective (ka G t h) :=
  (plw_bijective (ofSh_id_isCartesianOfDegree t G) v s h (by simp)).2
theorem trw_ka {V' : SmallScheme₂} {v : V ⟶ Y} {s : V ⟶ S} (h : v ≫ t = s) (b : V' ⟶ V) {v' : V' ⟶ Y} {s' : V' ⟶ S}
    (h' : v' ≫ t = s') (hv : b ≫ v = v') (hs : b ≫ s = s') (y) :
    trw _ b v v' hv 0 (ka G t h y) = ka G t h' (trw _ b s s' hs 0 y) :=
  transition_pullAlong (ca G t) v s h b v' s' h' hv hs (by simp) y
variable {V : ι → SmallScheme₂} (v : ∀ i, V i ⟶ Y) [∀ i, Etale (v i)]
abbrev cg (i : ι) : Scheme.Etale.mk (v i) ⟶ Scheme.Etale.mk (𝟙 Y) := etaleHomMk (v i) (Category.comp_id _)
theorem sec_res (i : ι) (y : PullbackHypercohomology ((singleTerm₂ Λ Y).obj ((pb Λ t).obj G)) (𝟙 Y) 0) :
    etSec ((pb Λ t).obj G) (Scheme.Etale.mk (v i)) (trw _ (v i) (𝟙 Y) (v i) (Category.comp_id _) 0 y) =
      ((pb Λ t).obj G).obj.map (cg v i).op (etSec ((pb Λ t).obj G) (Scheme.Etale.mk (𝟙 Y)) y) :=
  etSec_res _ (cg v i) y
theorem sep (hv : ∀ y : Y, ∃ i, y ∈ Set.range (v i)) (x y : PullbackHypercohomology ((singleTerm₂ Λ S).obj G) t 0)
    (h : ∀ i, trw _ (v i) t (v i ≫ t) rfl 0 x = trw _ (v i) t (v i ≫ t) rfl 0 y) : x = y := by
  apply ka_injective G t (Category.id_comp t)
  apply (etSec ((pb Λ t).obj G) (Scheme.Etale.mk (𝟙 Y))).injective
  refine sep_4lc _ (cg v) hv _ _ fun i => ?_
  have e (z) := (sec_res G t v i (ka G t (Category.id_comp t) z)).symm
  refine (e x).trans (Eq.trans ?_ (e y).symm)
  rw [trw_ka G t (Category.id_comp t) (v i) (v' := v i) rfl (Category.comp_id _) rfl,
    trw_ka G t (Category.id_comp t) (v i) (v' := v i) rfl (Category.comp_id _) rfl, h i]
theorem glue (hv : ∀ y : Y, ∃ i, y ∈ Set.range (v i)) (x : ∀ i, PullbackHypercohomology ((singleTerm₂ Λ S).obj G) (v i ≫ t) 0)
    (hx : ∀ i j (Z : SmallScheme₂) (p : Z ⟶ V i) (p' : Z ⟶ V j) (s : Z ⟶ S) (h : p ≫ v i ≫ t = s) (h' : p' ≫ v j ≫ t = s),
      p ≫ v i = p' ≫ v j → trw _ p (v i ≫ t) s h 0 (x i) = trw _ p' (v j ≫ t) s h' 0 (x j)) :
    ∃ y : PullbackHypercohomology ((singleTerm₂ Λ S).obj G) t 0, ∀ i, trw _ (v i) t (v i ≫ t) rfl 0 y = x i := by
  let F := (pb Λ t).obj G
  obtain ⟨τ, hτ⟩ := glue_4lc F (cg v) hv (fun i => etSec F (Scheme.Etale.mk (v i)) (ka G t rfl (x i))) (fun i j => by
    refine (etSec_res F (etaleFibreProductFst (cg v i) (cg v j)) _).symm.trans (Eq.trans (congrArg _ ?_) (etSec_res F (etaleFibreProductSnd (cg v i) (cg v j)) _))
    have e := etaleFibreProduct_w (cg v i) (cg v j)
    have e' : (etaleFibreProductFst (cg v i) (cg v j)).left ≫ v i = (etaleFibreProductSnd (cg v i) (cg v j)).left ≫ v j :=
      congrArg (fun a => a.left) e
    have w1 := e_w (etaleFibreProductFst (cg v i) (cg v j))
    have w2 := e_w (etaleFibreProductSnd (cg v i) (cg v j))
    refine (trw_ka G t rfl _ (s' := eh (etaleFibreProduct (cg v i) (cg v j)) ≫ t) rfl w1
      (by rw [← Category.assoc]; exact congrArg (· ≫ t) w1) (x i)).trans
      (Eq.trans (congrArg _ ?_) (trw_ka G t rfl _ (s' := eh (etaleFibreProduct (cg v i) (cg v j)) ≫ t) rfl w2
      (by rw [← Category.assoc]; exact congrArg (· ≫ t) w2) (x j)).symm)
    exact hx i j _ _ _ _ _ _ e')
  obtain ⟨y, hy⟩ := ka_surjective G t (Category.id_comp t) ((etSec F (Scheme.Etale.mk (𝟙 Y))).symm τ)
  refine ⟨y, fun i => ?_⟩
  apply ka_injective G t (v := v i) rfl
  apply (etSec F (Scheme.Etale.mk (v i))).injective
  rw [← trw_ka G t (Category.id_comp t) (v i) (v' := v i) rfl (Category.comp_id _) rfl, hy]
  refine (sec_res G t v i _).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact hτ i
end glue
end PullbackLongExactSequence
end UniformisedCohomology
