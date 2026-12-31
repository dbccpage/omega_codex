import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.SimplicialKTheory.Pushouts
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.SimplicialKTheory.Duality
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.CohomologyTheory
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.FiniteRealisation
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Simp
open CategoryTheory Limits Simplicial

variable (T : Cohomology) {A B C D : SSet.{0}} [A.Finite] [B.Finite] [C.Finite] [D.Finite]
  {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D}

def re (X : SSet.{0}) [X.Finite] : CompHaus.{0} := .of (SSet.toTop.obj X)
def rm (f : A ⟶ B) : C(re A, re B) := (SSet.toTop.map f).hom

theorem realisationMap_id : rm (𝟙 A) = .id _ := congrArg TopCat.Hom.hom (SSet.toTop.map_id A)
theorem realisationMap_comp (f : A ⟶ B) (u : B ⟶ D) : (rm u).comp (rm f) = rm (f ≫ u) := congrArg TopCat.Hom.hom (SSet.toTop.map_comp f u).symm

theorem glue [Mono f] (s : IsPushout f g u v) : IsGlue (rm f) (rm g) (rm u) (rm v) :=
  IsGlue.of_isPushout (s.map SSet.toTop) (injective_toTop f)

theorem subsingleton_initial (h : IsInitial A) (i) : Subsingleton (T.H i (re A)) :=
  have : IsEmpty (re A) := Function.isEmpty (β := Empty) ((h.isInitialObj SSet.toTop).to (.of Empty)).hom
  T.empty i _

instance (n : ℕ) : ContractibleSpace (re Δ[n]) :=
  have := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : ContractibleSpace (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
    ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.trans (.setCongr (t := _root_.stdSimplex ℝ (Fin (n + 1))) (Set.ext fun f =>
      ⟨by rintro ⟨t, rfl⟩; exact ⟨t.nonneg, by simp [Finsupp.sum_fintype]⟩,
       fun h => ⟨⟨Finsupp.equivFunOnFinite.symm f, h.1, by simpa [Finsupp.sum_fintype] using h.2⟩, rfl⟩⟩))).contractibleSpace
  (SimplexCategory.toTopHomeo.{0} ⦋n⦌).contractibleSpace

theorem bijective_contractible {X Y : CompHaus.{0}} [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) (i) :
    Function.Bijective (T.map i f) := by
  have (X : CompHaus.{0}) [ContractibleSpace X] (f : C(X, X)) (x) : T.map i f x = x := by
    obtain ⟨y, h⟩ := id_nullhomotopic X
    rw [T.homotopic i (f := f) (g := .id X) ((h.comp (.refl f)).trans h.symm), T.map_id]
  exact Function.bijective_iff_has_inverse.2 ⟨T.map i (.const _ (Classical.arbitrary X)), fun x => by rw [T.map_map, this],
    fun x => by rw [T.map_map, this]⟩

instance finite_H (X : SSet.{0}) [X.Finite] (i) : Module.Finite ℤ (T.H i (re X)) := by
  refine cell_induction (fun X _ => ∀ i, Module.Finite ℤ (T.H i (re X))) (fun X _ h i => ?_) (fun n i => ?_) ?_ X i
  · have := subsingleton_initial T h i
    infer_instance
  · have := T.point i (.of Unit)
    exact .of_surjective (T.map i (X := re Δ[n]) (Y := .of Unit) (.const _ ())).toIntLinearMap (bijective_contractible T _ i).2
  · intro A B C D _ _ _ _ f g u v _ s _ _ _ i
    obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by ring⟩
    have := isNoetherian_of_range_eq_ker (T.δ (glue s) i).toIntLinearMap
      ((T.map (i + 1) (rm u)).toIntLinearMap.prod (T.map (i + 1) (rm v)).toIntLinearMap) (by
        ext x; exact (Prod.mk_eq_zero.trans (T.exact₁ (glue s) i x)).symm)
    infer_instance

variable (p : ℕ) [Fact p.Prime]

def pre {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) : (N →+ Q p) →ₗ[ℤ_[p]] M →+ Q p :=
  ⟨⟨fun φ => φ.comp f, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def dual (i : ℤ) : FinFun ℤ_[p] where
  obj X _ := .of _ (T.H i (re X) →+ Q p)
  map f := pre p (T.map i (rm f))
  map_id φ := AddMonoidHom.ext fun x => congrArg φ (by rw [realisationMap_id, T.map_id])
  map_map f g φ := AddMonoidHom.ext fun x => congrArg φ (by rw [T.map_map, realisationMap_comp])

variable [Mono f] (s : IsPushout f g u v) (i : ℤ)

def bd : (dual T p (i + 1)).obj D →ₗ[ℤ_[p]] (dual T p i).obj A := pre p (T.δ (glue s) i)

theorem bd_natural {A' B' C' D' : SSet.{0}} [A'.Finite] [B'.Finite] [C'.Finite] [D'.Finite]
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {u' : B' ⟶ D'} {v' : C' ⟶ D'} [Mono f'] (s' : IsPushout f' g' u' v')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D') (hf : f ≫ b = a ≫ f') (hu : u ≫ d = b ≫ u') (hv : v ≫ d = c ≫ v') :
    ∀ x, (dual T p i).map a (bd T p s i x) = bd T p s' i ((dual T p (i + 1)).map d x) := fun φ : _ →+ Q p =>
  AddMonoidHom.ext fun x => congrArg φ (T.δ_natural (glue s) (glue s') (rm a) (rm b) (rm c) (rm d) (by simp only [realisationMap_comp, hf])
    (by simp only [realisationMap_comp, hu]) (by simp only [realisationMap_comp, hv]) i x)

theorem bd_exact₁ : ∀ x, (dual T p i).map f x = 0 ∧ (dual T p i).map g x = 0 ↔ ∃ w, bd T p s i w = x := by
  change ∀ x : _ →+ Q p, x.comp (T.map i (rm f)) = 0 ∧ x.comp (T.map i (rm g)) = 0 ↔ ∃ w : _ →+ Q p, w.comp (T.δ (glue s) i) = x
  simp only [AddMonoidHom.ext_iff, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
  refine fun φ => ⟨fun h => factor _ _ fun x hx => ?_, fun ⟨w, h⟩ => ⟨fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨y, z, rfl⟩ := (T.exact₃ _ _ _).1 hx
    rw [map_add, h.1, h.2, add_zero]
  · rw [← h, (T.exact₃ _ _ _).2 ⟨x, 0, by simp⟩, map_zero]
  · rw [← h, (T.exact₃ _ _ _).2 ⟨0, x, by simp⟩, map_zero]

include s in
theorem bd_exact₂ : ∀ y z, (dual T p i).map u y = (dual T p i).map v z → ∃ x, (dual T p i).map f x = y ∧ (dual T p i).map g x = z := by
  change ∀ (y : _ →+ Q p) (z : _ →+ Q p), y.comp (T.map i (rm u)) = z.comp (T.map i (rm v)) →
    ∃ x : _ →+ Q p, x.comp (T.map i (rm f)) = y ∧ x.comp (T.map i (rm g)) = z
  simp only [AddMonoidHom.ext_iff, AddMonoidHom.comp_apply]
  intro y z h
  obtain ⟨ψ, hψ⟩ := factor ((T.map i (rm f)).coprod (T.map i (rm g))) (y.coprod z) fun x hx => by
    obtain ⟨w, h₁, h₂⟩ := T.exact₂ (glue s) i x.1 (-x.2) (by rwa [map_neg, eq_neg_iff_add_eq_zero])
    rw [AddMonoidHom.coprod_apply, ← h₁, h, h₂, map_neg, neg_add_cancel]
  exact ⟨ψ, fun x => by simpa using hψ (x, 0), fun x => by simpa using hψ (0, x)⟩

theorem bd_exact₃ : ∀ w, bd T p s i w = 0 ↔ ∃ y z, (dual T p (i + 1)).map u y + (dual T p (i + 1)).map v z = w := by
  change ∀ w : _ →+ Q p, w.comp (T.δ (glue s) i) = 0 ↔
    ∃ (y : _ →+ Q p) (z : _ →+ Q p), y.comp (T.map (i + 1) (rm u)) + z.comp (T.map (i + 1) (rm v)) = w
  simp only [AddMonoidHom.ext_iff, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, AddMonoidHom.add_apply]
  refine fun φ => ⟨fun h => ?_, fun ⟨y, z, h⟩ x => ?_⟩
  · obtain ⟨ψ, hψ⟩ := factor ((T.map (i + 1) (rm u)).prod (T.map (i + 1) (rm v))) φ fun x hx => by
      obtain ⟨y, rfl⟩ := (T.exact₁ (glue s) i x).1 (Prod.ext_iff.1 hx)
      exact h y
    exact ⟨ψ.comp (.inl _ _), ψ.comp (.inr _ _), fun x => by simp [← hψ, ← map_add]⟩
  · have := (T.exact₁ (glue s) i _).2 ⟨x, rfl⟩
    simp [← h, this]

end ArtinAllFields.ComplexKTheory.Simp
