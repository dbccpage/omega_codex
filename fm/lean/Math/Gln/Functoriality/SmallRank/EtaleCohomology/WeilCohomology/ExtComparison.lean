import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ConstantCoefficients
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} {M N P : ModuleCat.{0} Λ}
section Lemmas₂
variable {f : X ⟶ Y}
lemma pbComp_id_left_app (f : X ⟶ Y) (h : 𝟙 X ≫ f = f) (G : Sh Λ Y) :
    (pbComp Λ (𝟙 X) f f h).hom.app G = (etalePullbackIdIso Λ X).hom.app ((pb Λ f).obj G) := by
  simpa using congr_app (pbComp_id_left Λ f h) G
lemma pbComp_id_right_app (f : X ⟶ Y) (h : f ≫ 𝟙 Y = f) (G : Sh Λ Y) :
    (pbComp Λ f (𝟙 Y) f h).hom.app G = (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app G) := by
  simpa using congr_app (pbComp_id_right Λ f h) G
lemma ofD₀_comp_ofSh {F F' : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ f).obj G ⟶ F) (b : F ⟶ F') :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map b)).comp (DerivedArrowOver.ofSh a) f 0 = DerivedArrowOver.ofSh (a ≫ b) := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp]
  congr 1
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, pbComp_id_left_app, ← Category.assoc,
    ← Category.assoc]
  congr 1
  exact ((etalePullbackIdIso Λ X).hom.naturality a)
lemma ofSh_comp_ofD₀ {F : Sh Λ X} {G G' : Sh Λ Y} (a : (pb Λ f).obj G ⟶ F) (b : G' ⟶ G) :
    (DerivedArrowOver.ofSh a).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map b)) f 0 = DerivedArrowOver.ofSh ((pb Λ f).map b ≫ a) := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp]
  congr 1
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, pbComp_id_right_app, Functor.map_comp,
    Category.assoc]
lemma ofSh_fact {F : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ f).obj G ⟶ F) :
    DerivedArrowOver.ofSh a = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))) f 0 := by
  rw [ofD₀_comp_ofSh, Category.id_comp]
end Lemmas₂
def extCohomologyEquiv (X : SmallScheme₂) (M : ModuleCat.{0} Λ) (i : ℕ) : ConstantSheafCohomology X M i ≃ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) i :=
  extEquiv _ _ i
theorem extCohomologyEquiv_map (a : M ⟶ N) (i : ℕ) (x : ConstantSheafCohomology X M i) : extCohomologyEquiv X N i (ConstantSheafCohomology.map X a i x) =
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((cst Λ X).map a))).act (extCohomologyEquiv X M i x) i := by
  show extEquiv _ _ i (x.comp (Ext.mk₀ _) (add_zero i)) = _
  rw [extEquiv_comp, extEquiv_mk₀, DerivedArrowOver.act_id_map]
  rfl
theorem extCohomologyEquiv_mul {i j k : ℕ} (h : i + j = k) (x : ConstantSheafCohomology X (ModuleCat.of Λ Λ) i) (y : ConstantSheafCohomology X M j) :
    extCohomologyEquiv X M k (x.comp y h) = (extCohomologyEquiv X M j y).comp (extCohomologyEquiv X _ i x) (𝟙 X) k :=
  extEquiv_comp x y h
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} {M N P : ModuleCat.{0} Λ}
lemma comp_u_injective (f : X ⟶ Y) {K : D Λ X} {k : ℤ} {α β : EtaleHypercohomology K k}
    (h : α.comp (DerivedArrowOver.u f) f k = β.comp (DerivedArrowOver.u f) f k) : α = β :=
  ((DerivedArrowOver.cst_isCartesianOfDegree (f := f) (ModuleCat.of Λ Λ)).bij (𝟙 X) f (Category.id_comp f) k k (add_zero k) K).1 h
theorem extCohomologyEquiv_pull (f : X ⟶ Y) (i : ℕ) (x : ConstantSheafCohomology Y M i) :
    extCohomologyEquiv X M i (ConstantSheafCohomology.pull f M i x) = (DerivedArrowOver.cst f M).act (extCohomologyEquiv Y M i x) i := by
  apply comp_u_injective f
  rw [DerivedArrowOver.act_comp_u]
  show DerivedArrowOver.comp (extEquiv _ _ i (((Ext.mk₀ _).comp (x.mapExactFunctor (pb Λ f)) (zero_add i)).comp (Ext.mk₀ _) (add_zero i))) (DerivedArrowOver.u f) f i = _
  rw [extEquiv_comp, extEquiv_comp, extEquiv_mk₀, extEquiv_mk₀]
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp (𝟙 X)) (Category.id_comp f) (Category.id_comp f) (zero_add (i : ℤ))
    (add_zero (i : ℤ)) (add_zero (i : ℤ))]
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp (𝟙 X)) (Category.id_comp f) (Category.id_comp f) (add_zero (i : ℤ))
    (add_zero (0 : ℤ)) (add_zero (i : ℤ))]
  have e1 : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ f).inv.app (ModuleCat.of Λ Λ)))).comp (DerivedArrowOver.u f) f 0 =
      DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj (one Λ Y))) := by
    rw [show DerivedArrowOver.u f = DerivedArrowOver.ofSh ((constantSheafPullbackIso Λ f).hom.app (ModuleCat.of Λ Λ)) from rfl, ofD₀_comp_ofSh,
      Iso.hom_inv_id_app]
    rfl
  rw [e1, extEquiv_map]
  rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp f) (Category.comp_id f) (Category.comp_id f) (add_zero (0 : ℤ))
    (zero_add (i : ℤ)) (zero_add (i : ℤ))]
  rw [ofD₀_comp_ofSh, Category.id_comp]
  rfl
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} {M N P : ModuleCat.{0} Λ}
theorem ConstantSheafCohomology.pull_id (i : ℕ) : ConstantSheafCohomology.pull (𝟙 X) M i = LinearMap.id := by
  refine LinearMap.ext fun x => (extCohomologyEquiv X M i).injective ?_
  rw [extCohomologyEquiv_pull, DerivedArrowOver.cst_id, DerivedArrowOver.act_id_map, DerivedArrowOver.id_comp]
  rfl
theorem ConstantSheafCohomology.pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) : ConstantSheafCohomology.pull (f ≫ g) M i = ConstantSheafCohomology.pull f M i ∘ₗ ConstantSheafCohomology.pull g M i := by
  refine LinearMap.ext fun x => (extCohomologyEquiv X M i).injective ?_
  rw [LinearMap.comp_apply, extCohomologyEquiv_pull, extCohomologyEquiv_pull, extCohomologyEquiv_pull,
    DerivedArrowOver.act_act _ _ _ rfl (zero_add _) (zero_add _) (add_zero 0), DerivedArrowOver.cst_comp]
theorem ConstantSheafCohomology.pull_map (f : X ⟶ Y) (a : M ⟶ N) (i : ℕ) (x : ConstantSheafCohomology Y M i) :
    ConstantSheafCohomology.pull f N i (ConstantSheafCohomology.map Y a i x) = ConstantSheafCohomology.map X a i (ConstantSheafCohomology.pull f M i x) := by
  apply (extCohomologyEquiv X N i).injective
  rw [extCohomologyEquiv_pull, extCohomologyEquiv_map, extCohomologyEquiv_map, extCohomologyEquiv_pull,
    DerivedArrowOver.act_act _ _ _ (Category.comp_id f) (zero_add _) (zero_add _) (add_zero 0), DerivedArrowOver.cst_nat,
    DerivedArrowOver.act_act _ _ _ (Category.id_comp f) (zero_add _) (zero_add _) (add_zero 0)]
lemma act_comp_eq_comp_u_act {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) {i j k : ℤ} (hk : j + i = k)
    (c : EtaleHypercohomology L j) (d : EtaleHypercohomology (done Λ Y) i) :
    φ.act (c.comp d (𝟙 Y) k) k = (φ.act c j).comp ((DerivedArrowOver.u f).act d i) (𝟙 X) k := by
  apply comp_u_injective f
  rw [DerivedArrowOver.act_comp_u,
    DerivedArrowOver.comp_assoc (φ.act c j) ((DerivedArrowOver.u f).act d i) (DerivedArrowOver.u f) (Category.id_comp _) (Category.id_comp f)
      (Category.id_comp f) hk (add_zero i) (add_zero k),
    DerivedArrowOver.act_comp_u,
    ← DerivedArrowOver.comp_assoc (φ.act c j) (DerivedArrowOver.u f) d (Category.id_comp f) (Category.comp_id f) (Category.comp_id f)
      (add_zero j) (zero_add i) hk,
    DerivedArrowOver.act_comp_u,
    DerivedArrowOver.comp_assoc φ c d (Category.comp_id f) (Category.id_comp _) (Category.comp_id f) (zero_add j) hk hk]
theorem ConstantSheafCohomology.pull_mul (f : X ⟶ Y) {i j k : ℕ} (h : i + j = k) (x : ConstantSheafCohomology Y (ModuleCat.of Λ Λ) i) (y : ConstantSheafCohomology Y M j) :
    ConstantSheafCohomology.pull f M k (x.comp y h) = (ConstantSheafCohomology.pull f _ i x).comp (ConstantSheafCohomology.pull f M j y) h := by
  apply (extCohomologyEquiv X M k).injective
  rw [extCohomologyEquiv_pull, extCohomologyEquiv_mul, extCohomologyEquiv_mul, extCohomologyEquiv_pull, extCohomologyEquiv_pull,
    act_comp_eq_comp_u_act _ (by omega)]
end EtaleCohomologyTheory
end
end
