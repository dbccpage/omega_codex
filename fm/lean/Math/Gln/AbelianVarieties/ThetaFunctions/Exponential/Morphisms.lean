import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerHom
import Gln.AbelianVarieties.ThetaFunctions.Galois.PowerFixes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChange

namespace ThetaGeometricPoints

open Five CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace MorphismImage

variable {K : Fld}

theorem reduced_tensor (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L Qb) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMap (algebraMap K Qb)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := reduced_tensor (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L Qb).hom

instance : Flat (specMap (algebraMap K Qb)) := inferInstance

instance : Surjective (specMap (algebraMap K Qb)) := inferInstance

theorem exists_aut {Ω : Type} [Field Ω] {e e' : Qb →+* Ω}
    (h : e.comp (algebraMap K Qb) = e'.comp (algebraMap K Qb)) :
    ∃ g : Gal K, e.comp (g.1 : Qb →+* Qb) = e' := by
  let _ : Algebra Qb Ω := e.toAlgebra
  let φ : Qb →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' Qb).toRingEquiv, fun z hz => (φ.restrictNormal' Qb).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes Qb x⟩

variable {A B : AbVar K} {φ : Geo A →+ Geo B}

theorem tw_mor (h : IsHom φ) (g : Gal K) : GeometricBaseChange.tw A g ≫ GeometricBaseChange.mor h.alg = GeometricBaseChange.mor h.alg :=
  GeometricBaseChange.alg_ext ((GeometricBaseChange.tw_mor_hom h.alg rfl).trans (GeometricBaseChange.mor_hom h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, GeometricBaseChange.sec_tw_mor h.alg rfl, GeometricBaseChange.sec_mor, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem agree (h : IsHom φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ GeometricBaseChange.bar A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ GeometricBaseChange.mor h.alg = b ≫ GeometricBaseChange.mor h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specMap e₁ = _ at h₁
  change specMap e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := exists_aut (K := K) (e := e₁) (e' := e₂) (by
    have : specMap (e₁.comp (algebraMap K Qb)) = specMap (e₂.comp (algebraMap K Qb)) := by
      rw [← StructureMorphism.specMap_comp, ← StructureMorphism.specMap_comp, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ GeometricBaseChange.tw A g := pullback.hom_ext
    (by rw [GeometricBaseChange.tw, Category.assoc, pullback.lift_fst, e])
    (by rw [GeometricBaseChange.tw, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      StructureMorphism.specMap_comp])
  rw [this, Category.assoc, tw_mor h]

theorem hom_ext {u v : A.X ⟶ B.X} (h : ∀ P : Geo A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specMap (algebraMap K Qb)))]
  refine GeometricBaseChange.alg_ext (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [GeometricBaseChange.sec_fst_assoc, GeometricBaseChange.sec_fst_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem exists_mor (h : IsHom φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (specMap (algebraMap K Qb))
  have : IsLocallyNoetherian (GeometricBaseChange.bar A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (specMap (algebraMap K Qb)))
  have k : pullback.fst p p ≫ GeometricBaseChange.mor h.alg = pullback.snd p p ≫ GeometricBaseChange.mor h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact agree h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, GeometricBaseChange.mor_hom, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (GeometricBaseChange.mor h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = GeometricBaseChange.mor h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, GeometricBaseChange.mor_hom, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).mor = P.mor ≫ f
  rw [← GeometricBaseChange.sec_mor h.alg, ← hf, GeometricBaseChange.sec_fst_assoc]

end MorphismImage

end ThetaGeometricPoints
