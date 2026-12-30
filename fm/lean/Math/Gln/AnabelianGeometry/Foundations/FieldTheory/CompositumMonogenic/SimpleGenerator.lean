import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.RootsInNormalClosure

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial HE IntermediateField

theorem coe_mem_minpolyRootsSet {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (x : K2) :
    (x : Cl K') ∈ minpolyRootsSet K2 k y := by
  refine ⟨x, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ (minpoly (IntermediateField.adjoin k {y}) x)
    (algebraMap (IntermediateField.adjoin k {y}) K2) K2.val.toRingHom x
  change Polynomial.eval₂ (K2.val.toRingHom.comp (algebraMap (IntermediateField.adjoin k {y}) K2))
    (K2.val.toRingHom x) _ = 0
  rw [← h, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

theorem coe_mem_galoisClosureOverAdjoin {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (x : K2) :
    (x : Cl K') ∈ galoisClosureOverAdjoin K2 k y :=
  IntermediateField.subset_adjoin K' _ (coe_mem_minpolyRootsSet K2 k y x)

theorem isSeparable_normalClosure_of_isSeparable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] [Algebra.IsSeparable F K] : Algebra.IsSeparable F (normalClosure F K L) := by
  haveI : ∀ f : K →ₐ[F] L, Algebra.IsSeparable F f.fieldRange :=
    fun f => AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
  rw [normalClosure_def]
  infer_instance

theorem mem_of_mem_normalClosure_of_roots_mem {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] (z : L) (hz : z ∈ normalClosure F K L) (T : IntermediateField F L)
    (hT : ∀ (x : K) (u : L), Polynomial.aeval u (minpoly F x) = 0 → u ∈ T) : z ∈ T := by
  have hle : normalClosure F K L ≤ T := by
    refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    apply hT x
    change Polynomial.aeval (f x) (minpoly F x) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  exact hle hz

theorem galoisClosure_le₂ {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k {y}) K2) :
    letI := (adjoinToClosure K2 k y).toAlgebra
    ∀ z ∈ galoisClosureOverAdjoin K2 k y,
      z ∈ normalClosure (IntermediateField.adjoin k {y}) K2 (Cl K') := by
  letI := (adjoinToClosure K2 k y).toAlgebra
  have hS := minpolyRootsSet_subset_normalClosure K2 k y hsep
  let NcK : IntermediateField K' (Cl K') :=
    { toSubalgebra :=
        { (normalClosure (IntermediateField.adjoin k {y}) K2 (Cl K')).toSubalgebra.toSubsemiring with
          algebraMap_mem' := fun r => hS (coe_mem_minpolyRootsSet K2 k y (algebraMap K' K2 r)) }
      inv_mem' := fun x hx => (normalClosure (IntermediateField.adjoin k {y}) K2 (Cl K')).inv_mem hx }
  have hle : galoisClosureOverAdjoin K2 k y ≤ NcK := by
    rw [galoisClosureOverAdjoin, IntermediateField.adjoin_le_iff]
    exact hS
  intro z hz
  exact hle hz

theorem galoisClosure_ge {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) :
    letI := (adjoinToClosure K2 k y).toAlgebra
    ∀ z ∈ normalClosure (IntermediateField.adjoin k {y}) K2 (Cl K'),
      z ∈ galoisClosureOverAdjoin K2 k y := by
  letI := (adjoinToClosure K2 k y).toAlgebra
  intro z hz
  let L0F : IntermediateField (IntermediateField.adjoin k {y}) (Cl K') :=
    { toSubalgebra :=
        { (galoisClosureOverAdjoin K2 k y).toSubalgebra.toSubsemiring with
          algebraMap_mem' := fun x =>
            coe_mem_galoisClosureOverAdjoin K2 k y (algebraMap (IntermediateField.adjoin k {y}) K2 x) }
      inv_mem' := fun x hx => (galoisClosureOverAdjoin K2 k y).inv_mem hx }
  refine mem_of_mem_normalClosure_of_roots_mem z hz L0F (fun x u hu => ?_)
  apply IntermediateField.subset_adjoin K'
  refine ⟨x, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact hu

theorem adjoin_simple_generator_eq_top₂ {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) :
    IntermediateField.adjoin k
      {(⟨y, IntermediateField.mem_adjoin_simple_self k y⟩ : IntermediateField.adjoin k {y})} = ⊤ := by
  have hm := IntermediateField.adjoin_map (F := k)
    {(⟨y, IntermediateField.mem_adjoin_simple_self k y⟩ : IntermediateField.adjoin k {y})}
    (IntermediateField.adjoin k {y}).val
  rw [Set.image_singleton] at hm
  rw [eq_top_iff]
  intro x _
  have hx : (x : K2) ∈ IntermediateField.adjoin k
      {(IntermediateField.adjoin k {y}).val ⟨y, IntermediateField.mem_adjoin_simple_self k y⟩} := x.2
  rw [← hm] at hx
  obtain ⟨x', hx', e⟩ := hx
  have : x' = x := Subtype.ext e
  rw [← this]; exact hx'

end KummerReductionSourceData
end G
end PadicSections
