import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.AlgebraicIndependence

noncomputable section

namespace PadicSections
namespace G
namespace AddLValEmbB

open Polynomial Cardinal

variable {k0 K : Type} [Field k0] [Field K] [Algebra k0 K]

theorem algOver (hF : B.IsFunField k0 K) (u : K) (hu : Transcendental k0 u) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k0 {u}) K := by
  obtain ⟨-, ⟨x, -, halg⟩, -⟩ := hF
  have : Algebra.IsAlgebraic (Algebra.adjoin k0 {x}) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have hle : Algebra.trdeg k0 K ≤ #(Unit) := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk k0 ({x} : Set K)
    simpa using this
  have hind : AlgebraicIndependent k0 (fun _ : Unit => u) :=
    algebraicIndependent_unique_type_iff.mpr hu
  have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite hle
  have := hb.isAlgebraic
  rw [Set.range_const] at this
  exact IntermediateField.isAlgebraic_adjoin_iff_top.mpr this

theorem top_of (F : IntermediateField k0 (RatFunc K)) (hK : ∀ t : K, algebraMap K (RatFunc K) t ∈ F)
    (hX : (RatFunc.X : RatFunc K) ∈ F) : F = ⊤ := by
  have hp : ∀ p : K[X], algebraMap K[X] (RatFunc K) p ∈ F := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact hK a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a _ =>
      rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact mul_mem (hK a) (pow_mem hX _)
  rw [eq_top_iff]
  intro g _
  rw [← RatFunc.num_div_denom g]
  exact div_mem (hp _) (hp _)

theorem trdeg_le (hF : B.IsFunField k0 K) : Algebra.trdeg k0 (RatFunc K) ≤ 2 := by
  obtain ⟨-, ⟨x, -, halg⟩, -⟩ := hF
  let s : Set (RatFunc K) := {algebraMap K (RatFunc K) x, RatFunc.X}
  let F0 := IntermediateField.adjoin k0 s
  let φ := IsScalarTower.toAlgHom k0 K (RatFunc K)
  have hmem : ∀ y ∈ IntermediateField.adjoin k0 ({x} : Set K), algebraMap K (RatFunc K) y ∈ F0 := by
    intro y hy
    have : φ y ∈ (IntermediateField.adjoin k0 ({x} : Set K)).map φ := ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at this
    exact IntermediateField.adjoin.mono k0 _ _ (by simp [s, φ]) this
  let f : IntermediateField.adjoin k0 ({x} : Set K) →+* F0 :=
    RingHom.codRestrict ((algebraMap K (RatFunc K)).comp (algebraMap _ K)) F0 (fun y => hmem y y.2)
  have hK : ∀ t : K, IsAlgebraic F0 (algebraMap K (RatFunc K) t) := fun t =>
    (halg.isAlgebraic t).ringHom_of_comp_eq f (algebraMap K (RatFunc K)) f.injective (by ext; rfl)
  have hX : IsAlgebraic F0 (RatFunc.X : RatFunc K) :=
    isAlgebraic_algebraMap (⟨RatFunc.X, IntermediateField.subset_adjoin k0 s (by simp [s])⟩ : F0)
  have htop := top_of ((algebraicClosure F0 (RatFunc K)).restrictScalars k0)
    (fun t => mem_algebraicClosure_iff.mpr (hK t)) (mem_algebraicClosure_iff.mpr hX)
  have hA : Algebra.IsAlgebraic F0 (RatFunc K) := ⟨fun e => by
    have : e ∈ (algebraicClosure F0 (RatFunc K)).restrictScalars k0 := htop ▸ IntermediateField.mem_top
    exact mem_algebraicClosure_iff.mp this⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k0 s) (RatFunc K) :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hA
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k0 s).trans ?_
  refine (Cardinal.mk_insert_le).trans ?_
  simp only [Cardinal.mk_singleton]
  norm_num

theorem ratFunc_isAlgebraic_adjoin_pair (hF : B.IsFunField k0 K) (u w c d : K) (hu : Transcendental k0 u) (hw : w ≠ 0) :
    Algebra.IsAlgebraic (Algebra.adjoin k0 (Set.range (fun o : Option Unit =>
      o.elim (AddLValEmbA.x1 w d) (fun _ => AddLValEmbA.x0 u c)))) (RatFunc K) := by
  have hind := AddLValEmbA.indep u w c d hu hw
  have hle : Algebra.trdeg k0 (RatFunc K) ≤ #(Option Unit) := (trdeg_le hF).trans (by simp)
  exact (hind.isTranscendenceBasis_of_trdeg_le_of_finite hle).isAlgebraic

end AddLValEmbB
end G
end PadicSections
