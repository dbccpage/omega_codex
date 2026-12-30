import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.RationalFunctionGaloisGroup

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open Polynomial
noncomputable section
set_option autoImplicit false
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  {ι : Kb k →+* Ω}

theorem dn_hom (hι : IsEmbeddingOverBase K ι) :
    ι.comp (algebraMap k (Kb k)) = (algebraMap K Ω).comp (algebraMap k K) := RingHom.ext hι

theorem ratFunc_aut_fixes_constant (τ : Ω ≃ₐ[RatFunc K] Ω) (c : K) : τ (algebraMap K Ω c) = algebraMap K Ω c := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω]
  exact τ.commutes _

theorem dn_root (hι : IsEmbeddingOverBase K ι) (x : Kb k) :
    (minpoly k x).eval₂ ((algebraMap K Ω).comp (algebraMap k K)) (ι x) = 0 := by
  rw [← dn_hom hι, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

theorem dn_int (x : Kb k) : IsIntegral k x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem dn_alg (hι : IsEmbeddingOverBase K ι) (x : Kb k) : IsAlgebraic K (ι x) := by
  refine ⟨(minpoly k x).map (algebraMap k K), Polynomial.map_ne_zero (minpoly.ne_zero (dn_int x)), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact dn_root hι x

theorem dn_range (hι : IsEmbeddingOverBase K ι) (τ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb k) : ∃ z' : Kb k, ι z' = τ (ι z) := by
  set g : k →+* Ω := (algebraMap K Ω).comp (algebraMap k K) with hg
  set P : (Kb k)[X] := (minpoly k z).map (algebraMap k (Kb k)) with hP
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero (dn_int z))
  have hQ : P.map ι = (minpoly k z).map g := by rw [hP, Polynomial.map_map, dn_hom hι]
  have hτg : (τ : Ω →+* Ω).comp g = g := RingHom.ext fun c => ratFunc_aut_fixes_constant τ _
  have hr : (P.map ι).IsRoot (τ (ι z)) := by
    rw [hQ, Polynomial.IsRoot, Polynomial.eval_map, ← hτg]
    change (minpoly k z).eval₂ ((τ : Ω →+* Ω).comp g) ((τ : Ω →+* Ω) (ι z)) = 0
    rw [← Polynomial.hom_eval₂, dn_root hι z, map_zero]
  have hm : τ (ι z) ∈ (P.map ι).roots := (Polynomial.mem_roots (Polynomial.map_ne_zero hP0)).2 hr
  rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree ι.injective
    IsAlgClosed.card_roots_eq_natDegree] at hm
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 hm
  exact ⟨r, hr⟩

def inducedClosureMap (hι : IsEmbeddingOverBase K ι) (τ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb k) : Kb k := (dn_range hι τ z).choose

theorem inducedClosureMap_spec (hι : IsEmbeddingOverBase K ι) (τ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb k) :
    ι (inducedClosureMap hι τ z) = τ (ι z) := (dn_range hι τ z).choose_spec

def inducedClosureAlgHom (hι : IsEmbeddingOverBase K ι) (τ : Ω ≃ₐ[RatFunc K] Ω) : Kb k →ₐ[k] Kb k where
  toFun := inducedClosureMap hι τ
  map_one' := ι.injective (by rw [inducedClosureMap_spec, map_one, map_one])
  map_mul' a b := ι.injective (by rw [inducedClosureMap_spec, map_mul, map_mul, map_mul, inducedClosureMap_spec, inducedClosureMap_spec])
  map_zero' := ι.injective (by rw [inducedClosureMap_spec, map_zero, map_zero])
  map_add' a b := ι.injective (by rw [inducedClosureMap_spec, map_add, map_add, map_add, inducedClosureMap_spec, inducedClosureMap_spec])
  commutes' c := ι.injective (by rw [inducedClosureMap_spec, hι c, ratFunc_aut_fixes_constant])

def dn_res (hι : IsEmbeddingOverBase K ι) : (Ω ≃ₐ[RatFunc K] Ω) →* AbsGaloisGroup₂ k where
  toFun τ := AlgEquiv.ofBijective (inducedClosureAlgHom hι τ) (Algebra.IsAlgebraic.algHom_bijective _)
  map_one' := AlgEquiv.ext fun z => ι.injective (by
    change ι (inducedClosureMap hι 1 z) = ι z
    rw [inducedClosureMap_spec]; rfl)
  map_mul' σ τ := AlgEquiv.ext fun z => ι.injective (by
    change ι (inducedClosureMap hι (σ * τ) z) = ι (inducedClosureMap hι σ (inducedClosureMap hι τ z))
    rw [inducedClosureMap_spec, inducedClosureMap_spec, inducedClosureMap_spec, AlgEquiv.mul_apply])

theorem dn_res_spec (hι : IsEmbeddingOverBase K ι) (τ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb k) :
    ι (dn_res hι τ z) = τ (ι z) := inducedClosureMap_spec hι τ z

end
end AbsoluteGrothendieck.GenusZeroProLGluing
