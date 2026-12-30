import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
namespace FiniteInfinitePlaceEmbedding
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem emb_cont {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalRing A] [IsTopologicalRing B] (ι : A →ₙ+* B) (h : Continuous ι) :
    Continuous (emb ι : GL (Fin n) A →* GL (Fin n) B) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map h))

theorem single_cont (v : Pl K) : Continuous (fun x : v.adicCompletion K =>
    (RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) v x : FiniteAdeleRing (𝓞 K) K)) := by
  have hne : ∀ w : Pl K, w ≠ v → ∀ x : v.adicCompletion K, AutomorphicRepresentationsGL.ev w
      (RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) v x : FiniteAdeleRing (𝓞 K) K) = 0 :=
    fun w h x => RestrictedProduct.single_eq_of_ne' (fun w : Pl K => w.adicCompletionIntegers K) _ h.symm
  refine AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ {v} (fun x w hw => ?_) fun w => ?_
  · rw [hne w (by simpa using hw)]
    simp
  · by_cases h : w = v
    · subst h
      have : ∀ x : w.adicCompletion K, AutomorphicRepresentationsGL.ev w
          (RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) w x : FiniteAdeleRing (𝓞 K) K) = x :=
        fun x => RestrictedProduct.single_eq_same (fun w : Pl K => w.adicCompletionIntegers K) w x
      simp only [this]
      exact continuous_id
    · simp only [hne w h]
      exact continuous_const

theorem datFin (v : Pl K) : Dat (.inr v) (finitePlaceEmbedding (n := n) v) (CuspidalFunctoriality.prF v) where
  jc := emb_cont _ (continuous_const.prodMk (single_cont v))
  ρc := (RestrictedProduct.continuous_eval v).comp continuous_snd
  left := HeckeSumCosetOrbit.P_j v
  mem := fun h => Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => by
    cases w with
    | inl u => exact MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun a b => HeckeSumCosetOrbit.adeleProjInfinitePlace_finitePlaceEmbedding v u h a b))
    | inr u => exact MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun a b =>
        HeckeSumCosetOrbit.adeleProjFinitePlace_finitePlaceEmbedding_eq_one v (fun e => hw (by rw [e])) h a b))
  sep := fun a b e => e

variable {𝕜 : Type} [RCLike 𝕜]

def sI (w : InfinitePlace K) (y : w.Completion) : Ad K :=
  (Pi.single (M := fun w : InfinitePlace K => w.Completion) w y, 0)

theorem infiniteInclusion_val_apply (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜) (x : GL (Fin n) 𝕜) (a b : Fin n) :
    (infinitePlaceEmbedding w e x).val a b = (1 : Matrix (Fin n) (Fin n) (Ad K)) a b +
      sI w (e.symm (x.val a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b)) := rfl

theorem infiniteProj_infiniteSingle_same (w : InfinitePlace K) (y : w.Completion) : CuspidalFunctoriality.prI w (sI w y) = y :=
  Pi.single_eq_same (M := fun w : InfinitePlace K => w.Completion) w y

theorem infiniteProj_infiniteSingle_of_ne {u w : InfinitePlace K} (h : u ≠ w) (y : w.Completion) : CuspidalFunctoriality.prI u (sI w y) = 0 :=
  Pi.single_eq_of_ne (M := fun w : InfinitePlace K => w.Completion) h y

theorem finiteProj_infiniteSingle (u : Pl K) (w : InfinitePlace K) (y : w.Completion) : CuspidalFunctoriality.prF u (sI w y) = 0 := rfl

theorem datInf (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜) (h0 : Continuous e) (h1 : Continuous e.symm) :
    Dat (.inl w) (infinitePlaceEmbedding (n := n) w e) (e.toRingHom.comp (CuspidalFunctoriality.prI w)) where
  jc := emb_cont _ (((continuous_single (A := fun w : InfinitePlace K => w.Completion) w).comp h1).prodMk
    continuous_const)
  ρc := h0.comp ((continuous_apply w).comp continuous_fst)
  left := fun h => Units.ext (Matrix.ext fun a b => by
    show e (CuspidalFunctoriality.prI w ((infinitePlaceEmbedding w e h).val a b)) = h.val a b
    rw [infiniteInclusion_val_apply, map_add, infiniteProj_infiniteSingle_same, UnipotentRadicalParametrization.one_ent (CuspidalFunctoriality.prI w), map_add, e.apply_symm_apply,
      show e ((1 : Matrix (Fin n) (Fin n) w.Completion) a b) = (1 : Matrix (Fin n) (Fin n) 𝕜) a b from
        UnipotentRadicalParametrization.one_ent e.toRingHom a b]
    abel)
  mem := fun h => Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => by
    cases u with
    | inl u =>
      refine MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun a b => ?_))
      show CuspidalFunctoriality.prI u ((infinitePlaceEmbedding w e h).val a b) = (1 : Matrix (Fin n) (Fin n) u.Completion) a b
      rw [infiniteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent (CuspidalFunctoriality.prI u), infiniteProj_infiniteSingle_of_ne (fun e => hu (by rw [e])), add_zero]
    | inr u =>
      refine MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun a b => ?_))
      show CuspidalFunctoriality.prF u ((infinitePlaceEmbedding w e h).val a b) = (1 : Matrix (Fin n) (Fin n) (u.adicCompletion K)) a b
      rw [infiniteInclusion_val_apply, map_add, UnipotentRadicalParametrization.one_ent (CuspidalFunctoriality.prF u), finiteProj_infiniteSingle, add_zero]
  sep := fun a b h => by
    show CuspidalFunctoriality.prI w a = CuspidalFunctoriality.prI w b
    exact e.injective h
end FiniteInfinitePlaceEmbedding
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
noncomputable section
namespace RamanujanSelberg
theorem bB2 : LocalSLCoefficientComparison := by
  intro K _ _ n ψ h T
  have dR : ∀ (w : InfinitePlace K) (hw : w.IsReal), FiniteInfinitePlaceEmbedding.Dat (.inl w) (infinitePlaceEmbedding (n := n) w (ringEquivRealOfIsReal hw)) _ :=
    fun w hw => FiniteInfinitePlaceEmbedding.datInf w _ (isometryEquivRealOfIsReal hw).continuous (isometryEquivRealOfIsReal hw).symm.continuous
  have dC : ∀ (w : InfinitePlace K) (hw : w.IsComplex), FiniteInfinitePlaceEmbedding.Dat (.inl w) (infinitePlaceEmbedding (n := n) w (ringEquivComplexOfIsComplex hw)) _ :=
    fun w hw => FiniteInfinitePlaceEmbedding.datInf w _ (isometryEquivComplexOfIsComplex hw).continuous (isometryEquivComplexOfIsComplex hw).symm.continuous
  exact ⟨fun v => FiniteInfinitePlaceEmbedding.main (FiniteInfinitePlaceEmbedding.datFin v) h, fun w hw => FiniteInfinitePlaceEmbedding.main (dR w hw) h,
    fun w hw => FiniteInfinitePlaceEmbedding.main (dC w hw) h, fun v c hc hs => FiniteInfinitePlaceEmbedding.cpt (FiniteInfinitePlaceEmbedding.datFin v) hc hs⟩
end RamanujanSelberg
end
end
