import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.FiniteInfiniteSplitting
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : Fld} [NumberField k] [IsCMField k]

def mkA (y : InfiniteAdeleRing k) (z : FiniteAdeleRing (𝓞 k) k) : RamanujanSelberg.Ad k := (y, z)

theorem adeleOfParts_fst (y : InfiniteAdeleRing k) (z : FiniteAdeleRing (𝓞 k) k) : (mkA y z).1 = y := rfl
theorem adeleOfParts_snd (y : InfiniteAdeleRing k) (z : FiniteAdeleRing (𝓞 k) k) : (mkA y z).2 = z := rfl
theorem adeleOfParts_add_adeleOfParts (y y' : InfiniteAdeleRing k) (z z' : FiniteAdeleRing (𝓞 k) k) :
    mkA y z + mkA y' z' = mkA (y + y') (z + z') := rfl
theorem adeleOfParts_sub_adeleOfParts (y y' : InfiniteAdeleRing k) (z z' : FiniteAdeleRing (𝓞 k) k) :
    mkA y z - mkA y' z' = mkA (y - y') (z - z') := rfl
theorem adeleOfParts_mul_adeleOfParts (y y' : InfiniteAdeleRing k) (z z' : FiniteAdeleRing (𝓞 k) k) :
    mkA y z * mkA y' z' = mkA (y * y') (z * z') := rfl
theorem adeleOfParts_one : mkA (1 : InfiniteAdeleRing k) (1 : FiniteAdeleRing (𝓞 k) k) = 1 := rfl
theorem adeleOfParts_eta (x : RamanujanSelberg.Ad k) : mkA x.1 x.2 = x := rfl
theorem adeleOfParts_algebraMap (a : k) : mkA (algebraMap k (InfiniteAdeleRing k) a) (algebraMap k (FiniteAdeleRing (𝓞 k) k) a) =
    algebraMap k (RamanujanSelberg.Ad k) a := rfl

theorem fin_zero_of (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (hx : x.2 = 0) : (g.c x).2 = 0 := by
  have hn := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).2
  apply RestrictedProduct.ext
  intro v
  have h := hn x v
  rw [hx] at h
  have h0 : ‖(g.c x).2 v‖ = 0 := by rw [h]; exact norm_zero
  exact norm_eq_zero.mp h0

theorem conj_infiniteIdempotent (g : GlobalChoices k) : g.c (mkA 1 0) = mkA 1 0 := by
  have hcc := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1
  have h2 : (g.c (mkA 1 0)).2 = 0 := fin_zero_of g _ rfl
  have hye : g.c (mkA 1 0) = g.c (mkA 1 0) * mkA 1 0 := by
    conv_lhs => rw [← adeleOfParts_eta (g.c (mkA 1 0))]
    conv_rhs => rw [← adeleOfParts_eta (g.c (mkA 1 0))]
    rw [adeleOfParts_mul_adeleOfParts, h2, mul_one, mul_zero]
  have h3 : mkA 1 0 = mkA 1 0 * g.c (mkA 1 0) := by
    calc mkA 1 0 = g.c (g.c (mkA 1 0)) := (hcc _).symm
      _ = g.c (g.c (mkA 1 0) * mkA 1 0) := by rw [← hye]
      _ = g.c (g.c (mkA 1 0)) * g.c (mkA 1 0) := map_mul _ _ _
      _ = mkA 1 0 * g.c (mkA 1 0) := by rw [hcc]
  rw [← adeleOfParts_eta (g.c (mkA 1 0)), adeleOfParts_mul_adeleOfParts, h2, one_mul, mul_zero] at h3
  rw [← adeleOfParts_eta (g.c (mkA 1 0)), h2]
  exact congrArg (fun t => mkA t 0) (congrArg Prod.fst h3).symm

theorem c_inr_fst (g : GlobalChoices k) (y : FiniteAdeleRing (𝓞 k) k) : (g.c (mkA 0 y)).1 = 0 := by
  have e1 : mkA 0 y = mkA 0 y * (1 - mkA 1 0) := by
    rw [← adeleOfParts_one, adeleOfParts_sub_adeleOfParts, adeleOfParts_mul_adeleOfParts, sub_self, sub_zero, mul_zero, mul_one]
  rw [e1, map_mul, map_sub, map_one, conj_infiniteIdempotent, ← adeleOfParts_one, adeleOfParts_sub_adeleOfParts, sub_self, sub_zero,
    ← adeleOfParts_eta (g.c (mkA 0 y)), adeleOfParts_mul_adeleOfParts, mul_zero]
  rfl

theorem c_fst (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : (g.c x).1 = (g.c (mkA x.1 0)).1 := by
  have e1 : x = mkA x.1 0 + mkA 0 x.2 := by rw [adeleOfParts_add_adeleOfParts, add_zero, zero_add, adeleOfParts_eta]
  conv_lhs => rw [e1]
  rw [map_add]
  show (g.c (mkA x.1 0)).1 + (g.c (mkA 0 x.2)).1 = _
  rw [c_inr_fst, add_zero]

theorem c_inf (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (w : InfinitePlace k) (hw : w.IsComplex) :
    ringEquivComplexOfIsComplex hw ((g.c x).1 w) = conj (ringEquivComplexOfIsComplex hw (x.1 w)) := by
  rw [c_fst]
  have hcont : Continuous fun y : InfiniteAdeleRing k => g.c (mkA y 0) :=
    g.hc.1.comp (Continuous.prodMk continuous_id continuous_const)
  have key : (fun y : InfiniteAdeleRing k => ringEquivComplexOfIsComplex hw ((g.c (mkA y 0)).1 w)) =
      fun y => conj (ringEquivComplexOfIsComplex hw (y w)) := by
    apply (InfiniteAdeleRing.denseRange_algebraMap k).equalizer
    · simp only [ringEquivComplexOfIsComplex_apply]
      exact (isometry_extensionEmbedding w).continuous.comp ((continuous_apply w).comp (continuous_fst.comp hcont))
    · simp only [ringEquivComplexOfIsComplex_apply]
      exact Complex.continuous_conj.comp ((isometry_extensionEmbedding w).continuous.comp (continuous_apply w))
    · funext a
      simp only [Function.comp_apply]
      have e1 : mkA (algebraMap k (InfiniteAdeleRing k) a) 0 =
          algebraMap k (RamanujanSelberg.Ad k) a - mkA 0 (algebraMap k (FiniteAdeleRing (𝓞 k) k) a) := by
        rw [← adeleOfParts_algebraMap, adeleOfParts_sub_adeleOfParts, sub_zero, sub_self]
      rw [e1, map_sub]
      show ringEquivComplexOfIsComplex hw ((g.c (algebraMap k (RamanujanSelberg.Ad k) a)).1 w -
        (g.c (mkA 0 (algebraMap k (FiniteAdeleRing (𝓞 k) k) a))).1 w) = _
      rw [c_inr_fst, g.hc.2]
      simp only [ringEquivComplexOfIsComplex_apply]
      rw [show (0 : InfiniteAdeleRing k) w = 0 from rfl, sub_zero,
        show ((algebraMap k (RamanujanSelberg.Ad k)) (IsCMField.complexConj k a)).1 w =
          ((IsCMField.complexConj k a : k) : w.Completion) from rfl,
        show (algebraMap k (InfiniteAdeleRing k) a) w = ((a : k) : w.Completion) from rfl]
      rw [extensionEmbedding_coe, extensionEmbedding_coe]
      exact IsCMField.complexEmbedding_complexConj k w.embedding a
  exact congrFun key x.1

end ArtinGaloisProofs.SystemCentralCharacter
