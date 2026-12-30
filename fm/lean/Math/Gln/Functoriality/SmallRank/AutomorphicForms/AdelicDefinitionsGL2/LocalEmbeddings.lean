import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.DefinitionProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
theorem sanRot : ExpEqRotation := fun θ => by
  have := AutomorphicRepresentationsGL.CM.exp_W θ
  simpa [AutomorphicRepresentationsGL.matrixExpGL, AutomorphicRepresentationsGL.CM.RotationGeneratorMatrix, ex] using this
namespace San
variable {F : Type} [Field F] [NumberField F] (a b : Fin 2)
theorem one_fst : ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).1 = (1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)) a b := by
  by_cases h : a = b
  · subst h; rw [one_apply_eq, one_apply_eq]; rfl
  · rw [one_apply_ne h, one_apply_ne h]; rfl
theorem one_snd : ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).2 = (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) a b := by
  by_cases h : a = b
  · subst h; rw [one_apply_eq, one_apply_eq]; rfl
  · rw [one_apply_ne h, one_apply_ne h]; rfl
theorem one_fin (u : HeightOneSpectrum (𝓞 F)) :
    ((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) a b) u = (1 : Matrix (Fin 2) (Fin 2) (u.adicCompletion F)) a b := by
  by_cases h : a = b
  · subst h; rw [one_apply_eq, one_apply_eq]; rfl
  · rw [one_apply_ne h, one_apply_ne h]; rfl
theorem one_inf (u : InfinitePlace F) :
    ((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)) a b) u = (1 : Matrix (Fin 2) (Fin 2) u.Completion) a b := by
  by_cases h : a = b
  · subst h; rw [one_apply_eq, one_apply_eq]; rfl
  · rw [one_apply_ne h, one_apply_ne h]; rfl
def sF (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : FiniteAdeleRing (𝓞 F) F :=
  RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v x
def sI (w : InfinitePlace F) (x : w.Completion) : InfiniteAdeleRing F :=
  Pi.single (M := fun w : InfinitePlace F => w.Completion) w x
theorem sF_apply_self (v : HeightOneSpectrum (𝓞 F)) (x) : sF v x v = x := RestrictedProduct.single_eq_same ..
theorem sF_apply_of_ne {u v : HeightOneSpectrum (𝓞 F)} (h : u ≠ v) (x) : sF v x u = 0 :=
  RestrictedProduct.single_eq_of_ne' _ _ h.symm
theorem sI_apply_self (w : InfinitePlace F) (x) : sI w x w = x := Pi.single_eq_same ..
theorem sI_apply_of_ne {u w : InfinitePlace F} (h : u ≠ w) (x) : sI w x u = 0 := Pi.single_eq_of_ne h _
theorem jFin_fst (v) (k : GL (Fin 2) (v.adicCompletion F)) :
    ((jFin v k).val a b).1 = ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).1 + 0 := rfl
theorem jFin_snd (v) (k : GL (Fin 2) (v.adicCompletion F)) :
    ((jFin v k).val a b).2 = ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).2 +
      sF v (k.val a b - (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) a b) := rfl
theorem jInf_fst {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (h : GL (Fin 2) 𝕜) :
    ((jInf w e h).val a b).1 = ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).1 +
      sI w (e.symm (h.val a b - (1 : Matrix (Fin 2) (Fin 2) 𝕜) a b)) := rfl
theorem jInf_snd {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (h : GL (Fin 2) 𝕜) :
    ((jInf w e h).val a b).2 = ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) a b).2 + 0 := rfl
end San
theorem sanEmb : LocalEmbeddingComponents := fun F _ _ a b => by
  refine ⟨fun v k => ⟨?_, ?_, fun u hu => ?_⟩, fun 𝕜 _ w e h => ⟨?_, ?_, fun u hu => ?_⟩⟩
  · rw [San.jFin_fst, add_zero, San.one_fst]
  · show (((jFin v k).val a b).2 : _) v = _
    rw [San.jFin_snd, San.one_snd]
    show ((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) a b) v + San.sF v _ v = _
    rw [San.one_fin, San.sF_apply_self]; ring
  · rw [San.jFin_snd, San.one_snd]
    show ((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) a b) u + San.sF v _ u = _
    rw [San.one_fin, San.sF_apply_of_ne hu, add_zero]
  · rw [San.jInf_snd, add_zero, San.one_snd]
  · rw [San.jInf_fst, San.one_fst]
    show e (((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)) a b) w + San.sI w _ w) = _
    rw [San.one_inf, San.sI_apply_self, map_add, RingEquiv.apply_symm_apply]
    have : e ((1 : Matrix (Fin 2) (Fin 2) w.Completion) a b) = (1 : Matrix (Fin 2) (Fin 2) 𝕜) a b := by
      by_cases h : a = b
      · subst h; simp
      · simp [one_apply_ne h]
    rw [this]; ring
  · rw [San.jInf_fst, San.one_fst]
    show ((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)) a b) u + San.sI w _ u = _
    rw [San.one_inf, San.sI_apply_of_ne hu, add_zero]
theorem sanHecke : SanHecke := fun F _ _ v ϖ φ g α β => by
  intro r h1 h2
  have hv : v.asIdeal ≠ ⊥ := v.ne_bot
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ hv
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hq : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) = r * r := by
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := Nat.cast_nonneg _
    have := Real.mul_self_sqrt h0
    simp only [r]
    exact_mod_cast this.symm
  have hr : r ≠ 0 := by
    intro h
    rw [h, mul_zero, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff] at hq
    exact hv hq
  have hU : heckeU v ϖ φ g = r * α * φ g := by
    unfold heckeU
    simp only [h1]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hq]
    field_simp
  refine ⟨hU, ?_⟩
  rw [heckeT, hU, h2]; ring
end GT
