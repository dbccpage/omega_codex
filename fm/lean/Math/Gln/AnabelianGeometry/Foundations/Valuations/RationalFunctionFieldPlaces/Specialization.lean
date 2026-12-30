import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.ResidueMap
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SplitPlaces

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialResidueEval

open Polynomial HE LineArithmeticStep ConstantResidueUnique ResidueMapToConstants

variable (p : ℕ) [Fact p.Prime]

abbrev aX : Polynomial (ZMod p) →+* RatFuncZModClosure p := algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p)

theorem aX_eq_aeval_cX (q : Polynomial (ZMod p)) : aX p q = aeval (cX p) q := by
  have : (aX p) = (aeval (cX p) : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (ZMod p) (Polynomial (ZMod p)) (RatFuncZModClosure p)]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p),
        RatFunc.algebraMap_X]
      rfl
  rw [this]; rfl

theorem aut_apply_aX (c : RatFuncZModGaloisGroup p) (q : Polynomial (ZMod p)) : c (aX p q) = aX p q := by
  rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p)]
  exact c.commutes _

theorem algebraMap_mem (a : ZMod p) :
    algebraMap (ZMod p) (RatFuncZModClosure p) a ∈ kF p :=
  ⟨1, le_rfl, by rw [pow_one, ← map_pow, ZMod.pow_card]⟩

theorem aX_mem_of_cX_mem (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∈ W) (q : Polynomial (ZMod p)) :
    aX p q ∈ W := by
  rw [aX_eq_aeval_cX]
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact mem_valuationSubring_of_mem_kF p W (algebraMap_mem p a)
  | add f g hf hg => rw [map_add]; exact W.add_mem _ _ hf hg
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact W.mul_mem _ _ (mem_valuationSubring_of_mem_kF p W (algebraMap_mem p a)) (W.pow_mem hX _)

section
variable (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
  (hα : W.valuation (cX p - α) < 1)

include hαk hα in
theorem cX_mem_valuationSubring : cX p ∈ W := by
  have h1 := ResidueCloseConstant.mem_of_lt W hα
  have h2 := mem_valuationSubring_of_mem_kF p W hαk
  simpa using W.add_mem _ _ h1 h2

def ιW : Polynomial (ZMod p) →+* W :=
  (aX p).codRestrict W.toSubring (fun q => aX_mem_of_cX_mem p W (cX_mem_valuationSubring p W hαk hα) q)

theorem r_ιW (q : Polynomial (ZMod p)) :
    ((rW p W hαk hα (ιW p W hαk hα q) : kF p) : RatFuncZModClosure p) = aeval α q := by
  have hq : aeval α q ∈ kF p := by
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact algebraMap_mem p a
    | add f g hf hg => rw [map_add]; exact (kF p).add_mem hf hg
    | monomial n a _ =>
      rw [map_mul, map_pow, aeval_C, aeval_X]
      exact (kF p).mul_mem (algebraMap_mem p a) ((kF p).pow_mem hαk _)
  apply rW_eq_of_valuation_sub_lt_one p W hαk hα _ hq
  show W.valuation (aX p q - aeval α q) < 1
  rw [aX_eq_aeval_cX]
  set xW : W := ⟨cX p, cX_mem_valuationSubring p W hαk hα⟩
  set aW : W := ⟨α, mem_valuationSubring_of_mem_kF p W hαk⟩
  set qW := q.map ((algebraMap (ZMod p) (RatFuncZModClosure p)).codRestrict W.toSubring
    (fun a => mem_valuationSubring_of_mem_kF p W (algebraMap_mem p a)))
  have h1 : ((qW.eval xW : W) : RatFuncZModClosure p) = aeval (cX p) q := by
    rw [Polynomial.eval_map, ← W.subtype_apply, Polynomial.hom_eval₂, Polynomial.aeval_def]
    rfl
  have h2 : ((qW.eval aW : W) : RatFuncZModClosure p) = aeval α q := by
    rw [Polynomial.eval_map, ← W.subtype_apply, Polynomial.hom_eval₂, Polynomial.aeval_def]
    rfl
  obtain ⟨u, hu⟩ := Polynomial.sub_dvd_eval_sub xW aW qW
  have h3 : aeval (cX p) q - aeval α q = (cX p - α) * (u : RatFuncZModClosure p) := by
    rw [← h1, ← h2]
    have := congrArg (fun z : W => (z : RatFuncZModClosure p)) hu
    simpa using this
  rw [h3, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (W.valuation_le_one u)) hα

theorem integers : Valuation.Integers W.valuation W :=
  ⟨Subtype.val_injective, fun x => W.valuation_le_one x,
    fun r h => ⟨⟨r, W.mem_of_valuation_le_one _ h⟩, rfl⟩⟩

include hαk hα in
theorem root_mem (F : Polynomial (Polynomial (ZMod p))) (hFm : F.Monic) {ρ : RatFuncZModClosure p}
    (hρ : (F.map (aX p)).eval ρ = 0) : ρ ∈ W := by
  have hint : IsIntegral W ρ := by
    refine ⟨F.map (ιW p W hαk hα), hFm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap W (RatFuncZModClosure p)).comp (ιW p W hαk hα) = aX p := rfl
    rw [this, ← Polynomial.eval_map]
    exact hρ
  exact W.mem_of_valuation_le_one _ ((integers p W).isIntegral_iff_v_le_one.mp hint)

include hαk hα in
theorem eval_mem (B : Polynomial (Polynomial (ZMod p))) {θ : RatFuncZModClosure p} (hθ : θ ∈ W) :
    (B.map (aX p)).eval θ ∈ W := by
  have : (B.map (aX p)).eval θ = (((B.map (ιW p W hαk hα)).eval ⟨θ, hθ⟩ : W) : RatFuncZModClosure p) := by
    rw [Polynomial.eval_map, Polynomial.eval_map, ← W.subtype_apply, Polynomial.hom_eval₂]
    rfl
  rw [this]; exact Subtype.property _

include hαk hα in
theorem r_eval (F : Polynomial (Polynomial (ZMod p))) {θ : RatFuncZModClosure p} (hθ : θ ∈ W) :
    (F.map (aeval α : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom).eval
      ((rW p W hαk hα ⟨θ, hθ⟩ : kF p) : RatFuncZModClosure p) =
    (((rW p W hαk hα) ((F.map (ιW p W hαk hα)).eval ⟨θ, hθ⟩) : kF p) : RatFuncZModClosure p) := by
  have hcomp : (aeval α : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom =
      ((kF p).subtype.comp ((rW p W hαk hα).comp (ιW p W hαk hα))) := by
    ext q
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
        Function.comp_apply, Subfield.subtype_apply]
      exact (r_ιW p W hαk hα (C q)).symm
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
        Function.comp_apply, Subfield.subtype_apply]
      exact (r_ιW p W hαk hα X).symm
  rw [hcomp, Polynomial.eval_map, Polynomial.eval_map,
    Polynomial.hom_eval₂ F (ιW p W hαk hα) (rW p W hαk hα)]
  exact (Polynomial.hom_eval₂ F _ (kF p).subtype _).symm

end

end PolynomialResidueEval
end G
end PadicSections
