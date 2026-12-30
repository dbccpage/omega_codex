import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part02

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalUnipotentCuspidality
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (blk_apply uni_add uni_qs map_uni cont_uni)

variable {k : Type} [Field k] [NumberField k] {m i : ℕ}

theorem finEmbed_blockUnipotent (v : Pl k) (x : Blk m i → v.adicCompletion k) :
    (finitePlaceEmbedding v (uni x) : G k m) = uni fun p => ev v (x p) := by
  apply Units.ext
  show (1 + ((1 + blk x : Matrix (Fin m) (Fin m) _) - 1).map _ : Matrix (Fin m) (Fin m) (Ad k)) = 1 + blk _
  congr 1
  ext a b
  rw [add_sub_cancel_left, Matrix.map_apply, blk_apply, blk_apply]
  split_ifs
  · rfl
  · exact Prod.ext rfl (RestrictedProduct.single_zero ..)

theorem main : St_base → SimpleTypeUnipotentRadicalConj → SimpleTypeAutomorphicCuspidal := by
  intro hb h5 k _ _ _ m v δ ϖ D hL hU hc hQ hE
  refine ⟨hQ, fun i h0 hi g => ?_⟩
  obtain ⟨x, hJ, hχ⟩ := h5 k m v δ ϖ hL hU (gv v g) i h0 hi
  have hcm : g * finitePlaceEmbedding v ((gv v g)⁻¹ * uni x * gv v g) = uni (fun p => ev v (x p)) * g := by
    rw [← finEmbed_blockUnipotent]
    have C := hb.cmp k m
    apply C.ext
    · rw [map_mul glInfiniteComponent, map_mul glInfiniteComponent, (C.jF v _).1, (C.jF v _).1, mul_one, one_mul]
    · intro w
      rw [map_mul (gv w), map_mul (gv w)]
      by_cases hw : w = v
      · subst hw
        rw [(C.jF _ _).2.1, (C.jF _ _).2.1]
        group
      · rw [(C.jF v _).2.2 w hw, (C.jF v _).2.2 w hw, mul_one, one_mul]
  let F : (Blk m i → Ad k) → ℂ := fun y => D (uni y * g)
  have hFc : Continuous F := hc.comp (cont_uni.mul continuous_const)
  have hFp : Per F := by
    intro ξ y
    show D (uni (ra ξ + y) * g) = D (uni y * g)
    have e : (uni (ra ξ) : G k m) = rat (uni ξ) := (map_uni _ ξ).symm
    rw [uni_add, mul_assoc, e]
    exact hQ _ _ (uni_qs hi.le ξ)
  have hs := (hb.avg k (Blk m i)).shift F (fun p => ev v (x p)) hFc hFp
  have he : (fun y => F (y + fun p => ev v (x p))) =
      fun y => chi v δ ϖ 1 ((gv v g)⁻¹ * uni x * gv v g) * F y := by
    funext y
    show D (uni (y + _) * g) = _
    rw [uni_add, mul_assoc, ← hcm, ← mul_assoc]
    exact hE 1 _ _ hJ
  have hm : ∀ c : ℂ, avg (fun y => c * F y) = c * avg F := fun c => by
    simp only [avg]; exact integral_const_mul _ _
  rw [he, hm] at hs
  have h1 : (chi v δ ϖ 1 ((gv v g)⁻¹ * uni x * gv v g) - 1) * avg F = 0 := by
    rw [sub_mul, hs, one_mul, sub_self]
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hχ)

end GeneralLinearForms.Proofs₂.LocalUnipotentCuspidality
