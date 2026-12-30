import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.FibreRegroupingStatement
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ArtinAllFieldsLemmas.EulerProductFibreRegrouping

lemma multipliable_inv_one_sub {ι : Type*} (a : ι → ℂ) (h : Summable fun i => ‖a i‖) (hne : ∀ i, a i ≠ 1) :
    Multipliable fun i => (1 - a i)⁻¹ := by
  have he : (fun i => (1 - a i)⁻¹) = fun i => 1 + a i / (1 - a i) := by
    funext i
    have : (1 : ℂ) - a i ≠ 0 := sub_ne_zero.2 (hne i).symm
    field_simp
    ring
  rw [he]
  apply multipliable_one_add_of_summable
  apply Summable.of_norm_bounded_eventually (g := fun i => 2 * ‖a i‖) (h.mul_left 2)
  filter_upwards [h.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with i hi
  have h1 : (1 / 2 : ℝ) ≤ ‖1 - a i‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a i)
    rw [norm_one] at this
    linarith
  rw [norm_norm, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (a i)]

end ArtinAllFieldsLemmas.EulerProductFibreRegrouping

open ArtinAllFieldsLemmas.EulerProductFibreRegrouping in
theorem ArtinAllFieldsProofs.Z.B.headTprodFiber_holds : ArtinAllFieldsProofs.Z.B.HeadTprodFiber := by
  classical
  unfold ArtinAllFieldsProofs.Z.B.HeadTprodFiber
  intro W V J _ π hfin a b ha hb ha1 hb1 hprod
  have := Fintype.ofFinite J
  have hV : HasProd (fun v => (1 - a v)⁻¹) (∏' v, (1 - a v)⁻¹) :=
    (multipliable_inv_one_sub a ha ha1).hasProd
  have hS := (Equiv.sigmaFiberEquiv π).hasProd_iff.2 hV
  have hW : HasProd (fun w => ∏ j, (1 - b j w)⁻¹) (∏' v, (1 - a v)⁻¹) := by
    refine hS.sigma fun w => ?_
    have : Finite {v // π v = w} := (hfin w).to_subtype
    have := Fintype.ofFinite {v // π v = w}
    convert hasProd_fintype _ using 1
    have h2 := hprod w
    rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype] at h2
    rw [Finset.prod_inv_distrib, ← h2, ← Finset.prod_inv_distrib]
    rfl
  have hJ : HasProd (fun w => ∏ j, (1 - b j w)⁻¹) (∏ j, ∏' w, (1 - b j w)⁻¹) :=
    hasProd_prod fun j _ => (multipliable_inv_one_sub (b j) (hb j) (hb1 j)).hasProd
  rw [finprod_eq_prod_of_fintype]
  exact hW.unique hJ
