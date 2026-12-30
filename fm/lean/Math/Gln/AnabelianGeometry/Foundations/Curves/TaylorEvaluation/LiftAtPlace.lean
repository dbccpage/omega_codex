import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.BundledLift
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.TaylorAtPoint
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.OrderFromApproximation

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem lift_subalgebra_map_mem_valuationSubring {x f : F} {L : ℕ} (ℓ : VEvLift (k := k) x f L) (z : F →ₐ[k] K₁)
    (O : ValuationSubring K₁) (hO : ∀ c : k, algebraMap k K₁ c ∈ O) (hx : z x ∈ O) (hf : z f ∈ O)
    (hu : z (vEvTayL_E (algebraMap k F) x f (derivative ℓ.M))⁻¹ ∈ O) : ∀ t ∈ ℓ.R, z t ∈ O := by
  rw [ℓ.hR]
  refine map_mem_valuationSubring_of_mem_adjoin z O hO _ ?_
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact hx
  · exact hf
  · exact hu

theorem inv_mem_of_valuation_eq_one₂ (O : ValuationSubring K₁) (g : K₁) (h : O.valuation g = 1) : g⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem lift_coeff_values_at_place {x : F} {m L : ℕ} (ph : Fin m → F) (ℓ : ∀ r, VEvLift (k := k) x (ph r) L)
    (w : HPlace k F) (hres : VEvValEx w) (hx : x ∈ w.1) (hph : ∀ r, ph r ∈ w.1)
    (hu : ∀ r, w.1.valuation (vEvTayL_E (algebraMap k F) x (ph r) (derivative (ℓ r).M)) = 1)
    (hT : ∀ r i, (((ℓ r).a.coeff i : (ℓ r).R) : F) ∈ w.1)
    (c0 : k) (hs : IsUnif w (x - algebraMap k F c0)) (a : Fin m → k) (e0 : ℕ) (he0 : e0 ≤ L)
    (hord : w.1.valuation (∑ r, algebraMap k F (a r) * ph r) =
      w.1.valuation (x - algebraMap k F c0) ^ e0) :
    (∀ i < e0, ∑ r, a r * vEvVal w hres ⟨(((ℓ r).a.coeff i : (ℓ r).R) : F), hT r i⟩ = 0) ∧
      ∑ r, a r * vEvVal w hres ⟨(((ℓ r).a.coeff e0 : (ℓ r).R) : F), hT r e0⟩ ≠ 0 := by
  classical
  set ρ := vEvVal w hres with hρ
  set ιw := constantsToValuationRing₃ (K₁ := F) w with hιw
  have hRr : ∀ r, ∀ t ∈ (ℓ r).R, (AlgHom.id k F) t ∈ w.1 := fun r =>
    lift_subalgebra_map_mem_valuationSubring (ℓ r) (AlgHom.id k F) w.1 w.2.1 hx (hph r) (inv_mem_of_valuation_eq_one₂ w.1 _ (hu r))
  set ζ : ∀ r, ↥(ℓ r).R →+* ↥w.1 := fun r => subalgebraToValuationRing (AlgHom.id k F) w.1 (ℓ r).R (hRr r)
  set θ : ∀ r, ↥(ℓ r).R →+* k := fun r => ρ.comp (ζ r)
  have hc0 : ρ ⟨x, hx⟩ = c0 := vEvVal_eq w hres ⟨x, hx⟩ hs.1
  set X0 : ↥w.1 := ⟨x, hx⟩ - ιw c0 with hX0
  have hX0F : ((X0 : w.1) : F) = x - algebraMap k F c0 := rfl
  have hsub : ∀ c : k, (w.1.subtype).comp ιw c = algebraMap k F c := fun c => rfl
  have hsubc : (w.1.subtype).comp ιw = algebraMap k F := by ext c; rfl
  have hstep : ∀ r, w.1.valuation (((((ℓ r).a.map (θ r)).map ιw).eval X0 - ⟨ph r, hph r⟩ : w.1) : F)
      ≤ w.1.valuation ((X0 : w.1) : F) ^ (L + 1) := by
    intro r
    have hθ : (θ r).comp (algebraMap k (ℓ r).R) = RingHom.id k := by
      ext c; exact vEvVal_alg w hres c
    have hd := map_dvd (mapRingHom (θ r)) (ℓ r).hdiv
    rw [map_pow, vEvTayU_hom (mapRingHom (θ r)), vEvTayL_G_map, hθ] at hd
    simp only [coe_mapRingHom, map_X] at hd
    have hE0 : vEvTayL_E (ιw.comp (RingHom.id k)) ⟨x, hx⟩ ⟨ph r, hph r⟩ (ℓ r).M = 0 := by
      apply Subtype.val_injective
      have := vEvTayL_E_map ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ (ℓ r).M w.1.subtype
      rw [RingHom.comp_id]
      refine (this.trans ?_)
      rw [hsubc]; exact (ℓ r).hE0
    have hE1 : w.1.valuation ((vEvTayL_E (ιw.comp (RingHom.id k)) ⟨x, hx⟩ ⟨ph r, hph r⟩
        (derivative (ℓ r).M) : w.1) : F) = 1 := by
      have := vEvTayL_E_map ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ (derivative (ℓ r).M) w.1.subtype
      rw [RingHom.comp_id]
      rw [show ((vEvTayL_E ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ (derivative (ℓ r).M) : w.1) : F) =
        w.1.subtype (vEvTayL_E ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ (derivative (ℓ r).M)) from rfl, this, hsubc]
      exact hu r
    refine vEvTayU_step (RingHom.id k) (ρ ⟨x, hx⟩) (ρ ⟨ph r, hph r⟩) (ℓ r).M ((ℓ r).a.map (θ r))
      ?_ L hd w.1 ιw X0 ⟨x, hx⟩ ⟨ph r, hph r⟩ ?_ ?_ ?_ hE0 hE1
    · rw [coeff_map, (ℓ r).ha0]; rfl
    · rw [hc0, hX0]; ring
    · rw [hX0F]; exact hs.1
    · have := vEvVal_spec w hres ⟨ph r, hph r⟩
      rw [Valuation.map_sub_swap] at this
      exact this
  set B : k[X] := ∑ r, C (a r) * (ℓ r).a.map (θ r) with hB
  have hBc : ∀ i, B.coeff i = ∑ r, a r * ρ ⟨(((ℓ r).a.coeff i : (ℓ r).R) : F), hT r i⟩ := by
    intro i
    rw [hB, finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, coeff_map]; rfl
  set g : ↥w.1 := ∑ r, ιw (a r) * ⟨ph r, hph r⟩ with hg
  have hgF : ((g : w.1) : F) = ∑ r, algebraMap k F (a r) * ph r := by
    show w.1.subtype g = _
    rw [hg, map_sum]; rfl
  have hBe : (B.map ιw).eval X0 = ∑ r, ιw (a r) * ((((ℓ r).a.map (θ r)).map ιw).eval X0) := by
    rw [hB, Polynomial.map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.map_mul, map_C, eval_mul, eval_C]
  have happ : w.1.valuation (((g - (B.map ιw).eval X0) : w.1) : F) ≤
      w.1.valuation ((X0 : w.1) : F) ^ (L + 1) := by
    have he : g - (B.map ιw).eval X0 =
        ∑ r, ιw (a r) * (⟨ph r, hph r⟩ - (((ℓ r).a.map (θ r)).map ιw).eval X0) := by
      rw [hBe, hg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [he, show ((∑ r, ιw (a r) * (⟨ph r, hph r⟩ - (((ℓ r).a.map (θ r)).map ιw).eval X0) : w.1) : F)
      = ∑ r, ((ιw (a r) * (⟨ph r, hph r⟩ - (((ℓ r).a.map (θ r)).map ιw).eval X0) : w.1) : F)
      from map_sum w.1.subtype _ _]
    refine Valuation.map_sum_le _ fun r _ => ?_
    rw [show ((ιw (a r) * (⟨ph r, hph r⟩ - (((ℓ r).a.map (θ r)).map ιw).eval X0) : w.1) : F) =
      ((ιw (a r) : w.1) : F) * (-(((((ℓ r).a.map (θ r)).map ιw).eval X0 - ⟨ph r, hph r⟩ : w.1) : F))
      by push_cast; ring]
    rw [map_mul, Valuation.map_neg]
    exact le_trans (mul_le_of_le_one_left' (w.1.valuation_le_one _)) (hstep r)
  have hs1 : w.1.valuation ((X0 : w.1) : F) < 1 := by rw [hX0F]; exact hs.1
  have hs0 : w.1.valuation ((X0 : w.1) : F) ≠ 0 := by rw [hX0F]; exact Voc_unif_ne_zero w hs
  have hgv : w.1.valuation ((g : w.1) : F) = w.1.valuation ((X0 : w.1) : F) ^ e0 := by
    rw [hgF, hX0F]; exact hord
  obtain ⟨h1, h2⟩ := vEvOrd_main w.1 ιw (constantsToValuationRing₃_val w) B X0 g hs1 hs0 (L + 1) e0 (by omega)
    happ hgv
  exact ⟨fun i hi => by rw [← hBc]; exact h1 i hi, by rw [← hBc]; exact h2⟩

end G
end PadicSections

end
