import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.LiftAtPlace

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem valuation_eval_eq_pow_of_lowest_coeff_unit {K : Type} [Field K] (O : ValuationSubring K) (b : (↥O)[X]) (s : O)
    (hs1 : O.valuation (s : K) < 1) (i0 : ℕ) (hlow : ∀ i < i0, b.coeff i = 0)
    (hi0 : O.valuation ((b.coeff i0 : O) : K) = 1) :
    O.valuation ((b.eval s : O) : K) = O.valuation (s : K) ^ i0 := by
  obtain ⟨b', rfl⟩ := (X_pow_dvd_iff).2 hlow
  have hb0 : b'.coeff 0 = (X ^ i0 * b').coeff i0 := by
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  rw [eval_mul, eval_pow, eval_X]
  obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub s 0 b'
  rw [sub_zero, ← coeff_zero_eq_eval_zero] at hr
  have he : b'.eval s = b'.coeff 0 + s * r := by rw [← hr]; ring
  rw [he]
  push_cast
  rw [map_mul, map_pow]
  have h1 : O.valuation ((b'.coeff 0 : O) : K) = 1 := by rw [hb0]; exact hi0
  have hlt : O.valuation ((s : K) * (r : K)) < O.valuation ((b'.coeff 0 : O) : K) := by
    rw [h1, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one r)) hs1
  have hv : O.valuation (((b'.coeff 0 : O) : K) + (s : K) * (r : K)) = 1 := by
    rw [← h1]
    first | exact Valuation.map_add_eq_of_lt_right _ hlt | exact Valuation.map_add_eq_of_lt_left _ hlt
  rw [hv, mul_one]

theorem lifts_at_place_above {x : F} {m L : ℕ} (ph : Fin m → F) (ℓ : ∀ r, VEvLift (k := k) x (ph r) L)
    (z : F →ₐ[k] K₁) (P : HPlace k K₁) (w : HPlace k F) (hw : w.1 = VBs z P)
    (hresw : VEvValEx w) (hresP : VEvValEx P) (hx : x ∈ w.1) (hph : ∀ r, ph r ∈ w.1)
    (hu : ∀ r, w.1.valuation (vEvTayL_E (algebraMap k F) x (ph r) (derivative (ℓ r).M)) = 1)
    (c : Fin m → K₁) (hc : ∀ r, c r ∈ P.1) (e0 : ℕ) (he0 : e0 ≤ L)
    (hX0 : algebraMap k K₁ (vEvVal w hresw ⟨x, hx⟩) - z x ≠ 0)
    (hH : ∀ i < e0, ∑ r, c r * z (((ℓ r).a.coeff i : (ℓ r).R) : F) = 0)
    (hHe : P.1.valuation (∑ r, c r * z (((ℓ r).a.coeff e0 : (ℓ r).R) : F)) = 1) :
    P.1.valuation (∑ r, c r * algebraMap k K₁ (vEvVal w hresw ⟨ph r, hph r⟩)) =
      P.1.valuation (algebraMap k K₁ (vEvVal w hresw ⟨x, hx⟩) - z x) ^ e0 := by
  classical
  set ρ := vEvVal w hresw with hρ
  set ιP := constantsToValuationRing₃ P with hιP
  set ιw := constantsToValuationRing₃ (K₁ := F) w with hιw
  have hxz : z x ∈ P.1 := (mem_placeBelow_iff z P x).1 (hw ▸ hx)
  have hphz : ∀ r, z (ph r) ∈ P.1 := fun r => (mem_placeBelow_iff z P (ph r)).1 (hw ▸ hph r)
  have huz : ∀ r, z (vEvTayL_E (algebraMap k F) x (ph r) (derivative (ℓ r).M))⁻¹ ∈ P.1 := by
    intro r
    rw [map_inv₀]
    exact inv_mem_of_valuation_eq_one₂ P.1 _ ((valuation_eq_one_iff_placeBelow z P w hw _).1 (hu r))
  have hRr : ∀ r, ∀ t ∈ (ℓ r).R, z t ∈ P.1 := fun r =>
    lift_subalgebra_map_mem_valuationSubring (ℓ r) z P.1 P.2.1 hxz (hphz r) (huz r)
  set ζ : ∀ r, ↥(ℓ r).R →+* ↥P.1 := fun r => subalgebraToValuationRing z P.1 (ℓ r).R (hRr r)
  set X0 : ↥P.1 := ιP (ρ ⟨x, hx⟩) - ⟨z x, hxz⟩ with hX0d
  have hX0F : ((X0 : P.1) : K₁) = algebraMap k K₁ (ρ ⟨x, hx⟩) - z x := rfl
  have hsmall : ∀ g : F, ∀ hg : g ∈ w.1,
      P.1.valuation (z g - algebraMap k K₁ (ρ ⟨g, hg⟩)) < 1 := by
    intro g hg
    have := vEvVal_spec w hresw ⟨g, hg⟩
    rw [valuation_lt_one_iff_placeBelow z P w hw, map_sub, AlgHom.commutes] at this
    exact this
  have hsubc : (w.1.subtype).comp ιw = algebraMap k F := by ext c; rfl
  have hval : ∀ r (Q : Polynomial k[X]), vEvTayL_E (RingHom.id k) (ρ ⟨x, hx⟩) (ρ ⟨ph r, hph r⟩) Q =
      ρ (vEvTayL_E ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ Q) := by
    intro r Q
    rw [vEvTayL_E_map]
    congr 1
    ext c; exact (vEvVal_alg w hresw c).symm
  have hsub : ∀ r (Q : Polynomial k[X]), ((vEvTayL_E ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ Q : w.1) : F) =
      vEvTayL_E (algebraMap k F) x (ph r) Q := by
    intro r Q
    show w.1.subtype _ = _
    rw [vEvTayL_E_map, hsubc]; rfl
  have hstep : ∀ r, P.1.valuation ((((ℓ r).a.map (ζ r)).eval X0 - ιP (ρ ⟨ph r, hph r⟩) : P.1) : K₁)
      ≤ P.1.valuation ((X0 : P.1) : K₁) ^ (L + 1) := by
    intro r
    have hcomp : (ζ r).comp (algebraMap k (ℓ r).R) = ιP := subalgebraToValuationRing_comp z P (ℓ r).R (hRr r)
    have hE0' : vEvTayL_E ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ (ℓ r).M = 0 := by
      apply Subtype.val_injective
      rw [hsub]; exact (ℓ r).hE0
    have hEP : ∀ Q : Polynomial k[X], vEvTayL_E ((ζ r).comp (algebraMap k (ℓ r).R))
        (ιP (ρ ⟨x, hx⟩)) (ιP (ρ ⟨ph r, hph r⟩)) Q =
        ιP (vEvTayL_E (RingHom.id k) (ρ ⟨x, hx⟩) (ρ ⟨ph r, hph r⟩) Q) := by
      intro Q
      rw [hcomp, vEvTayL_E_map, RingHom.comp_id]
    refine vEvTayU_step (algebraMap k (ℓ r).R) ⟨x, (ℓ r).hx⟩ ⟨ph r, (ℓ r).hf⟩ (ℓ r).M (ℓ r).a
      (ℓ r).ha0 L (ℓ r).hdiv P.1 (ζ r) X0 (ιP (ρ ⟨x, hx⟩)) (ιP (ρ ⟨ph r, hph r⟩)) ?_ ?_ ?_ ?_ ?_
    · rw [hX0d, show (ζ r) ⟨x, (ℓ r).hx⟩ = ⟨z x, hxz⟩ from rfl]; ring
    · rw [hX0F, Valuation.map_sub_swap]; exact hsmall x hx
    · exact hsmall (ph r) (hph r)
    · rw [hEP, hval, hE0', map_zero, map_zero]
    · rw [hEP, hval]
      refine constantsToValuationRing₃_val P _ fun h0 => ?_
      have h1 := vEvVal_spec w hresw (vEvTayL_E ιw ⟨x, hx⟩ ⟨ph r, hph r⟩ (derivative (ℓ r).M))
      rw [h0, map_zero, sub_zero, hsub] at h1
      rw [hu r] at h1; exact lt_irrefl _ h1
  set cO : Fin m → ↥P.1 := fun r => ⟨c r, hc r⟩
  set Hp : (↥P.1)[X] := ∑ r, C (cO r) * (ℓ r).a.map (ζ r) with hHp
  have hHc : ∀ i, ((Hp.coeff i : P.1) : K₁) = ∑ r, c r * z (((ℓ r).a.coeff i : (ℓ r).R) : F) := by
    intro i
    rw [hHp, finsetSum_coeff]
    show P.1.subtype _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, coeff_map]; rfl
  set G : ↥P.1 := ∑ r, cO r * ιP (ρ ⟨ph r, hph r⟩) with hG
  have hGF : ((G : P.1) : K₁) = ∑ r, c r * algebraMap k K₁ (ρ ⟨ph r, hph r⟩) := by
    show P.1.subtype G = _
    rw [hG, map_sum]; rfl
  have hHe' : Hp.eval X0 = ∑ r, cO r * (((ℓ r).a.map (ζ r)).eval X0) := by
    rw [hHp, eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [eval_mul, eval_C]
  have happ : P.1.valuation (((G - Hp.eval X0) : P.1) : K₁) ≤
      P.1.valuation ((X0 : P.1) : K₁) ^ (L + 1) := by
    have he : G - Hp.eval X0 =
        ∑ r, cO r * (ιP (ρ ⟨ph r, hph r⟩) - ((ℓ r).a.map (ζ r)).eval X0) := by
      rw [hHe', hG, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [he, show ((∑ r, cO r * (ιP (ρ ⟨ph r, hph r⟩) - ((ℓ r).a.map (ζ r)).eval X0) : P.1) : K₁)
      = ∑ r, ((cO r * (ιP (ρ ⟨ph r, hph r⟩) - ((ℓ r).a.map (ζ r)).eval X0) : P.1) : K₁)
      from map_sum P.1.subtype _ _]
    refine Valuation.map_sum_le _ fun r _ => ?_
    rw [show ((cO r * (ιP (ρ ⟨ph r, hph r⟩) - ((ℓ r).a.map (ζ r)).eval X0) : P.1) : K₁) =
      ((cO r : P.1) : K₁) * (-((((ℓ r).a.map (ζ r)).eval X0 - ιP (ρ ⟨ph r, hph r⟩) : P.1) : K₁))
      by push_cast; ring]
    rw [map_mul, Valuation.map_neg]
    exact le_trans (mul_le_of_le_one_left' (P.1.valuation_le_one _)) (hstep r)
  have hs1 : P.1.valuation ((X0 : P.1) : K₁) < 1 := by
    rw [hX0F, Valuation.map_sub_swap]; exact hsmall x hx
  have hs0 : P.1.valuation ((X0 : P.1) : K₁) ≠ 0 := by
    rw [hX0F]; exact (Valuation.ne_zero_iff _).2 hX0
  have hlow : ∀ i < e0, Hp.coeff i = 0 := by
    intro i hi
    apply Subtype.val_injective
    rw [hHc]; exact hH i hi
  have hlead := valuation_eval_eq_pow_of_lowest_coeff_unit P.1 Hp X0 hs1 e0 hlow (by rw [hHc]; exact hHe)
  have hpl : P.1.valuation ((X0 : P.1) : K₁) ^ (L + 1) < P.1.valuation ((X0 : P.1) : K₁) ^ e0 :=
    vEvOrd_pow_lt P.1 _ hs1 hs0 (by omega)
  have hsum : ((G : P.1) : K₁) = (((G - Hp.eval X0) : P.1) : K₁) + ((Hp.eval X0 : P.1) : K₁) := by
    push_cast; ring
  rw [← hGF, hsum, ← hX0F, ← hlead]
  have hlt : P.1.valuation (((G - Hp.eval X0) : P.1) : K₁) < P.1.valuation ((Hp.eval X0 : P.1) : K₁) := by
    rw [hlead]; exact lt_of_le_of_lt happ hpl
  first | exact Valuation.map_add_eq_of_lt_right _ hlt | exact Valuation.map_add_eq_of_lt_left _ hlt

end G
end PadicSections

end
