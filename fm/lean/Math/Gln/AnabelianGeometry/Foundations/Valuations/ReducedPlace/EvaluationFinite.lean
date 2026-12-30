import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.RescaledFraction

noncomputable section

namespace PadicSections
namespace G
namespace FiniteReductionEvaluation

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction MonicPolynomialRescaling PolynomialValueCongruence CompositeRingCongruentToConstant
  NumeratorInMaximalIdeal Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem eval_sub (P : Polynomial u) (c : u) :
    (P.map u.subtype).eval (c : HE.Cl K) = ((P.eval c : u) : HE.Cl K) := by
  rw [eval_map]; exact eval₂_at_apply (u.subtype) c

theorem res_eval (P : Polynomial u) (c : u) :
    IsLocalRing.residue u (P.eval c) = (P.map (IsLocalRing.residue u)).eval (IsLocalRing.residue u c) := by
  rw [eval_map, eval₂_at_apply]

theorem val_one_of (x : u) (h : IsLocalRing.residue u x ≠ 0) : u.valuation (x : HE.Cl K) = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit] at h
  exact (ValuationSubring.valuation_eq_one_iff u x).1 h

theorem val_lt_of (x : u) (h : IsLocalRing.residue u x = 0) : u.valuation (x : HE.Cl K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h
  exact h

theorem root_red (e : RatFunc (HE.Cl K)) (i : Fin n)
    (hPl : ∀ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
      (be : Option (HE.Cl K)), Over l a be W' → redPt u be = abar u a i →
      IsCongruentToIntegralConstant W'.1 (cH l a) u (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e))
    (r : HE.Cl K) (hr : r ∈ e.denom.roots) : redPt u (some r) ≠ abar u a i := by
  intro h
  have hr' : e.denom.IsRoot r := (mem_roots (RatFunc.denom_ne_zero e)).1 hr
  obtain ⟨W', hW'⟩ := exists_over (l := l) (a := a) (some r)
  have h2 := mem_O (hO W') (hPl W' (some r) hW' h)
  exact absurd (pole e r hr' W' hW') (not_lt.2 h2)

theorem ev_fin (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (c : HE.Cl K) (hc : c ∈ u) (hai : a i = some c) (hW : Over l a (a i) W) (e : RatFunc (HE.Cl K))
    (he : D.w.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) < 1)
    (hPl : ∀ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
      (be : Option (HE.Cl K)), Over l a be W' → redPt u be = abar u a i →
      IsCongruentToIntegralConstant W'.1 (cH l a) u (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e)) :
    congruentToMaximalConstant W.1 (cH l a) u (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) := by
  obtain ⟨Pu, hE, hQne, hPolynomialPresentation, -⟩ := split D e he
  set R := e.denom.roots
  set Qu := (R.map (fct u)).prod
  have hab : abar u a i = some (IsLocalRing.residue u ⟨c, hc⟩) := by
    simp only [abar, hai, redPt, dif_pos hc]
  have hR : ∀ r ∈ R, ∀ h : r ∈ u, IsLocalRing.residue u ⟨r, h⟩ ≠ IsLocalRing.residue u ⟨c, hc⟩ := by
    intro r hr h e'
    apply root_red e i hPl r hr
    rw [hab]
    simp only [redPt, dif_pos h, e']
  have hQev := prod_res_eval_ne u R ⟨c, hc⟩ hR
  rw [hai] at hW
  have ht := over_some hW
  have hQc := eval_cong W.1 (cH l a) (hO W) _ c ht (Qu.map u.subtype)
  rw [show c = ((⟨c, hc⟩ : u) : HE.Cl K) from rfl, eval_sub] at hQc
  have hQv : u.valuation ((Qu.eval ⟨c, hc⟩ : u) : HE.Cl K) = 1 := by
    apply val_one_of; rw [res_eval]; exact hQev
  have hQi := wu_inv_of_congruent_unit (u := u) (h1 W) hQv hQc
  have hPc := eval_cong W.1 (cH l a) (hO W) _ c ht (Pu.map u.subtype)
  rw [show c = ((⟨c, hc⟩ : u) : HE.Cl K) from rfl, eval_sub] at hPc
  have hPv : u.valuation ((Pu.eval ⟨c, hc⟩ : u) : HE.Cl K) < 1 := by
    apply val_lt_of; rw [res_eval, hPolynomialPresentation, eval_zero]
  have hPm : congruentToMaximalConstant W.1 (cH l a) u (polynomialValueInTower l a (Pu.map u.subtype)) := ⟨_, hPv, hPc⟩
  rw [hE, div_eq_inv_mul]
  exact congruentToMaximalConstant_mul (hO W) hQi hPm

end FiniteReductionEvaluation
end G
end PadicSections
