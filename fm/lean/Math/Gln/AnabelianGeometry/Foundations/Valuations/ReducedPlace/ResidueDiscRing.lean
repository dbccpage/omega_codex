import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace IntegralValuedSubring

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  RationalFunctionValueReduction ConjugateSymmetricCoefficients

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def ResidueDiscSubring (D : Dat l a u) (i : Fin n) : Subring (MarkedLineTower l a) where
  carrier := {x | x ∈ D.w ∧ ∀ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (be : Option (HE.Cl K)), Over l a be W' → redPt u be = abar u a i → IsCongruentToIntegralConstant W'.1 (cH l a) u x}
  zero_mem' := ⟨D.w.zero_mem, fun _ _ _ _ => ⟨0, by simp, by simp⟩⟩
  one_mem' := ⟨D.w.one_mem, fun _ _ _ _ => ⟨1, by simp, by simp⟩⟩
  add_mem' := fun {x y} hx hy => ⟨AddMemClass.add_mem hx.1 hy.1, fun W' be h1' h2' => wu_closed_add (hx.2 W' be h1' h2') (hy.2 W' be h1' h2')⟩
  mul_mem' := fun {x y} hx hy => ⟨MulMemClass.mul_mem hx.1 hy.1, fun W' be h1' h2' => wu_closed_mul (hO W') (hx.2 W' be h1' h2') (hy.2 W' be h1' h2')⟩
  neg_mem' := fun {x} hx => ⟨NegMemClass.neg_mem hx.1, fun W' be h1' h2' => wu_closed_neg (hx.2 W' be h1' h2')⟩

theorem sig_c (σ : MarkedLineGaloisGroup l a) (c : HE.Cl K) : σ (cH l a c) = cH l a c := σ.commutes _

theorem sig_comp (σ : MarkedLineGaloisGroup l a) :
    (σ : MarkedLineTower l a →+* MarkedLineTower l a).comp (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) := by
  exact RingHom.ext fun x => σ.commutes x

def inverseTranslatePlace (σ : MarkedLineGaloisGroup l a) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a) :=
  ⟨W.1.comap (σ : MarkedLineTower l a →+* MarkedLineTower l a), fun h => W.2.1 (by
      ext y
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have : σ.symm y ∈ W.1.comap (σ : MarkedLineTower l a →+* MarkedLineTower l a) := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this),
    fun c => by rw [ValuationSubring.mem_comap]; exact (sig_c σ c).symm ▸ W.2.2 c⟩

theorem over_plc (σ : MarkedLineGaloisGroup l a) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (be : Option (HE.Cl K)) (h : Over l a be W) : Over l a be (inverseTranslatePlace σ W) := by
  obtain ⟨V, hV, e⟩ := h
  refine ⟨V, hV, ?_⟩
  change (W.1.comap (σ : MarkedLineTower l a →+* MarkedLineTower l a)).comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = V.1
  rw [ValuationSubring.comap_comap, sig_comp]
  exact e

theorem deck_apply_mem_Bs (D : Dat l a u) (i : Fin n) (σ : MarkedLineGaloisGroup l a) {x : MarkedLineTower l a} (hx : x ∈ ResidueDiscSubring D i) : σ x ∈ ResidueDiscSubring D i := by
  refine ⟨(D.keep σ x).2 hx.1, fun W' be h1' h2' => ?_⟩
  obtain ⟨c, hc, hv⟩ := hx.2 (inverseTranslatePlace σ W') be (over_plc σ W' be h1') h2'
  refine ⟨c, hc, ?_⟩
  have := (comap_val_lt W'.1 (σ : MarkedLineTower l a →+* MarkedLineTower l a) (x - cH l a c)).1 hv
  rwa [map_sub, RingHom.coe_coe, sig_c] at this

theorem val_sig (D : Dat l a u) (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a) (hx : D.w.valuation x < 1) :
    D.w.valuation (σ x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hx ⊢
  rcases hx with h | h
  · left; rw [h, map_zero]
  · right
    intro h2
    apply h
    rw [← map_inv₀] at h2
    exact (D.keep σ _).1 h2

end IntegralValuedSubring
end G
end PadicSections

namespace PadicSections
namespace G
namespace IntegralValuedSubring

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  RationalFunctionValueReduction ConjugateSymmetricCoefficients

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem kc (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) (x : MarkedLineTower l a) (hx : x ∈ ResidueDiscSubring D i) (hxv : D.w.valuation x < 1) :
    congruentToMaximalConstant W.1 (cH l a) u x := by
  have : IsGalois (RatFunc (HE.Cl K)) (MarkedLineTower l a) := tower_isGalois _ _ _ l _
  have hint : IsIntegral (RatFunc (HE.Cl K)) x := Algebra.IsIntegral.isIntegral x
  have hco := coeff_mem (F := RatFunc (HE.Cl K)) (K := MarkedLineTower l a) (ResidueDiscSubring D i) (fun y => D.w.valuation y < 1)
    (by simp) (fun y z hy hz => lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hy hz))
    (fun y hy z hz => by
      show D.w.valuation (y * z) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((D.w.valuation_le_one_iff _).2 hy.1)) hz)
    x (fun σ => deck_apply_mem_Bs D i σ hx) (fun σ => val_sig D σ x hxv)
  set p := (minpoly (RatFunc (HE.Cl K)) x).map (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) with hp
  have hmon : p.Monic := (minpoly.monic hint).map _
  have hroot : p.eval x = 0 := by
    rw [hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  refine congruentToMaximalConstant_of_root (hO W) (h1 W) (hx.2 W (a i) hW rfl) p hmon hroot fun j hj => ?_
  rw [hp, Polynomial.natDegree_map] at hj
  rw [hp, Polynomial.coeff_map]
  have hj' := hco j
  exact ev_main D i W hW _ (hj'.2 hj) (fun W' be h1' h2' => hj'.1.2 W' be h1' h2')

end IntegralValuedSubring
end G
end PadicSections
