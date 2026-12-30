import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.UnimodularPairs

noncomputable section

namespace PadicSections
namespace G
namespace PsiRankOne

open TruncatedWittModel WordOperatorAppend UnimodularBezout

def psi {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (e : M →ₗ[R] M)
    (b : Module.Basis (Fin 1) R (LinearMap.range e)) : M →ₗ[R] R :=
  (b.coord 0).comp e.rangeRestrict

theorem rk1 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (e : M →ₗ[R] M)
    (b : Module.Basis (Fin 1) R (LinearMap.range e)) (y : M) :
    e y = psi e b y • (b 0 : M) := by
  show ((e.rangeRestrict y : LinearMap.range e) : M) = _
  conv_lhs => rw [← b.sum_repr (e.rangeRestrict y)]
  simp [psi]

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem pick_a (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (n : ℕ) [IsLocalRing (PowerQuotientRing W p (n + 1))]
    (hunit : ∀ w : W, (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) w : PowerQuotientRing W p (n + 1)))
    (F E : X.L (n + 1) →ₗ[PowerQuotientRing W p (n + 1)] X.L (n + 1))
    (bF : Module.Basis (Fin 1) (PowerQuotientRing W p (n + 1)) (LinearMap.range F))
    (bE : Module.Basis (Fin 2) (PowerQuotientRing W p (n + 1)) (LinearMap.range E))
    (uF uE midw : List Sg)
    (hF : ∀ x : X.L (n + 1), (F x : X.A (n + 1)) = X.ModelWordOperator (n + 1) uF x)
    (hE : ∀ x : X.L (n + 1), (E x : X.A (n + 1)) = X.ModelWordOperator (n + 1) uE x)
    (Lr : Set (X.A 1))
    (hE1 : ∀ z ∈ Lr, X.ModelWordOperator 1 uE z = z)
    (hLrF : ∀ z ∈ Lr, X.ModelWordOperator 1 uF z ∈ Lr)
    (hmid : ∀ z ∈ Lr, X.ModelWordOperator 1 midw z ∈ Lr)
    (hinj : ∀ z ∈ Lr, X.ModelWordOperator 1 midw z = 0 → z = 0)
    (hy : ∃ y ∈ Lr, X.ModelWordOperator 1 uF y ≠ 0)
    (hlift : ∀ z ∈ Lr, ∃ c : Fin 2 → W,
      z = (Ideal.Quotient.mk (Ideal.span {p ^ 1}) (c 0) : PowerQuotientRing W p 1) •
          down X n ((bE 0 : X.L (n + 1)) : X.A (n + 1)) +
        (Ideal.Quotient.mk (Ideal.span {p ^ 1}) (c 1) : PowerQuotientRing W p 1) •
          down X n ((bE 1 : X.L (n + 1)) : X.A (n + 1)))
    (z : PowerQuotientRing W p (n + 1)) :
    ∃ a : LinearMap.range E →ₗ[PowerQuotientRing W p (n + 1)] LinearMap.range E, LinearMap.det a = 1 ∧
      psi F bF ((a ⟨E ⟨X.ModelWordOperator (n + 1) midw ((bF 0 : X.L (n + 1)) : X.A (n + 1)),
        tw_mem X hA _ midw _ (bF 0 : X.L (n + 1)).2⟩, LinearMap.mem_range_self _ _⟩ :
          LinearMap.range E) : X.L (n + 1)) = z := by
  classical
  obtain ⟨y, hyL, hy0⟩ := hy
  obtain ⟨c, hc⟩ := hlift y hyL
  set v : X.L (n + 1) := ((bF 0 : LinearMap.range F) : X.L (n + 1)) with hv
  set x : X.L (n + 1) := (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) (c 0) : PowerQuotientRing W p (n + 1)) •
      (bE 0 : X.L (n + 1)) +
    (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) (c 1) : PowerQuotientRing W p (n + 1)) • (bE 1 : X.L (n + 1)) with hx
  have hdx : down X n ((x : X.L (n + 1)) : X.A (n + 1)) = y := by
    rw [hc, hx, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add,
      down_smul X hA, down_smul X hA]
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (psi F bF x)
  have hd1 : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) • down X n (v : X.A (n + 1)) =
      X.ModelWordOperator 1 uF y := by
    symm
    calc X.ModelWordOperator 1 uF y = X.ModelWordOperator 1 uF (down X n (x : X.A (n + 1))) := by rw [hdx]
      _ = down X n (X.ModelWordOperator (n + 1) uF (x : X.A (n + 1))) := (down_tw X hA uF n _).symm
      _ = down X n ((F x : X.L (n + 1)) : X.A (n + 1)) := by rw [hF]
      _ = down X n (psi F bF x • (v : X.A (n + 1))) := by rw [rk1 F bF x, Submodule.coe_smul]
      _ = down X n ((Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) w : PowerQuotientRing W p (n + 1)) •
            (v : X.A (n + 1))) := by rw [hw]
      _ = _ := down_smul X hA w n _
  have hρ : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) ≠ 0 := by
    intro h0; apply hy0; rw [← hd1, h0, zero_smul]
  have hux : IsUnit (psi F bF x) := by rw [← hw]; exact hunit w hρ
  have hpx : psi F bF x =
      (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) (c 0) : PowerQuotientRing W p (n + 1)) * psi F bF (bE 0 : X.L (n + 1)) +
      (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) (c 1) : PowerQuotientRing W p (n + 1)) * psi F bF (bE 1 : X.L (n + 1)) := by
    rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨t0, t1, ht⟩ := exists_dot_eq_one_of_isUnit (fun i => psi F bF (bE i : X.L (n + 1)))
    (unit_of_sum (fun i => (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) (c i) : PowerQuotientRing W p (n + 1)))
      (fun i => psi F bF (bE i : X.L (n + 1))) (by convert hux using 1; exact hpx.symm))
  set w1 : X.L (n + 1) := ⟨X.ModelWordOperator (n + 1) midw (v : X.A (n + 1)), tw_mem X hA _ midw _ v.2⟩ with hw1
  set v0 : LinearMap.range E := ⟨E w1, LinearMap.mem_range_self _ _⟩ with hv0
  have hdv0 : down X n ((v0 : X.L (n + 1)) : X.A (n + 1)) ≠ 0 := by
    have e1 : down X n ((v0 : X.L (n + 1)) : X.A (n + 1)) =
        X.ModelWordOperator 1 uE (X.ModelWordOperator 1 midw (down X n (v : X.A (n + 1)))) := by
      show down X n ((E w1 : X.L (n + 1)) : X.A (n + 1)) = _
      rw [hE, down_tw X hA]
      congr 1
      exact down_tw X hA midw n _
    rw [e1]
    intro h0
    have hr : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) •
        X.ModelWordOperator 1 uE (X.ModelWordOperator 1 midw (down X n (v : X.A (n + 1)))) = X.ModelWordOperator 1 midw (X.ModelWordOperator 1 uF y) := by
      calc _ = X.ModelWordOperator 1 uE (X.ModelWordOperator 1 midw ((Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) •
            down X n (v : X.A (n + 1)))) := by rw [map_smul, map_smul]
        _ = X.ModelWordOperator 1 uE (X.ModelWordOperator 1 midw (X.ModelWordOperator 1 uF y)) := by rw [hd1]
        _ = _ := hE1 _ (hmid _ (hLrF y hyL))
    rw [h0, smul_zero] at hr
    exact hy0 (hinj _ (hLrF y hyL) hr.symm)
  have hcu : ∃ i, IsUnit (bE.repr v0 i) := by
    by_contra hn
    push_neg at hn
    apply hdv0
    obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (bE.repr v0 0)
    obtain ⟨a1, ha1⟩ := Ideal.Quotient.mk_surjective (bE.repr v0 1)
    have z0 : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) a0 : PowerQuotientRing W p 1) = 0 := by
      by_contra h; exact hn 0 (ha0 ▸ hunit a0 h)
    have z1 : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) a1 : PowerQuotientRing W p 1) = 0 := by
      by_contra h; exact hn 1 (ha1 ▸ hunit a1 h)
    have hsum := bE.sum_repr v0
    rw [Fin.sum_univ_two, ← ha0, ← ha1] at hsum
    rw [← hsum]
    simp only [Submodule.coe_add, Submodule.coe_smul]
    rw [map_add, down_smul X hA, down_smul X hA, z0, z1, zero_smul, zero_smul, add_zero]
  obtain ⟨x0, x1, hxx⟩ := exists_det_eq_one_of_isUnit (bE.repr v0) hcu
  obtain ⟨M, hdet, hz⟩ := pick (bE.repr v0 0) (bE.repr v0 1) (psi F bF (bE 0 : X.L (n + 1)))
    (psi F bF (bE 1 : X.L (n + 1))) z ⟨x0, x1, hxx⟩ ⟨t0, t1, ht⟩
  refine ⟨Matrix.toLin bE bE M, by rw [LinearMap.det_toLin]; exact hdet, ?_⟩
  rw [Matrix.toLin_apply, Fin.sum_univ_two]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  rw [← hz]
  ring

end PsiRankOne
end G
end PadicSections
