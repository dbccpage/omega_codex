import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.RankTwoPrimitive

noncomputable section

namespace PadicSections
namespace G
namespace BlockMu

open TruncatedWittModel WordOperatorAppend

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem blk_mu (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (n : ℕ) [IsLocalRing (PowerQuotientRing W p (n + 1))]
    (hunit : ∀ (κ : ℕ) (w : W), (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span {p ^ κ}) w : PowerQuotientRing W p κ))
    (Lr : Submodule (PowerQuotientRing W p 1) (X.A 1))
    (v : X.A (n + 1)) (hvL : v ∈ X.L (n + 1)) (φ : X.A (n + 1) →ₗ[PowerQuotientRing W p (n + 1)] PowerQuotientRing W p (n + 1))
    (hφv : φ v = 1) (uF uX uE uY : List Sg)
    (hF : ∀ x ∈ X.L (n + 1), X.ModelWordOperator (n + 1) uF x = φ x • v)
    (E : X.L (n + 1) →ₗ[PowerQuotientRing W p (n + 1)] X.L (n + 1)) (hEE : E * E = E)
    (bE : Module.Basis (Fin 2) (PowerQuotientRing W p (n + 1)) (LinearMap.range E))
    (hE : ∀ x : X.L (n + 1), (E x : X.A (n + 1)) = X.ModelWordOperator (n + 1) uE x)
    (hLrF : ∀ z ∈ Lr, X.ModelWordOperator 1 uF z ∈ Lr)
    (hbX : Set.BijOn (X.ModelWordOperator 1 uX) (Lr : Set (X.A 1)) Lr)
    (hbE : Set.BijOn (X.ModelWordOperator 1 uE) (Lr : Set (X.A 1)) Lr)
    (hbY : Set.BijOn (X.ModelWordOperator 1 uY) (Lr : Set (X.A 1)) Lr)
    (hy : ∃ y ∈ Lr, X.ModelWordOperator 1 uF y ≠ 0)
    (hlift : ∀ z ∈ Lr, ∃ x ∈ X.L (n + 1), down X n x = z)
    (t : PowerQuotientRing W p (n + 1))
    (hblk : ∀ x ∈ X.L (n + 1), X.ModelWordOperator (n + 1) (uF ++ uX ++ uE ++ uY ++ uF) x = t • X.ModelWordOperator (n + 1) uF x)
    (π : PowerQuotientRing W p (n + 1)) (htπ : ∃ α, t = π * α) :
    ∃ v' : X.L (n + 1), E v' = v' ∧
      (¬ ∃ y : X.L (n + 1), v' = (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) p : PowerQuotientRing W p (n + 1)) • y) ∧
      ∀ (K : X.L (n + 1) →ₗ[PowerQuotientRing W p (n + 1)] X.L (n + 1)) (uK : List Sg),
        (∀ x : X.L (n + 1), (K x : X.A (n + 1)) = X.ModelWordOperator (n + 1) uK x) → E * K * E = K →
        (∀ (r : PowerQuotientRing W p (n + 1)) (y : X.L (n + 1)), K v' - r • v' ≠ π • y) →
        ∃ z : PowerQuotientRing W p (n + 1), (¬ ∃ β, z = π * β) ∧
          ∀ x ∈ X.L (n + 1), X.ModelWordOperator (n + 1) (uF ++ uX ++ uK ++ uY ++ uF) x = z • X.ModelWordOperator (n + 1) uF x := by
  classical
  have hFv : X.ModelWordOperator (n + 1) uF v = v := by rw [hF v hvL, hφv, one_smul]
  obtain ⟨y, hyLr, hy0⟩ := hy
  obtain ⟨x, hxL, hxd⟩ := hlift y hyLr
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (φ x)
  have hd1 : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) • down X n v = X.ModelWordOperator 1 uF y := by
    rw [← hxd, ← down_tw X hA, hF x hxL, ← hw, down_smul X hA]
  have hw0 : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) w : PowerQuotientRing W p 1) ≠ 0 := by
    intro h; apply hy0; rw [← hd1, h, zero_smul]
  obtain ⟨u1, hu1⟩ := hunit 1 w hw0
  have hdvLr : down X n v ∈ Lr := by
    have : down X n v = (u1⁻¹ : (PowerQuotientRing W p 1)ˣ) • X.ModelWordOperator 1 uF y := by
      rw [← hd1, ← hu1, ← Units.smul_def, inv_smul_smul]
    rw [this]; exact Lr.smul_mem _ (hLrF y hyLr)
  have hdv0 : down X n v ≠ 0 := by
    intro h; apply hy0; rw [← hd1, h, smul_zero]
  set w1 : X.L (n + 1) := ⟨X.ModelWordOperator (n + 1) uX v, tw_mem X hA _ uX v hvL⟩ with hw1
  set v' : X.L (n + 1) := E w1 with hv'
  have hEv' : E v' = v' := by
    show E (E w1) = E w1
    rw [← Module.End.mul_apply, hEE]
  have hdv' : down X n ((v' : X.L (n + 1)) : X.A (n + 1)) = X.ModelWordOperator 1 uE (X.ModelWordOperator 1 uX (down X n v)) := by
    rw [hv', hE, down_tw X hA, hw1]
    congr 1
    exact down_tw X hA uX n v
  have hinj0 : ∀ u : List Sg, Set.BijOn (X.ModelWordOperator 1 u) (Lr : Set (X.A 1)) Lr →
      ∀ z ∈ Lr, z ≠ 0 → X.ModelWordOperator 1 u z ≠ 0 := by
    intro u hb z hz hz0 h
    apply hz0
    exact hb.injOn hz Lr.zero_mem (by rw [h, map_zero])
  have hdv'0 : down X n ((v' : X.L (n + 1)) : X.A (n + 1)) ≠ 0 := by
    rw [hdv']
    exact hinj0 uE hbE _ (hbX.mapsTo hdvLr) (hinj0 uX hbX _ hdvLr hdv0)
  have hp1 : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) p : PowerQuotientRing W p 1) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]; exact Ideal.subset_span rfl
  have hprim : ¬ ∃ y : X.L (n + 1),
      v' = (Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)}) p : PowerQuotientRing W p (n + 1)) • y := by
    rintro ⟨y', hy'⟩
    apply hdv'0
    rw [hy', Submodule.coe_smul, down_smul X hA, hp1, zero_smul]
  have hdown0 : ∀ a : PowerQuotientRing W p (n + 1), ¬ IsUnit a → ∀ z : X.A (n + 1), down X n (a • z) = 0 := by
    intro a ha z
    obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [down_smul X hA]
    have : (Ideal.Quotient.mk (Ideal.span {p ^ 1}) a0 : PowerQuotientRing W p 1) = 0 := by
      by_contra h; exact ha (hunit (n + 1) a0 h)
    rw [this, zero_smul]
  set v0 : LinearMap.range E := ⟨v', ⟨w1, rfl⟩⟩ with hv0
  have hcu : IsUnit (bE.repr v0 0) ∨ IsUnit (bE.repr v0 1) := by
    by_contra hn
    push Not at hn
    apply hdv'0
    have hsum := bE.sum_repr v0
    rw [Fin.sum_univ_two] at hsum
    have h2 := congrArg (fun q : LinearMap.range E => ((q : X.L (n + 1)) : X.A (n + 1))) hsum
    simp only [Submodule.coe_add, Submodule.coe_smul] at h2
    show down X n ((v0 : X.L (n + 1)) : X.A (n + 1)) = 0
    rw [← h2, map_add, hdown0 _ hn.1, hdown0 _ hn.2, add_zero]
  set φ' : LinearMap.range E →ₗ[PowerQuotientRing W p (n + 1)] PowerQuotientRing W p (n + 1) :=
    φ ∘ₗ X.ModelWordOperator (n + 1) uY ∘ₗ (X.L (n + 1)).subtype ∘ₗ (LinearMap.range E).subtype with hφ'
  have hφ'app : ∀ q : LinearMap.range E,
      φ' q = φ (X.ModelWordOperator (n + 1) uY ((q : X.L (n + 1)) : X.A (n + 1))) := fun q => rfl
  have hφu : IsUnit (φ' (bE 0)) ∨ IsUnit (φ' (bE 1)) := by
    by_contra hn
    push Not at hn
    obtain ⟨y2, hy2, hy2e⟩ := hbY.surjOn hyLr
    obtain ⟨y1, hy1, hy1e⟩ := hbE.surjOn hy2
    obtain ⟨x1, hx1L, hx1d⟩ := hlift y1 hy1
    set q1 : LinearMap.range E := ⟨E ⟨x1, hx1L⟩, LinearMap.mem_range_self _ _⟩ with hq1
    have hsum := bE.sum_repr q1
    rw [Fin.sum_univ_two] at hsum
    have hnu : ¬ IsUnit (φ' q1) := by
      rw [← hsum, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      intro hu
      have h0 : bE.repr q1 0 * φ' (bE 0) ∈ nonunits (PowerQuotientRing W p (n + 1)) :=
        mul_mem_nonunits_right hn.1
      have h1 : bE.repr q1 1 * φ' (bE 1) ∈ nonunits (PowerQuotientRing W p (n + 1)) :=
        mul_mem_nonunits_right hn.2
      exact IsLocalRing.nonunits_add h0 h1 hu
    apply hy0
    have e1 : X.ModelWordOperator (n + 1) uF (X.ModelWordOperator (n + 1) uY ((q1 : X.L (n + 1)) : X.A (n + 1))) =
        φ' q1 • v := by
      rw [hF _ (tw_mem X hA _ uY _ (q1 : X.L (n + 1)).2)]; rfl
    have e2 := congrArg (down X n) e1
    rw [hdown0 _ hnu, down_tw X hA, down_tw X hA] at e2
    have e3 : down X n ((q1 : X.L (n + 1)) : X.A (n + 1)) = X.ModelWordOperator 1 uE y1 := by
      show down X n ((E ⟨x1, hx1L⟩ : X.L (n + 1)) : X.A (n + 1)) = _
      rw [hE, down_tw X hA, hx1d]
    rw [e3, hy1e, hy2e] at e2
    exact e2
  have htv : φ' v0 = t := by
    have e1 := hblk v hvL
    rw [hFv] at e1
    simp only [tw_append, Module.End.mul_apply] at e1
    rw [hFv] at e1
    have e2 : X.ModelWordOperator (n + 1) uE (X.ModelWordOperator (n + 1) uX v) = ((v' : X.L (n + 1)) : X.A (n + 1)) :=
      (hE w1).symm
    rw [e2, hF _ (tw_mem X hA _ uY _ v'.2)] at e1
    have e3 := congrArg φ e1
    rw [map_smul, map_smul, hφv, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e3
    rw [hφ'app]
    exact e3
  refine ⟨v', hEv', hprim, ?_⟩
  intro K uK hK hEKE hconj
  have hKv' : K v' = E (K v') := by
    conv_lhs => rw [← hEKE]
    rw [Module.End.mul_apply, Module.End.mul_apply, hEv']
  have hKw1 : K w1 = K v' := by
    conv_lhs => rw [← hEKE]
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hv', ← hKv']
  set z := φ (X.ModelWordOperator (n + 1) uY ((K v' : X.L (n + 1)) : X.A (n + 1))) with hz
  refine ⟨z, ?_, ?_⟩
  · rintro ⟨β, hβ⟩
    set w0 : LinearMap.range E := ⟨K v', ⟨K v', hKv'.symm⟩⟩ with hw0
    obtain ⟨r, y', hry⟩ := RankTwoPrimitiveCongruence.two_by_two bE φ' π v0 w0 hcu hφu
      (by obtain ⟨α, hα⟩ := htπ; exact ⟨α, by rw [htv, hα]⟩) ⟨β, by rw [hφ'app]; exact hβ⟩
    apply hconj r (y' : X.L (n + 1))
    have := congrArg (fun q : LinearMap.range E => (q : X.L (n + 1))) hry
    simpa using this
  · intro x hx
    simp only [tw_append, Module.End.mul_apply]
    rw [hF x hx, map_smul, map_smul]
    have e1 : X.ModelWordOperator (n + 1) uK (X.ModelWordOperator (n + 1) uX v) = ((K v' : X.L (n + 1)) : X.A (n + 1)) := by
      rw [← hKw1, hK]
    rw [e1, map_smul, map_smul, hF _ (tw_mem X hA _ uY _ (K v').2), ← hz, smul_smul, smul_smul, mul_comm]

end BlockMu
end G
end PadicSections
