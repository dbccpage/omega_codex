import Mathlib

noncomputable section

namespace ArtinSoluble.Z

open Matrix MvPolynomial

variable {Δ R R' k σ : Type} [CommGroup Δ] [Fintype Δ] [CommRing R] [CommRing R'] [CommRing k] [IsDomain k] [Fintype σ]

open scoped Classical

def groupDet (a : Δ → R) : R := (of fun g h : Δ => a (g⁻¹ * h)).det

theorem map_groupDet (f : R →+* R') (a : Δ → R) : f (groupDet a) = groupDet fun g => f (a g) := f.map_det _

theorem card_le_of_injective {α : σ → Δ →* k} (h : Function.Injective α) : Fintype.card σ ≤ Fintype.card Δ := by
  simpa using ((linearIndependent_monoidHom Δ k).comp α h).fintype_card_le_finrank

theorem groupDet_eq_prod' {α : σ → Δ →* k} (h : Function.Injective α) (hc : Fintype.card Δ = Fintype.card σ) (a : Δ → k) :
    groupDet a = ∏ i, ∑ g, a g * α i g := by
  let e := Fintype.equivOfCardEq hc
  let P : Matrix Δ Δ k := of fun g i => α (e i) g
  have hP : P.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hv (_root_.funext (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom Δ k).comp _ (h.comp e.injective)) v (_root_.funext fun g => ?_)))
    simpa [P, mulVec, dotProduct, mul_comm] using congrFun h0 g
  refine mul_right_cancel₀ hP ?_
  rw [← e.prod_comp, ← det_diagonal, groupDet, ← det_mul, mul_comm _ P.det, ← det_mul]
  congr 1; ext g i
  rw [mul_diagonal, mul_apply, ← Equiv.sum_comp (Equiv.mulLeft g)]
  simp [P, Finset.mul_sum, mul_left_comm]

theorem groupDet_eq_prod (f : k →+* R) {α : σ → Δ →* k} (h : Function.Injective α) (hc : Fintype.card Δ = Fintype.card σ)
    (a : Δ → R) : groupDet a = ∏ i, ∑ g, a g * f (α i g) := by
  have := congrArg (eval₂Hom f a) (groupDet_eq_prod' (k := MvPolynomial Δ k) (α := fun i => C.toMonoidHom.comp (α i))
    (fun i j e => h (MonoidHom.ext fun g => C_injective Δ k (DFunLike.congr_fun e g))) hc X)
  rw [map_groupDet] at this
  simpa using this

variable {p n : ℕ} [Fact p.Prime]

theorem groupDet_charP [CharP k p] (h : Fintype.card Δ = p ^ n) (a : Δ → k) : groupDet a = (∑ g, a g) ^ p ^ n := by
  let r : Δ →* Matrix Δ Δ k :=
    { toFun d := of fun g h => if g * d = h then 1 else 0
      map_one' := by ext; simp [one_apply]
      map_mul' d e := by
        ext g h; simp only [mul_apply, of_apply, ite_mul, zero_mul, one_mul]; simp [mul_assoc] }
  have : CharP (MonoidAlgebra k Δ) p := charP_of_injective_algebraMap' k p
  have e : (∑ g, a g • MonoidAlgebra.of k Δ g) ^ p ^ n = (∑ g, a g) ^ p ^ n • 1 := by
    simp only [sum_pow_char_pow, Finset.sum_smul, _root_.smul_pow, ← map_pow]
    simp only [← h, pow_card_eq_one, map_one]
  have m : MonoidAlgebra.lift k _ Δ r (∑ g, a g • MonoidAlgebra.of k Δ g) = of fun g h : Δ => a (g⁻¹ * h) := by
    ext g h; simp [r, Matrix.sum_apply, ← eq_inv_mul_iff_mul_eq]
  have := congrArg (fun x => (MonoidAlgebra.lift k _ Δ r x).det) e
  simp only [map_pow, m, det_pow, _root_.map_smul, _root_.map_one, det_smul, det_one, mul_one, h] at this
  exact iterateFrobenius_inj k p n this

theorem dvd_groupDet_sub (h : Fintype.card Δ = p ^ n) (a : Δ → R) : (p : R) ∣ groupDet a - (∑ g, a g) ^ p ^ n := by
  have : C (p : ℤ) ∣ groupDet (X : Δ → MvPolynomial Δ ℤ) - (∑ g, X g) ^ p ^ n := by
    rw [C_dvd_iff_zmod, map_sub, map_groupDet, groupDet_charP h]; simp
  have := map_dvd (eval₂Hom (Int.castRingHom R) a) this
  rw [map_sub, map_groupDet] at this
  simpa using this

end ArtinSoluble.Z
