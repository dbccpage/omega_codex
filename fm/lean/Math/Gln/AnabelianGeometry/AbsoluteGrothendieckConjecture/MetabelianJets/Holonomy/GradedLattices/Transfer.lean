import Mathlib

namespace AbsoluteGrothendieck.TM.HolonomyTower.Lat

theorem lt_avg {K U G : Type} [Field K] [CharZero K] [AddCommGroup U] [Module K U] [Group G] (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] (r : G → U →ₗ[K] U) (hr : ∀ x y u, r (x * y) u = r y (r x u))
    (hN : ∀ x ∈ N, ∀ u, r x u = u) :
    ∃ P : U →ₗ[K] U, (∀ w u, P (r w u) = P u) ∧ (∀ w u, r w (P u) = P u) ∧
      ∃ (n : ℕ) (s : Fin n → G), (n : K) ≠ 0 ∧ ∀ u, P u = ∑ j, r (s j) ((n : K)⁻¹ • u) := by
  classical
  have : Fintype (G ⧸ N) := Fintype.ofFinite _
  have ho : ∀ (w : G) u, r (QuotientGroup.mk w : G ⧸ N).out u = r w u := by
    intro w u
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N w
    rw [hn, hr, hN _ n.2]
  have h1 : ∀ (w : G) (q : G ⧸ N) u, r q.out (r w u) = r ((QuotientGroup.mk w : G ⧸ N) * q).out u := by
    intro w q u
    conv_rhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.mk_mul, ho, hr]
  have h2 : ∀ (w : G) (q : G ⧸ N) u, r w (r q.out u) = r (q * (QuotientGroup.mk w : G ⧸ N)).out u := by
    intro w q u
    conv_rhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.mk_mul, ho, hr]
  refine ⟨((Fintype.card (G ⧸ N) : K)⁻¹) • ∑ q : G ⧸ N, r q.out, fun w u => ?_, fun w u => ?_,
    Fintype.card (G ⧸ N), fun j => ((Fintype.equivFin (G ⧸ N)).symm j).out, by simp, fun u => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, h1]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk w : G ⧸ N)) fun q => r q.out u
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, h2]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk w : G ⧸ N)) fun q => r q.out u
  · rw [Equiv.sum_comp (Fintype.equivFin (G ⧸ N)).symm fun q => r q.out ((Fintype.card (G ⧸ N) : K)⁻¹ • u)]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, Finset.smul_sum]

theorem lt_ext {K G : Type} [Field K] [CharZero K] [Group G] (N : Subgroup G) [N.FiniteIndex] (φ : G → K)
    (hadd : ∀ x ∈ N, ∀ y ∈ N, φ (x * y) = φ x + φ y) (hinv : ∀ g, ∀ x ∈ N, φ (g * x * g⁻¹) = φ x)
    (hN : N.Normal) :
    ∃ ψ : G → K, (∀ x y, ψ (x * y) = ψ x + ψ y) ∧ ∀ x ∈ N, ψ x = φ x := by
  classical
  have : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hm : ∀ (g : G) (q : G ⧸ N), ((QuotientGroup.mk g : G ⧸ N) * q).out⁻¹ * g * q.out ∈ N := by
    intro g q
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  have hc : (Fintype.card (G ⧸ N) : K) ≠ 0 := by simp
  refine ⟨fun g => (Fintype.card (G ⧸ N) : K)⁻¹ * ∑ q : G ⧸ N, φ (((QuotientGroup.mk g : G ⧸ N) * q).out⁻¹ * g * q.out),
    fun x y => ?_, fun x hx => ?_⟩
  · beta_reduce
    rw [← mul_add, ← Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk y : G ⧸ N))
      fun q => φ (((QuotientGroup.mk x : G ⧸ N) * q).out⁻¹ * x * q.out), ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hadd _ (hm _ _) _ (hm _ _)]
    simp only [Equiv.coe_mulLeft, QuotientGroup.mk_mul, mul_assoc, mul_inv_cancel_left]
  · have h1 : (QuotientGroup.mk x : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff x).2 hx
    have h2 : ∀ q : G ⧸ N, φ (((QuotientGroup.mk x : G ⧸ N) * q).out⁻¹ * x * q.out) = φ x := by
      intro q
      rw [h1, one_mul, ← hinv q.out⁻¹ x hx, inv_inv]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end AbsoluteGrothendieck.TM.HolonomyTower.Lat
