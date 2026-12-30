import Gln.AbelianVarieties.EllipticCurves.IsogenyPointCount
import Gln.AbelianVarieties.EllipticCurves.SingularCubicTorsion
import Gln.AbelianVarieties.EllipticCurves.TorsionPoints

namespace Map
open WeierstrassCurve Polynomial Function
open scoped Classical
variable {k : Type*} [Field k]

theorem card_torsion_cubic [IsAlgClosed k] (W : WeierstrassCurve k) {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) :
    Nat.card {P : W.toAffine.Point // ℓ • P = 0} =
      ℓ ^ (if W.Δ = 0 then if W.c₄ = 0 then 0 else 1 else 2) ∧
      Surjective fun P : W.toAffine.Point => ℓ • P := by
  by_cases hΔ : W.Δ = 0
  · simpa [hΔ] using card_torsion_singular hΔ hℓ
  have : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  exact ⟨by simp [hΔ, card_torsion _ hℓ], nsmul_surjective fun h => hℓ (by simp [h])⟩

variable [Finite k]

lemma exists_prime_gt (M : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ M < ℓ ∧ (ℓ : AlgebraicClosure k) ≠ 0 := by
  obtain ⟨ℓ, hp, hℓ⟩ := Nat.exists_infinite_primes (M + ringChar k + 1)
  refine ⟨ℓ, hℓ, by omega, fun e => ?_⟩
  rw [← map_natCast (algebraMap k _), _root_.map_eq_zero, ringChar.spec,
    Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar k) hℓ] at e
  omega

theorem lpoly_eq_of_isIsogeny {W W' : WeierstrassCurve k} (h : ∃ φ, IsIsogeny W W' φ) :
    lpoly W = lpoly W' := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ℓ, hℓ, -, h0⟩ := exists_prime_gt (k := k) 0
  have := hφ.finite_ker
  have h := card_ker_eq hφ.surjective (f := nsmulAddMonoidHom ℓ) (f' := nsmulAddMonoidHom ℓ)
    (by ext; simp) (card_torsion_cubic _ h0).2
  have := Nat.pow_right_injective hℓ.two_le
    ((card_torsion_cubic _ h0).1.symm.trans (h.trans (card_torsion_cubic _ h0).1))
  have : W.Δ = 0 ↔ W'.Δ = 0 := by
    simp only [baseChange, map_Δ, _root_.map_eq_zero] at this
    grind
  simp only [lpoly, hφ.card_eq, this]

theorem lpoly_eq_one (W : WeierstrassCurve k) {M p : ℕ} (hM : M ≠ 0) (hp : p ≠ 0)
    (h : ∀ P : Pt W (AlgebraicClosure k), ∃ r, (M * p ^ r) • P = 0) : lpoly W = 1 := by
  obtain ⟨ℓ, hℓ, hM', h0⟩ := exists_prime_gt (k := k) (M + p)
  have := (card_torsion_cubic (W.baseChange _) h0).1.symm.trans <|
    Nat.card_eq_one_iff_exists.2 ⟨⟨0, smul_zero _⟩, fun T => Subtype.ext <| by
      obtain ⟨r, hr⟩ := h T
      refine AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes ?_
        (addOrderOf_dvd_of_nsmul_eq_zero T.2) (addOrderOf_dvd_of_nsmul_eq_zero hr))
      exact (Nat.coprime_of_lt_prime hM (by omega) hℓ).mul_right
        ((Nat.coprime_of_lt_prime hp (by omega) hℓ).pow_right r)⟩
  simp only [baseChange, map_Δ, map_c₄, _root_.map_eq_zero, pow_eq_one_iff, hℓ.ne_one] at this
  rw [lpoly_of_Δ_eq_zero, if_pos] <;> grind

lemma lpoly_cusp : lpoly (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve k) = 1 := by
  rw [lpoly_of_Δ_eq_zero, if_pos] <;> simp [Δ, c₄, b₂, b₄, b₆, b₈]

end Map
