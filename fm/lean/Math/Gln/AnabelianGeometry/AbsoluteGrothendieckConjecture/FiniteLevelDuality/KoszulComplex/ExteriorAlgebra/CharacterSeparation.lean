import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section

theorem sum_characters_apply_eq_ite {G K : Type*} [CommGroup G] [DecidableEq G] [Finite G] [Field K]
    [HasEnoughRootsOfUnity K (Monoid.exponent G)] [Fintype (G →* Kˣ)] (x : G) :
    ∑ χ : G →* Kˣ, ((χ x : Kˣ) : K) = if x = 1 then (Fintype.card (G →* Kˣ) : K) else 0 := by
  split_ifs with hx
  · simp [hx]
  obtain ⟨χ0, h0⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G K hx
  have hmul : ((χ0 x : Kˣ) : K) * ∑ χ : G →* Kˣ, ((χ x : Kˣ) : K) =
      ∑ χ : G →* Kˣ, ((χ x : Kˣ) : K) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft χ0) _ _ (fun χ => by simp)
  have h1 : ((χ0 x : Kˣ) : K) ≠ 1 := fun h => h0 (Units.ext h)
  by_contra hS
  exact h1 (mul_right_cancel₀ hS (hmul.trans (one_mul _).symm))

variable (p : ℕ) [Fact p.Prime]

theorem koszulGroupRing_eq_zero_of_forall_algHom {t k : ℕ} (r : KoszulGroupRing p t k)
    (h : ∀ ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p], ψ r = 0) : r = 0 := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : NeZero ((Monoid.exponent (Multiplicative (Fin t → ZMod (p ^ k))) : ℕ) : ℂ_[p]) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have : Finite (Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ) :=
    Finite.of_equiv _ (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      (Multiplicative (Fin t → ZMod (p ^ k))) ℂ_[p]).some.toEquiv.symm
  let : Fintype (Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ) := Fintype.ofFinite _
  have hS : ∀ χ : Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ,
      ∑ a : Fin t → ZMod (p ^ k), ((r.coeff a : 𝓞_ℂ_[p]) : ℂ_[p]) *
        ((χ (Multiplicative.ofAdd a) : ℂ_[p]ˣ) : ℂ_[p]) = 0 := by
    intro χ
    have := h (AddMonoidAlgebra.lift _ _ _ ((Units.coeHom ℂ_[p]).comp χ))
    rw [AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _
      (fun i => zero_smul _ (((Units.coeHom ℂ_[p]).comp χ) (Multiplicative.ofAdd i)))] at this
    simpa [Algebra.smul_def] using this
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  ext a0
  have hN : (Fintype.card (Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ((r.coeff a0 : 𝓞_ℂ_[p]) : ℂ_[p]) *
      (Fintype.card (Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ) : ℂ_[p]) = 0 := by
    have e0 : ∑ χ : Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ,
        ((χ (Multiplicative.ofAdd (-a0)) : ℂ_[p]ˣ) : ℂ_[p]) *
        ∑ a : Fin t → ZMod (p ^ k), ((r.coeff a : 𝓞_ℂ_[p]) : ℂ_[p]) *
          ((χ (Multiplicative.ofAdd a) : ℂ_[p]ˣ) : ℂ_[p]) = 0 := by
      simp [hS]
    rw [← e0]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ a : Fin t → ZMod (p ^ k),
        ∑ χ : Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ,
          ((χ (Multiplicative.ofAdd (-a0)) : ℂ_[p]ˣ) : ℂ_[p]) *
          (((r.coeff a : 𝓞_ℂ_[p]) : ℂ_[p]) * ((χ (Multiplicative.ofAdd a) : ℂ_[p]ˣ) : ℂ_[p])) =
        if a = a0 then ((r.coeff a : 𝓞_ℂ_[p]) : ℂ_[p]) *
          (Fintype.card (Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ) : ℂ_[p]) else 0 := by
      intro a
      have hs := sum_characters_apply_eq_ite (K := ℂ_[p]) (Multiplicative.ofAdd (a + -a0))
      simp only [ofAdd_eq_one, add_neg_eq_zero] at hs
      have : ∑ χ : Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ,
          ((χ (Multiplicative.ofAdd (-a0)) : ℂ_[p]ˣ) : ℂ_[p]) *
          (((r.coeff a : 𝓞_ℂ_[p]) : ℂ_[p]) * ((χ (Multiplicative.ofAdd a) : ℂ_[p]ˣ) : ℂ_[p])) =
          ((r.coeff a : 𝓞_ℂ_[p]) : ℂ_[p]) *
            ∑ χ : Multiplicative (Fin t → ZMod (p ^ k)) →* ℂ_[p]ˣ,
              ((χ (Multiplicative.ofAdd (a + -a0)) : ℂ_[p]ˣ) : ℂ_[p]) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [ofAdd_add, map_mul, Units.val_mul]
        ring
      rw [this, hs]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_ite_eq']
    simp
  have h0 : ((r.coeff a0 : 𝓞_ℂ_[p]) : ℂ_[p]) = 0 := (mul_eq_zero.1 key).resolve_right hN
  simpa using h0

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
