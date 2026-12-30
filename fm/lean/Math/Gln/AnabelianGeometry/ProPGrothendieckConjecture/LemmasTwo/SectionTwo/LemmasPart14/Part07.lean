import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.CyclotomicClass

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open IntermediateField
theorem exists_aut_moving_root_of_one_sub_zeta {p : ℕ} [hp : Fact p.Prime] (_ : p ≠ 2) (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (fk : FiniteDimensional ℚ_[p] k) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ p) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ x ∈ k, σ x = x) ∧ (∀ (m : ℕ) (w : PadicAlgCl p), w ^ p ^ m = 1 → σ w = w) ∧ ∃ (m : ℕ) (w : PadicAlgCl p), w ^ p ^ m = 1 - ζ ∧ σ w ≠ w := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ)
  have p0 := fun n => pow_ne_zero n hp.1.ne_zero
  have a : 1 - ζ ∈ k ⊔ ℚ_[p]⟮ζ⟯ := sub_mem (one_mem _) ((le_sup_right : _ ≤ k ⊔ _) (mem_adjoin_simple_self _ ζ))
  have a0 : 1 - ζ ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.1.one_lt).symm
  obtain ⟨n, ξ, x1, τ, -, x2⟩ := AbsoluteGenusZero.exists_rootOfUnity_moved_by_inertia (k ⊔ ℚ_[p]⟮ζ⟯)
  obtain ⟨m, h⟩ := AbsoluteGenusZero.rootsMovedByInertia_holds p _ _ (p ^ n) a a0 (fun o => CurvesOverTowers.norm_p_Qb_lt_one.ne (by rw [← CurvesOverTowers.norm_one_sub_primitiveRoot_pow_totient₂ (s := 0) (by simpa using hζ), o.norm_eq_one, one_pow])) (p0 n)
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq (1 - ζ) (p0 m).bot_lt
  obtain ⟨σ, ⟨s1, -⟩, s2⟩ := h m le_rfl r e
  have r0 : r ≠ 0 := fun o => a0 (by rw [← e, o, zero_pow (p0 m)])
  choose η e1 e2 using fun g : PadicAlgCl p ≃ₐ[↥(k ⊔ ℚ_[p]⟮ζ⟯)] PadicAlgCl p => show ∃ η, η ^ p ^ m = 1 ∧ g r = η * r from ⟨g r / r, by rw [div_pow, ← map_pow, e, show g (1 - ζ) = 1 - ζ from g.commutes ⟨_, a⟩, div_self a0], (div_mul_cancel₀ _ r0).symm⟩
  refine ⟨((τ * σ)⁻¹ * (σ * τ)).restrictScalars _, fun x o => ((τ * σ)⁻¹ * (σ * τ)).commutes ⟨x, (le_sup_left : _ ≤ k ⊔ _) o⟩, fun j w o => (τ * σ).symm_apply_eq.2 ?_, m, r, e, fun o => x2 ?_⟩
  · have : NeZero (orderOf w) := ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨_, (p0 j).bot_lt, o⟩).orderOf_pos.ne'⟩
    exact ((IsPrimitiveRoot.orderOf w).autToPow_spec _ (σ * τ)).symm.trans (by rw [map_mul, mul_comm, ← map_mul, IsPrimitiveRoot.autToPow_spec])
  replace o : σ (τ r) = τ (σ r) := (τ * σ).symm_apply_eq.1 o
  rw [e2 τ, map_mul, s1 _ (e1 τ), e2 σ, map_mul, mul_left_comm, ← e2 τ, mul_left_inj' ((map_ne_zero τ).2 r0)] at o
  obtain ⟨j, -, w⟩ := (Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one (e1 σ))
  have : NeZero (orderOf (η σ)) := ⟨w ▸ p0 j⟩
  obtain ⟨i, -, rfl⟩ := (IsPrimitiveRoot.orderOf (η σ)).eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.1 <| (orderOf_dvd_of_pow_eq_one x1).trans (w ▸ pow_dvd_pow p (le_of_not_ge fun l => s2 (by
    rw [map_pow, e2, mul_pow, orderOf_dvd_iff_pow_eq_one.1 (w ▸ pow_dvd_pow p l), one_mul]))))
  rw [map_pow, ← o]
end ProPGrothendieck.MotivicMarkedExtensions.G
