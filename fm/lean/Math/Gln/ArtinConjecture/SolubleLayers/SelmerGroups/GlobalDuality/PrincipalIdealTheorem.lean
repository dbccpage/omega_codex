import Mathlib
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem coeff_zero_of_torsion {N : ℕ} (hN : N ≠ 0) {f : (ZMod p)[X]} (h : X ^ (N + 1) ∣ (1 + X * f) ^ N - 1) :
    f.eval 0 = 0 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.out.ne_one
  have e : (1 + X * f) ^ (p ^ a * m) - 1 = X ^ p ^ a * (f * ∑ i ∈ .range m, (1 + X * f) ^ i) ^ p ^ a := by
    have := mul_geom_sum (1 + X * f) m
    rw [add_sub_cancel_left] at this
    rw [← mul_pow, ← mul_assoc, this, sub_pow_char_pow, one_pow, pow_mul']
  have := (pow_dvd_pow X (Nat.succ_le_succ (Nat.le_of_dvd hN.bot_lt (dvd_mul_right (p ^ a) m)))).trans h
  rw [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff, coeff_zero_eq_eval_zero, eval_pow] at this
  simpa [eval_finsetSum, ZMod.natCast_eq_zero_iff, hm] using eq_zero_of_pow_eq_zero this

theorem principal {L Δ : Type} [Group L] [Group Δ] [Fintype Δ] (φ : L →* Δ) (h : L → Δ → ZMod p)
    (mul : ∀ a b x, h (a * b) x = h a x + h b ((φ a)⁻¹ * x))
    (max : ∀ (C : Type) [CommGroup C] (ψ : L →* C), (∀ g, h g = 0 → ψ g = 1) → φ.ker ≤ ψ.ker) (g : L) :
    ∑ x, h g x = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : Δ → L, ∀ a x, φ (s (φ a * x)) = φ (a * s x) := by
    let r : Δ → Δ := fun x => (Quotient.mk (QuotientGroup.rightRel φ.range) x).out
    have r₁ : ∀ x, x * (r x)⁻¹ ∈ φ.range := fun x => QuotientGroup.rightRel_apply.1 (Quotient.mk_out x)
    have r₂ : ∀ a x, r (φ a * x) = r x := fun a x =>
      congrArg Quotient.out (Quotient.sound ((QuotientGroup.rightRel_apply (s := φ.range)).2 ⟨a⁻¹, by simp⟩))
    choose s hs using r₁
    exact ⟨s, by simp [hs, r₂, mul_assoc]⟩
  obtain ⟨ψ, ψ0, ψs⟩ : ∃ ψ : ℕ → L → (ZMod p)[X], ψ 0 = 1 ∧ ∀ k g, ψ (k + 1) g = 1 + X * ∑ x, C (h g x) * ψ k (s x) :=
    ⟨fun k => k.rec 1 fun _ ψ g => 1 + X * ∑ x, C (h g x) * ψ (s x), rfl, fun _ _ => rfl⟩
  have triv : ∀ k g, h g = 0 → ψ k g = 1 := by rintro (_ | k) g e <;> simp [ψ0, ψs, e]
  have one := fun k => triv k 1 (funext fun x => by simpa using mul 1 1 x)
  have conv : ∀ k g, X ^ k ∣ ψ (k + 1) g - ψ k g := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro g
      rw [ψs (k + 1) g, ψs k g, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, pow_succ']
      exact mul_dvd_mul_left _ (Finset.dvd_sum fun x _ => by rw [← mul_sub]; exact (ih _).mul_left _)
  have hom : ∀ k, (∀ a b, X ^ k ∣ ψ k (a * b) - ψ k a * ψ k b) → ∃ χ : L →* AdjoinRoot (X ^ k : (ZMod p)[X]),
      (∀ a, AdjoinRoot.mk _ (ψ k a) = χ a) ∧ ∀ {a b}, φ a = φ b → χ a = χ b := fun k m => by
    let χ : L →* AdjoinRoot (X ^ k : (ZMod p)[X]) := ⟨⟨fun a => AdjoinRoot.mk _ (ψ k a), by simp [one]⟩,
      fun a b => (AdjoinRoot.mk_eq_mk.2 (m a b)).trans (map_mul _ _ _)⟩
    exact ⟨χ, fun _ => rfl, fun e => congrArg Units.val (χ.toHomUnits.eq_iff.2
      (max _ χ.toHomUnits (fun g e => by ext; simp [χ, triv k g e]) (φ.eq_iff.1 e)))⟩
  have key : ∀ k a b, X ^ k ∣ ψ k (a * b) - ψ k a * ψ k b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      obtain ⟨χ, e, fac⟩ := hom k ih
      have : X ^ k ∣ ∑ x, C (h b ((φ a)⁻¹ * x)) * ψ k (s x) - ψ (k + 1) a * ∑ x, C (h b x) * ψ k (s x) := by
        rw [← AdjoinRoot.mk_eq_mk, map_mul, AdjoinRoot.mk_eq_mk.2 (conv k a), ← Equiv.sum_comp (Equiv.mulLeft (φ a))]
        simp [e, fac (hs _ _), Finset.mul_sum, mul_left_comm]
      rw [pow_succ']
      refine (mul_dvd_mul_left X this).trans (dvd_of_eq ?_)
      simp only [ψs, mul, map_add, add_mul, Finset.sum_add_distrib]
      ring
  obtain ⟨χ, e, fac⟩ := hom _ (key (Fintype.card Δ + 1))
  have ev : ∀ k g, (ψ k g).eval 0 = 1 := by rintro (_ | k) g <;> simp [ψ0, ψs]
  have := @fac (g ^ Fintype.card Δ) 1 (by simp)
  rw [map_pow, ← e, ← e, ← map_pow, AdjoinRoot.mk_eq_mk, one, ψs] at this
  simpa [eval_finsetSum, ev] using coeff_zero_of_torsion Fintype.card_ne_zero this

omit hp in
theorem sum_eq_zero_of_order {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M] {f : Δ → M} (t : ∀ x, p • f x = 0) {g : Δ}
    (o : p ∣ orderOf g) (inv : ∀ x, f (g * x) = f x) : ∑ x, f x = 0 := by
  classical
  obtain ⟨T, hT, -⟩ := (Subgroup.zpowers g).exists_isComplement_right 1
  have : ∀ a ∈ Subgroup.zpowers g, ∀ x, f (a * x) = f x := fun a ha x => by
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 ha
    clear ha
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ', mul_assoc, inv] using ih
  rw [← Function.Bijective.sum_comp hT, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun x _ => ?_
  obtain ⟨k, hk⟩ := o
  rw [Finset.sum_congr rfl fun a _ => this a.1 a.2 x.1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  change Nat.card (Subgroup.zpowers g) • _ = _
  rw [Nat.card_zpowers, hk, mul_nsmul, t, smul_zero]

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
