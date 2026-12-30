import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.Coinvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RankDivisibility.ConcaveSequence
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Basic

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open Submodule Module

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  {G : Type} [Group G]

theorem frobenius_end_sub_one_pow_prime_pow (s : Module.End (ZMod p) V) (j : ℕ) : (s - 1) ^ p ^ j = s ^ p ^ j - 1 := by
  have h : (Polynomial.X - 1 : Polynomial (ZMod p)) ^ p ^ j = Polynomial.X ^ p ^ j - 1 ^ p ^ j :=
    sub_pow_char_pow _ _ _
  have h2 := congrArg (Polynomial.aeval s) h
  simpa using h2

theorem pow_apply_sub_mem_range_sub_one (s : Module.End (ZMod p) V) (a : ℕ) (v : V) : (s ^ a) v - v ∈ LinearMap.range (s - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : (s ^ (a + 1)) v - v = (s - 1) ((s ^ a) v) + ((s ^ a) v - v) := by
      rw [pow_succ']
      simp
    rw [e]
    exact add_mem (LinearMap.mem_range_self _ _) ih

theorem finrank_quotient_antitone {X Y : Submodule (ZMod p) V} (h : X ≤ Y) :
    finrank (ZMod p) (V ⧸ Y) ≤ finrank (ZMod p) (V ⧸ X) := by
  have a := X.finrank_quotient_add_finrank
  have b := Y.finrank_quotient_add_finrank
  have c := finrank_mono h
  omega

theorem mul_finrank_quotient_sup_range_le_pow_prime (T : Module.End (ZMod p) V) (A : Submodule (ZMod p) V) (hA : A.map T ≤ A)
    (h : p * finrank (ZMod p) (V ⧸ (A ⊔ LinearMap.range (T ^ p))) ≤
      finrank (ZMod p) (V ⧸ (A ⊔ LinearMap.range (T ^ p ^ 2)))) :
    p * finrank (ZMod p) (V ⧸ (A ⊔ LinearMap.range T)) ≤ finrank (ZMod p) (V ⧸ (A ⊔ LinearMap.range (T ^ p))) := by
  have hr : ∀ i : ℕ, LinearMap.range (T ^ (i + 1)) = (LinearMap.range (T ^ i)).map T := fun i => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
  have hm : ∀ i : ℕ, A ⊔ LinearMap.range (T ^ (i + 1)) ≤ A ⊔ LinearMap.range (T ^ i) := fun i => by
    refine sup_le_sup_left ?_ A
    rw [pow_succ, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  have key := mul_first_le_of_concave_seq (fun i : ℕ => (finrank (ZMod p) (V ⧸ (A ⊔ LinearMap.range (T ^ i))) : ℤ)) ?_ ?_ p
    (Fact.out : p.Prime).two_le (by exact_mod_cast h)
  · rw [pow_one] at key
    exact_mod_cast key
  · have e : A ⊔ LinearMap.range (T ^ 0) = ⊤ := by
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, sup_top_eq]
    have a := (A ⊔ LinearMap.range (T ^ 0)).finrank_quotient_add_finrank
    have b : finrank (ZMod p) (A ⊔ LinearMap.range (T ^ 0) : Submodule (ZMod p) V) = finrank (ZMod p) V := by
      rw [e, finrank_top]
    have c : finrank (ZMod p) (V ⧸ (A ⊔ LinearMap.range (T ^ 0))) = 0 := by omega
    exact_mod_cast c
  · intro i
    refine finrank_quotient_sub_le_of_filtration T _ _ _ (hm i) (hm (i + 1)) ?_ ?_
    · rw [Submodule.map_sup, ← hr]
      exact sup_le_sup_right hA _
    · refine sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right ?_)
      rw [hr]
      exact map_mono le_sup_right

theorem relIndex_mul_finrank_coinvariants_le_step (ρ : G →* Module.End (ZMod p) V) (Z B B' : Subgroup G) {e : ℕ}
    (he : ∀ g : G, ρ (g ^ p ^ e) = 1) (hZ : ∀ z ∈ Z, ρ z = 1) (hi : Z.index ≠ 0) (hZB : Z ≤ B)
    (lam : B →* Multiplicative (ZMod (p ^ 2))) (hs : Function.Surjective lam)
    (hk : ∀ y : B, (y : G) ∈ Z → lam y = 1) (hB : B' ≤ B)
    (h : ∀ y : B, (y : G) ∈ B' ↔ (p : ZMod (p ^ 2)) ∣ (lam y).toAdd)
    (hn : Z.relIndex B' * finrank (ZMod p) (V ⧸ coinvariantsKer ρ B') ≤ finrank (ZMod p) V) :
    Z.relIndex B * finrank (ZMod p) (V ⧸ coinvariantsKer ρ B) ≤ finrank (ZMod p) V := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  obtain ⟨t, ht⟩ := hs (Multiplicative.ofAdd 1)
  set B2 := lam.ker.map B.subtype with hB2
  have m2 : ∀ y : B, lam y = 1 → (y : G) ∈ B2 := fun y hy => ⟨y, hy, rfl⟩
  have hZ2 : Z ≤ B2 := fun z hz => m2 ⟨z, hZB hz⟩ (hk _ hz)
  have h2B' : B2 ≤ B' := by
    rintro _ ⟨y, hy, rfl⟩
    refine (h y).2 ?_
    rw [show lam y = 1 from hy]
    exact dvd_zero _
  have i1 := relIndex_eq_prime_of_surjective_zmod_sq lam hs h
  have i2 : B2.relIndex B = p ^ 2 := relIndex_ker_eq_sq_of_surjective_zmod_sq lam hs
  have i3 : B2.relIndex B' = p := by
    have := Subgroup.relIndex_mul_relIndex B2 B' B h2B' hB
    rw [i1, i2, pow_two] at this
    exact Nat.eq_of_mul_eq_mul_right hp this
  have i4 := Subgroup.relIndex_mul_relIndex Z B2 B' hZ2 h2B'
  have i5 := Subgroup.relIndex_mul_relIndex Z B' B (hZ2.trans h2B') hB
  have i6 : Z.relIndex B2 ≠ 0 := fun h0 => hi (by rw [← Subgroup.relIndex_mul_index hZ2, h0, zero_mul])
  have hlp : ∀ n : ℕ, lam (t ^ n) = Multiplicative.ofAdd (n : ZMod (p ^ 2)) := fun n => by
    rw [map_pow, ht, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hA : (coinvariantsKer ρ B2).map (ρ t - 1) ≤ coinvariantsKer ρ B2 := by
    rw [coinvariantsKer, map_span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, v, rfl⟩
    have m : ((t * b * t⁻¹ : B) : G) ∈ B2 := m2 _ (by rw [map_mul, map_mul, show lam b = 1 from hb]; simp)
    have e1 : (ρ t - 1) (ρ (B.subtype b) v - v) =
        (ρ ((t * b * t⁻¹ : B) : G) (ρ t v) - ρ t v) - (ρ (B.subtype b) v - v) := by
      rw [← Module.End.mul_apply (ρ ((t * b * t⁻¹ : B) : G)), ← map_mul]
      simp
    rw [e1]
    exact sub_mem (sub_mem_coinvariantsKer ρ m _) (sub_mem_coinvariantsKer ρ (m2 b hb) _)
  have u1 : coinvariantsKer ρ B2 ⊔ LinearMap.range (ρ t - 1) ≤ coinvariantsKer ρ B := by
    refine sup_le (coinvariantsKer_le ρ fun y hy v => sub_mem_coinvariantsKer ρ (hB (h2B' hy)) v) ?_
    rintro _ ⟨v, rfl⟩
    exact sub_mem_coinvariantsKer ρ t.2 v
  have u2 : coinvariantsKer ρ B2 ⊔ LinearMap.range ((ρ t - 1) ^ p ^ 2) ≤ coinvariantsKer ρ B2 := by
    refine sup_le le_rfl ?_
    rintro _ ⟨v, rfl⟩
    rw [frobenius_end_sub_one_pow_prime_pow, ← map_pow]
    exact sub_mem_coinvariantsKer ρ (m2 (t ^ p ^ 2) (by rw [hlp, ZMod.natCast_self]; rfl)) v
  have u3 : coinvariantsKer ρ B' ≤ coinvariantsKer ρ B2 ⊔ LinearMap.range ((ρ t - 1) ^ p) := by
    refine coinvariantsKer_le ρ fun y hy v => ?_
    obtain ⟨c, hc⟩ := (h ⟨y, hB hy⟩).1 hy
    obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective c
    have m : (((⟨y, hB hy⟩ : B) * (t ^ (p * a))⁻¹ : B) : G) ∈ B2 := m2 _ (by
      rw [map_mul, map_inv, hlp, mul_inv_eq_one, Nat.cast_mul, ← hc]
      rfl)
    have e1 : ρ y v - v = (ρ (((⟨y, hB hy⟩ : B) * (t ^ (p * a))⁻¹ : B) : G) (((ρ t ^ p) ^ a) v) -
        ((ρ t ^ p) ^ a) v) + (((ρ t ^ p) ^ a) v - v) := by
      rw [← pow_mul, ← map_pow, ← Module.End.mul_apply (ρ _) (ρ _), ← map_mul]
      simp
    have e2 := frobenius_end_sub_one_pow_prime_pow (ρ t) 1
    rw [pow_one] at e2
    rw [e1, e2]
    exact add_mem (mem_sup_left (sub_mem_coinvariantsKer ρ m _)) (mem_sup_right (pow_apply_sub_mem_range_sub_one _ a v))
  have q1 := finrank_quotient_antitone u1
  have q2 := finrank_quotient_antitone u2
  have q3 := finrank_quotient_antitone u3
  have q4 := finrank_le_relIndex_mul_finrank_coinvariants ρ Z B2 he hZ i6
  rw [← i4, i3] at hn
  have q5 : p * finrank (ZMod p) (V ⧸ coinvariantsKer ρ B') ≤ finrank (ZMod p) (V ⧸ coinvariantsKer ρ B2) :=
    Nat.le_of_mul_le_mul_left (by rw [← mul_assoc]; exact hn.trans q4) (Nat.pos_of_ne_zero i6)
  have q6 := mul_finrank_quotient_sup_range_le_pow_prime (ρ t - 1) (coinvariantsKer ρ B2) hA (((Nat.mul_le_mul_left p q3).trans q5).trans q2)
  rw [← i5, ← i4, i3, i1, mul_assoc]
  exact (Nat.mul_le_mul_left _ (((Nat.mul_le_mul_left p q1).trans q6).trans q3)).trans hn

end AbsoluteGrothendieck.SurfaceGroupFreeCover
