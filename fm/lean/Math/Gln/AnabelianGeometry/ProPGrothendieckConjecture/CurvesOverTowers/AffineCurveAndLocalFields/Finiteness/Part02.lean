import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part01
import Gln.ForMathlib.Compatibility.MemLp

namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
variable {M : Type} [AddCommGroup M] {q : ℕ} (o : Module.End ℤ M)
noncomputable abbrev f3_r (q : ℕ) : ℤ[X] →+* (ZMod q)[X] := mapRingHom (Int.castRingHom _)
theorem polynomial_reduction_mod_surjective : Function.Surjective (f3_r q) := map_surjective _ (ZMod.ringHom_surjective _)
theorem f3_ker {f : ℤ[X]} (h : f3_r q f = 0) : ∃ w, f = w * q := by
  have : C (q : ℤ) ∣ f := (C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using congrArg (coeff · i) h)
  obtain ⟨w, e⟩ := this
  exact ⟨w, by rw [e, mul_comm]; simp⟩
theorem f3_co {f g : ℤ[X]} (h : IsCoprime (f3_r q f) (f3_r q g)) : ∃ u v w : ℤ[X], u * f + v * g = 1 - w * q := by
  obtain ⟨u, v, e⟩ := h
  obtain ⟨u, rfl⟩ := polynomial_reduction_mod_surjective u
  obtain ⟨v, rfl⟩ := polynomial_reduction_mod_surjective v
  obtain ⟨w, hw⟩ := f3_ker (q := q) (f := 1 - (u * f + v * g)) (by rw [map_sub, map_add, map_mul, map_mul, e, map_one, sub_self])
  exact ⟨u, v, w, by rw [← hw]; ring⟩
theorem f3_mul (f g : ℤ[X]) (x : M) : aeval o (f * g) x = aeval o f (aeval o g x) := by rw [map_mul]; rfl
theorem f3_q (f : ℤ[X]) (n : ℕ) {x : M} (h : n • x = 0) : aeval o (f * (n : ℤ[X])) x = 0 := by
  rw [f3_mul, map_natCast, Module.End.natCast_apply, h, map_zero]
theorem f3_z {f : ℤ[X]} {x : M} (hx : q • x = 0) (h : f3_r q f = 0) : aeval o f x = 0 := by
  obtain ⟨w, rfl⟩ := f3_ker h; exact f3_q o w q hx
noncomputable def f3_K (q : ℕ) (f : ℤ[X]) : AddSubgroup M := f2_t q M ⊓ (aeval o f).toAddMonoidHom.ker
theorem f3_m {f : ℤ[X]} {x : M} : x ∈ f3_K o q f ↔ q • x = 0 ∧ aeval o f x = 0 := Iff.rfl
theorem f3_two {f g : ℤ[X]} (h : IsCoprime (f3_r q f) (f3_r q g)) : Nat.card (f3_K o q (f * g)) = Nat.card (f3_K o q f) * Nat.card (f3_K o q g) := by
  obtain ⟨u, v, w, e⟩ := f3_co h
  rw [f2_cnt (aeval o f).toAddMonoidHom]
  have e1 : f3_K o q (f * g) ⊓ (aeval o f).toAddMonoidHom.ker = f3_K o q f := le_antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx =>
    ⟨(f3_m o).2 ⟨hx.1, by rw [mul_comm, f3_mul, ((f3_m o).1 hx).2, map_zero]⟩, hx.2⟩
  have e2 : (f3_K o q (f * g)).map (aeval o f).toAddMonoidHom = f3_K o q g := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact (f3_m o).2 ⟨by rw [← map_nsmul, ((f3_m o).1 hx).1, map_zero], (f3_mul o g f x).symm.trans (mul_comm f g ▸ ((f3_m o).1 hx).2)⟩
    · intro hy
      obtain ⟨a, b⟩ := (f3_m o).1 hy
      refine ⟨aeval o u y, (f3_m o).2 ⟨by rw [← map_nsmul, a, map_zero], by rw [← f3_mul, mul_right_comm, f3_mul, b, map_zero]⟩, ?_⟩
      have := congrArg (aeval o · y) e
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, f3_q o w q a, f3_mul o v, b, map_zero, map_one] at this
      rw [mul_comm, f3_mul] at this; simpa using this
  rw [e1, e2]
theorem card_kernel_prod_of_separable_reduction (s : Finset ℕ) (f : ℕ → ℤ[X]) (h : (f3_r q (∏ i ∈ s, f i)).Separable) : Nat.card (f3_K o q (∏ i ∈ s, f i)) = ∏ i ∈ s, Nat.card (f3_K o q (f i)) := by
  induction s using Finset.induction_on with
  | empty => 
    have : f3_K o q 1 = ⊥ := eq_bot_iff.2 fun x hx => by simpa using ((f3_m o).1 hx).2
    simp [this]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h ⊢; rw [map_mul] at h
    rw [f3_two o h.isCoprime, ih h.of_mul_right, Finset.prod_insert ha]
theorem f3_sep [Fact q.Prime] {n : ℕ} (h : ¬ q ∣ n) : (f3_r q (X ^ n - 1)).Separable := by
  simpa using X_pow_sub_one_separable_iff.2 (mt (ZMod.natCast_eq_zero_iff n q).1 h)
theorem f3_holds : F3 := by
  intro q n M _ o hq nd on
  have := Fact.mk hq
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => nd (h ▸ dvd_zero q)
  refine ⟨fun k => ?_, fun r n1 hc => ?_⟩
  · obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
    have s := f3_sep nd
    rw [hg, map_mul] at s
    obtain ⟨u, v, w, e⟩ := f3_co s.isCoprime
    obtain ⟨z, hz⟩ := one_sub_dvd_one_sub_pow (w * q) k
    refine ⟨z * v * g, fun x hx => ⟨?_, fun h => ?_⟩⟩
    · rw [mul_left_comm, ← hg, f3_mul]; simp [on]
    · have : z * v * g = 1 - w ^ k * (q ^ k : ℕ) - z * u * cyclotomic n ℤ := by rw [Nat.cast_pow, ← mul_pow, hz, ← e]; ring
      rw [this, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, f3_q o _ _ hx, f3_mul, h]; simp
  · have key d (hd : d ∣ n) : Nat.card (f3_K o q (cyclotomic d ℤ)) = q ^ (r * d.totient + if d = 1 then 1 else 0) := by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        have d0 : 0 < d := Nat.pos_of_dvd_of_pos hd n0
        have e := prod_cyclotomic_eq_X_pow_sub_one d0 ℤ
        have h1 := card_kernel_prod_of_separable_reduction o d.divisors (cyclotomic · ℤ) (e ▸ f3_sep fun h => nd (h.trans hd))
        have h2 : Nat.card (f3_K o q (X ^ d - 1)) = q ^ (r * d + 1) := by
          rw [← hc d hd]; exact Nat.card_congr (CompatibilityTheory.Equiv.setCongr (Set.ext fun x => (f3_m o).trans (by simp [sub_eq_zero])))
        have h3 : r * d + 1 = ∑ i ∈ d.divisors, (r * i.totient + if i = 1 then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.sum_totient]; simp [d0.ne']
        rw [e, h2, h3, ← Finset.prod_pow_eq_pow_sum, ← Nat.insert_self_properDivisors d0.ne', Finset.prod_insert Nat.self_notMem_properDivisors, Finset.prod_insert Nat.self_notMem_properDivisors,
          Finset.prod_congr rfl fun i hi => ih i (Nat.mem_properDivisors.1 hi).2 ((Nat.mem_properDivisors.1 hi).1.trans hd)] at h1
        exact (Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ => pow_pos hq.pos _) h1).symm
    exact (key n dvd_rfl).trans (by simp [n1.ne'])
end ProPGrothendieck.CurvesOverTowers
