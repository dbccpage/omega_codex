import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Characters

namespace PadicSections
namespace Y

private lemma orderOf_zmod_pos_of_coprime {n p : ℕ} [NeZero n] (h : p.Coprime n) :
    0 < orderOf (p : ZMod n) := by
  have hu : IsUnit (p : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr h
  have h0 := orderOf_pos hu.unit
  rwa [← orderOf_units, hu.unit_spec] at h0

private lemma three_le_orderOf_zmod_pow_mono {q a b p : ℕ} (hq : q.Prime) (hab : a ≤ b)
    (h : 3 ≤ orderOf (p : ZMod (q ^ a))) : 3 ≤ orderOf (p : ZMod (q ^ b)) := by
  have hdvd : q ^ a ∣ q ^ b := pow_dvd_pow q hab
  have ha : a ≠ 0 := by
    rintro rfl
    have hs : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
    have h1 : orderOf (p : ZMod (q ^ 0)) = 1 := by
      rw [orderOf_eq_one_iff]; exact Subsingleton.elim _ _
    omega
  have hfin : 0 < orderOf (p : ZMod (q ^ a)) := by omega
  have hunit : IsUnit (p : ZMod (q ^ a)) := (orderOf_pos_iff.mp hfin).isUnit
  have hcop : p.Coprime (q ^ a) := (ZMod.isUnit_iff_coprime p (q ^ a)).mp hunit
  have hpq : p.Coprime q := Nat.Coprime.coprime_dvd_right (dvd_pow_self q ha) hcop
  have : NeZero (q ^ b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hposb : 0 < orderOf (p : ZMod (q ^ b)) := orderOf_zmod_pos_of_coprime (Nat.Coprime.pow_right b hpq)
  have hmap : orderOf (p : ZMod (q ^ a)) ∣ orderOf (p : ZMod (q ^ b)) := by
    have := orderOf_map_dvd (ZMod.castHom hdvd (ZMod (q ^ a))).toMonoidHom (p : ZMod (q ^ b))
    simpa using this
  exact le_trans h (Nat.le_of_dvd hposb hmap)

theorem characterValueOrderCondition_holds : CharacterValueOrderCondition := by
  intro P Ω _ _ d q m s p κ hq hsm hm hord hp i j hj
  obtain ⟨σ, hσ⟩ := hord i
  set x := κ i σ with hx
  have hxm : x ^ (q ^ m) = 1 := hm i σ
  have hdvd : orderOf x ∣ q ^ m := orderOf_dvd_of_pow_eq_one hxm
  obtain ⟨r, hr, hxr⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  have hrs : s + 1 ≤ r := by
    by_contra hcon
    apply hσ
    have : orderOf x ∣ q ^ s := by rw [hxr]; exact pow_dvd_pow q (by omega)
    exact orderOf_dvd_iff_pow_eq_one.mp this
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hjcop : (j.val).Coprime (q ^ m) :=
    (ZMod.isUnit_iff_coprime j.val (q ^ m)).mp (by rwa [ZMod.natCast_zmod_val])
  have hcop : (orderOf x).Coprime j.val := by
    rw [hxr]; exact Nat.Coprime.coprime_dvd_left (pow_dvd_pow q hr) hjcop.symm
  refine ⟨σ, r, ?_, three_le_orderOf_zmod_pow_mono hq hrs hp⟩
  have ho : orderOf (x ^ j.val) = q ^ r := by rw [hcop.orderOf_pow, hxr]
  rw [IsPrimitiveRoot.coe_units_iff, ← ho]
  exact IsPrimitiveRoot.orderOf _

theorem orderModPrimePowerGeThree_holds : OrderModPrimePowerGeThree := by
  intro p q hq hp hqp
  refine ⟨p ^ 2, fun k hk => ?_⟩
  have hqk : p ^ 2 < q ^ k :=
    lt_of_lt_of_le (Nat.lt_pow_self hq.one_lt) (Nat.pow_le_pow_right hq.pos hk)
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hpq : p.Coprime q :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqp)
  have hpos : 0 < orderOf (p : ZMod (q ^ k)) := orderOf_zmod_pos_of_coprime (Nat.Coprime.pow_right k hpq)
  by_contra hlt
  push Not at hlt
  have hdvd2 : orderOf (p : ZMod (q ^ k)) ∣ 2 := by
    have hc : orderOf (p : ZMod (q ^ k)) = 1 ∨ orderOf (p : ZMod (q ^ k)) = 2 := by omega
    rcases hc with hc | hc <;> simp [hc]
  have h2 : ((p ^ 2 : ℕ) : ZMod (q ^ k)) = ((1 : ℕ) : ZMod (q ^ k)) := by
    push_cast; exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
  have h4 : 4 ≤ p ^ 2 := by nlinarith
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hqk, Nat.mod_eq_of_lt (by omega)] at h2
  omega

end Y
end PadicSections
