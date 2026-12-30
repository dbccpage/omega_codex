import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem thD6 : D6 := by
  intro p _ c u s hm hlc hco hma hei
  have hp : p.Prime := Fact.out
  have it : ∀ (r k : ℕ) (φ ψ : LocallyConstant ℤ_[p] (ZMod (p ^ k))), φ ((u : ℤ_[p]) ^ r) = φ 0 →
      (∀ t, ψ t = φ ((u : ℤ_[p]) ^ r * t)) → c ((u : ℤ_[p]) ^ r) k φ = PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) * c 1 k ψ := by
    intro r k
    induction r with
    | zero =>
      intro φ ψ _ h
      rw [pow_zero, map_one, one_mul]; congr 1; ext t; simp [h]
    | succ r ih =>
      intro φ ψ a h
      let ψ' : LocallyConstant ℤ_[p] (ZMod (p ^ k)) := φ.comap ⟨fun t => (u : ℤ_[p]) * t, by fun_prop⟩
      rw [pow_succ' (u : ℤ_[p])] at a h ⊢
      rw [hei _ k φ ψ' fun _ => rfl, a, sub_self, mul_zero, add_zero, ih ψ' ψ ?_ (fun t => ?_), map_mul, mul_assoc]
      · change φ (_ * _) = φ (_ * _)
        rw [a, mul_zero]
      · rw [h, mul_assoc]; rfl
  have c0 : ∀ k φ, c 0 k φ = 0 := fun k φ => by
    have := hco 0 0 k φ φ fun t => by rw [zero_add]
    rw [add_zero] at this
    exact left_eq_add.1 this
  have cn : ∀ (n k : ℕ) (φ ψ : LocallyConstant ℤ_[p] (ZMod (p ^ k))), (∀ t, ψ t = ∑ j ∈ Finset.range n, φ (j + t)) →
      c n k φ = c 1 k ψ := by
    intro n k φ
    induction n with
    | zero =>
      intro ψ h
      rw [Nat.cast_zero, c0, ← hma k 0]; congr 1; ext t; simp [h]
    | succ n ih =>
      intro ψ h
      let ψ' : LocallyConstant ℤ_[p] (ZMod (p ^ k)) := φ.comap ⟨fun t => (n : ℤ_[p]) + t, by fun_prop⟩
      rw [Nat.cast_succ, hco _ _ k φ ψ' fun _ => rfl, ih (ψ - ψ') fun t => ?_, ← (hm 1).1, sub_add_cancel]
      change ψ t - φ (n + t) = _
      rw [h, Finset.sum_range_succ, add_sub_cancel_right]
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h4 : 2 < p ^ 2 := by nlinarith [hp.two_le]
  obtain ⟨r, hr, hv⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_finite (Units.map (PadicInt.toZModPow (p := p) 2).toMonoidHom u))
  have hv1 : PadicInt.toZModPow 2 ((u : ℤ_[p]) ^ r) = 1 := by
    rw [map_pow]; exact congrArg Units.val hv
  obtain ⟨w, hw⟩ : (p : ℤ_[p]) ^ 2 ∣ (u : ℤ_[p]) ^ r - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hv1, map_one, sub_self]
  have hz : ∀ x : ℤ_[p], PadicInt.toZModPow 2 ((p : ℤ_[p]) ^ 2 * x) = 0 := fun x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
  have n0 : (0 : ZMod (p ^ 2)) ≠ ((2 : ℕ) : ZMod (p ^ 2)) := fun h => by
    have := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt h4] at this
    omega
  have n1 : (1 : ZMod (p ^ 2)) ≠ ((2 : ℕ) : ZMod (p ^ 2)) := fun h => by
    have := congrArg ZMod.val h
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt h4] at this
    omega
  have w0 : w = 0 := by
    refine PadicInt.ext_of_toZModPow.1 fun k => ?_
    let φ : LocallyConstant ℤ_[p] (ZMod (p ^ k)) := (⟨_, isLocallyConstant_toZModPow₉ 2⟩ : LocallyConstant ℤ_[p] (ZMod (p ^ 2))).map
      fun x => if x = ((2 : ℕ) : ZMod (p ^ 2)) then 1 else 0
    have hφ : ∀ t, φ t = if PadicInt.toZModPow 2 t = ((2 : ℕ) : ZMod (p ^ 2)) then 1 else 0 := fun _ => rfl
    have per : ∀ x t, φ t = φ ((p : ℤ_[p]) ^ 2 * x + t) := fun x t => by rw [hφ, hφ, map_add, hz, zero_add]
    have e1 : c ((p : ℤ_[p]) ^ 2) k φ = 1 := by
      rw [← Nat.cast_pow, cn (p ^ 2) k φ (LocallyConstant.const _ 1) fun t => ?_, hma]
      rw [Finset.sum_eq_single (((2 : ℕ) : ZMod (p ^ 2)) - PadicInt.toZModPow 2 t).val]
      · rw [hφ, map_add, map_natCast, ZMod.natCast_zmod_val, sub_add_cancel, if_pos rfl]; rfl
      · intro j hj hne
        rw [hφ, map_add, map_natCast, if_neg]
        intro h
        apply hne
        rw [← h, add_sub_cancel_right, ZMod.val_natCast_of_lt (Finset.mem_range.1 hj)]
      · intro h
        exact absurd (Finset.mem_range.2 (ZMod.val_lt _)) h
    have e2 : (fun x : ℤ_[p] => c ((p : ℤ_[p]) ^ 2 * x) k φ) = PadicInt.toZModPow k := by
      letI : TopologicalSpace (ZMod (p ^ k)) := ⊥
      haveI : DiscreteTopology (ZMod (p ^ k)) := ⟨rfl⟩
      refine (PadicInt.denseRange_natCast (p := p)).equalizer
        ((hlc k φ).continuous.comp (f := fun x : ℤ_[p] => (p : ℤ_[p]) ^ 2 * x) (by fun_prop)) (isLocallyConstant_toZModPow₉ k).continuous ?_
      funext n
      simp only [Function.comp]
      induction n with
      | zero => rw [Nat.cast_zero, mul_zero, c0, map_zero]
      | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, hco _ _ k φ φ (per _), ih, e1, map_add, map_one]
    have e3 := it r k φ φ (by rw [hφ, hφ, hv1, map_zero, if_neg n0, if_neg n1]) fun t => by
      rw [hφ, hφ, map_mul, hv1, one_mul]
    rw [sub_eq_iff_eq_add.1 hw, hco _ _ k φ φ (per _), congrFun e2 w, map_add, map_one, add_mul, one_mul, add_left_inj,
      map_mul, map_pow, map_natCast] at e3
    have nil : IsNilpotent ((p : ZMod (p ^ k)) ^ 2 * c 1 k φ) :=
      ⟨k, by rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul, ← Nat.cast_pow p k, ZMod.natCast_self]; simp⟩
    rw [map_zero]
    refine nil.isUnit_one_sub.mul_right_eq_zero.1 ?_
    linear_combination e3
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, sub_eq_iff_eq_add.1 hw, w0, mul_zero, zero_add, Units.val_one]
end ProPGrothendieck.CuspidalExtension
