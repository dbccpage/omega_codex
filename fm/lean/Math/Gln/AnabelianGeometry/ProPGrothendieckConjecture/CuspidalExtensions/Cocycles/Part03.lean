import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem thD3 : SurfaceGroupBasicProperties → D3 := by
  intro hK p _ g X _ _ _ S τ u q m hm hq hu H k φ h1 h2
  have it : ∀ (r k : ℕ) (φ ψ : LocallyConstant X (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, φ (q * t) = φ t) →
      (∀ t, ψ t = φ (τ^[r] t)) → m k φ = PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) * m k ψ := by
    intro r k
    induction r with
    | zero =>
      intro φ ψ _ _ h
      rw [pow_zero, map_one, one_mul]; congr 1; ext t; simp [h]
    | succ r ih =>
      intro φ ψ a1 a2 h
      let ψ' : LocallyConstant X (ZMod (p ^ k)) := φ.comap ⟨τ, τ.continuous⟩
      rw [H k φ ψ' a1 a2 fun _ => rfl, ih ψ' ψ (fun t => ?_) (fun t => ?_) (fun t => ?_), pow_succ' (u : ℤ_[p]), map_mul, mul_assoc]
      · change φ (τ (t * q)) = φ (τ t)
        rw [map_mul, hq, a1]
      · change φ (τ (q * t)) = φ (τ t)
        rw [map_mul, hq, a2]
      · rw [h, Function.iterate_succ_apply']; rfl
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨r, hr, hN⟩ := hK.2.2.2.2.2.2 p (g + 2) 0 X S τ _ φ φ.isLocallyConstant
  have hc : 1 - (u : ℤ_[p]) ^ r ≠ 0 := by
    intro h
    refine hu (isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, Units.ext ?_⟩)
    rw [Units.val_pow_eq_pow_val]
    exact (sub_eq_zero.1 h).symm
  have hs := PadicInt.unitCoeff_spec hc
  set a := (1 - (u : ℤ_[p]) ^ r).valuation
  let φ' : LocallyConstant X (ZMod (p ^ (k + a))) := φ.map fun x => (x.val : ZMod (p ^ (k + a)))
  have h3 := it r (k + a) φ' φ' (fun t => congrArg (fun x : ZMod (p ^ k) => (x.val : ZMod (p ^ (k + a)))) (h1 t))
    (fun t => congrArg (fun x : ZMod (p ^ k) => (x.val : ZMod (p ^ (k + a)))) (h2 t))
    fun t => congrArg (fun x : ZMod (p ^ k) => (x.val : ZMod (p ^ (k + a)))) (hN t).symm
  obtain ⟨y, hy⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (k + a)) (m _ φ')
  have h4 : PadicInt.toZModPow (k + a) ((1 - (u : ℤ_[p]) ^ r) * y) = 0 := by
    rw [map_mul, hy, map_sub, map_one, sub_mul, one_mul, sub_eq_zero]
    exact h3
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, hs, pow_add, mul_right_comm,
    mul_dvd_mul_iff_right (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), Units.dvd_mul_left,
    ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at h4
  rw [hm.2 _ _ (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k a)) (ZMod (p ^ k))).toAddMonoidHom φ' φ fun t => by
    change _ = ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k a)) (ZMod (p ^ k)) (((φ t).val : ℕ) : ZMod (p ^ (k + a)))
    rw [map_natCast, ZMod.natCast_zmod_val], ← hy, ← h4]
  exact PadicInt.cast_toZModPow _ _ (Nat.le_add_right k a) y
end ProPGrothendieck.CuspidalExtension
