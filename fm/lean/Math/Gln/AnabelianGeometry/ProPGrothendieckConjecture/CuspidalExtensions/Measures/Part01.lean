import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem measures_MZ_holds : ScaledMeasureLemma := by
  intro p _ X _ m τ u hm hτ hu hper H k φ
  have it : ∀ (r k : ℕ) (φ ψ : LocallyConstant X (ZMod (p ^ k))),
      (∀ t, ψ t = PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) * φ (τ^[r] t)) → m k φ = m k ψ := by
    intro r k
    induction r with
    | zero => intro φ ψ h; congr 1; ext t; simp [h]
    | succ r ih =>
      intro φ ψ h
      let ψ' : LocallyConstant X (ZMod (p ^ k)) := (φ.comap ⟨τ^[r], hτ.iterate r⟩).map
        fun x => PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) * x
      rw [ih φ ψ' fun _ => rfl]
      refine H k _ _ fun t => ?_
      rw [h, pow_succ' (u : ℤ_[p]), map_mul, mul_assoc]
      rfl
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨r, hr, hN⟩ := hper k φ
  have hc : 1 - (u : ℤ_[p]) ^ r ≠ 0 := by
    intro h
    refine hu (isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, Units.ext ?_⟩)
    rw [Units.val_pow_eq_pow_val]
    exact (sub_eq_zero.1 h).symm
  have hs := PadicInt.unitCoeff_spec hc
  set a := (1 - (u : ℤ_[p]) ^ r).valuation
  let φ' : LocallyConstant X (ZMod (p ^ (k + a))) := φ.map fun x => (x.val : ZMod (p ^ (k + a)))
  let θ := AddMonoidHom.mulLeft (PadicInt.toZModPow (k + a) ((u : ℤ_[p]) ^ r))
  have h3 := it r (k + a) φ' (φ'.map θ) fun t => by
    change _ * (((φ t).val : ℕ) : ZMod (p ^ (k + a))) = _ * (((φ _).val : ℕ) : ZMod (p ^ (k + a)))
    rw [hN]
  rw [hm.2 _ _ θ φ' (φ'.map θ) fun _ => rfl] at h3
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
