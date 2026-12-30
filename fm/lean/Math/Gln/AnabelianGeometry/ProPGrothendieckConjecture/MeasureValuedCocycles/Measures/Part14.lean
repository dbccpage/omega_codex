import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

theorem padic_measure_lemma_fourteen : PadicMeasureScalingProperty := by
  intro p _ j m u hm hu H k φ
  have it : ∀ (r k : ℕ) (φ ψ : LC p (j + 1) k),
      (∀ t, ψ t = PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) ^ (j + 1) * φ (fun i => (u : ℤ_[p]) ^ r * t i)) → m k φ = m k ψ := by
    intro r k
    induction r with
    | zero => intro φ ψ h; congr 1; ext t; simp [h]
    | succ r ih =>
      intro φ ψ h
      let ψ' : LC p (j + 1) k := (φ.comap ⟨fun t i => (u : ℤ_[p]) ^ r * t i, by fun_prop⟩).map
        fun x => PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) ^ (j + 1) * x
      rw [ih φ ψ' fun _ => rfl]
      refine H k _ _ fun t => ?_
      rw [h, pow_succ' (u : ℤ_[p]), map_mul, mul_pow, mul_assoc]
      congr 2
      refine congrArg φ ?_
      funext i
      change _ = (u : ℤ_[p]) ^ r * (u * t i)
      ring
  obtain ⟨N, hN⟩ := exists_level_of_isLocallyConstant φ φ.isLocallyConstant
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨r, hr, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (Units.map (PadicInt.toZModPow (p := p) N).toMonoidHom u))
  have h2 : PadicInt.toZModPow N ((u : ℤ_[p]) ^ r) = 1 := by simpa using congrArg Units.val h1
  have hc : 1 - ((u : ℤ_[p]) ^ r) ^ (j + 1) ≠ 0 := by
    intro h
    refine hu (isOfFinOrder_iff_pow_eq_one.2 ⟨r * (j + 1), by positivity, Units.ext ?_⟩)
    rw [Units.val_pow_eq_pow_val, pow_mul]
    exact (sub_eq_zero.1 h).symm
  have hs := PadicInt.unitCoeff_spec hc
  set a := (1 - ((u : ℤ_[p]) ^ r) ^ (j + 1)).valuation
  let φ' : LC p (j + 1) (k + a) := φ.map fun x => (x.val : ZMod (p ^ (k + a)))
  let θ := AddMonoidHom.mulLeft (PadicInt.toZModPow (k + a) ((u : ℤ_[p]) ^ r) ^ (j + 1))
  have h3 := it r (k + a) φ' (φ'.map θ) fun t => by
    change _ * (((φ t).val : ℕ) : ZMod (p ^ (k + a))) = _ * (((φ _).val : ℕ) : ZMod (p ^ (k + a)))
    rw [hN (fun i => (u : ℤ_[p]) ^ r * t i) t fun i => by rw [map_mul, h2, one_mul]]
  rw [hm.2 _ _ θ φ' (φ'.map θ) fun _ => rfl] at h3
  obtain ⟨y, hy⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (k + a)) (m _ φ')
  have h4 : PadicInt.toZModPow (k + a) ((1 - ((u : ℤ_[p]) ^ r) ^ (j + 1)) * y) = 0 := by
    rw [map_mul, hy, map_sub, map_one, map_pow, sub_mul, one_mul, sub_eq_zero]
    exact h3
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, hs, pow_add, mul_right_comm,
    mul_dvd_mul_iff_right (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), Units.dvd_mul_left,
    ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at h4
  rw [hm.2 _ _ (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k a)) (ZMod (p ^ k))).toAddMonoidHom φ' φ fun t => by
    change _ = ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k a)) (ZMod (p ^ k)) (((φ t).val : ℕ) : ZMod (p ^ (k + a)))
    rw [map_natCast, ZMod.natCast_zmod_val], ← hy, ← h4]
  exact PadicInt.cast_toZModPow _ _ (Nat.le_add_right k a) y
end ProPGrothendieck.MeasureValuedCocycles
