import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part04

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
variable {p : ℕ} [Fact p.Prime]

private def scaleTwistTestFunction {j k : ℕ} (c : ZMod (p ^ k)) (v : ℤ_[p]) (φ : LC p j k) : LC p j k :=
  ⟨fun t => c * φ (fun i => v * t i), (φ.isLocallyConstant.comp_continuous (f := fun (t : Fin j → ℤ_[p]) i => v * t i) (by fun_prop)).comp (c * ·)⟩

theorem scaling_invariant_measures : ScalingInvariantMeasures := by
  intro p _ j e m u hm hu H k φ h0
  have it : ∀ (r k : ℕ) (φ ψ : LC p j k), φ 0 = 0 →
      (∀ t, ψ t = PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) ^ e * φ (fun i => (u : ℤ_[p]) ^ r * t i)) → m k φ = m k ψ := by
    intro r
    induction r with
    | zero => intro k φ ψ _ h; congr 1; ext t; simp [h]
    | succ r ih =>
      intro k φ ψ h0 h
      let χ := scaleTwistTestFunction (PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) ^ e) ((u : ℤ_[p]) ^ r) φ
      have hχ : ∀ t, χ t = PadicInt.toZModPow k ((u : ℤ_[p]) ^ r) ^ e * φ (fun i => (u : ℤ_[p]) ^ r * t i) := fun _ => rfl
      rw [ih k φ χ h0 hχ]
      refine H k χ ψ ?_ fun t => ?_
      · rw [hχ]
        have : (fun i => (u : ℤ_[p]) ^ r * (0 : Fin j → ℤ_[p]) i) = 0 := by funext i; simp
        rw [this, h0, mul_zero]
      · rw [h, hχ]
        simp only [pow_succ, map_mul, mul_pow, mul_assoc]
        ring
  obtain ⟨n, Φ, hc, hl, hΦ⟩ := measure_cocycle_lemma_four p j k (e + 1) φ h0
  obtain ⟨r, hr, hur⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_finite (Units.map (PadicInt.toZModPow (p := p) n).toMonoidHom u))
  have hv : PadicInt.toZModPow n ((u ^ r : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    simpa using congrArg Units.val hur
  have hΦ' := hΦ _ hv
  simp only [Units.val_pow_eq_pow_val] at hΦ'
  have hne : ∀ s, 0 < s → (u : ℤ_[p]) ^ s - 1 ≠ 0 := fun s hs h =>
    hu (isOfFinOrder_iff_pow_eq_one.2 ⟨s, hs, Units.ext (by simpa [sub_eq_zero] using h)⟩)
  have hΦ0 : Φ 0 = 0 := by
    have h1 := hΦ' 0
    have : (fun i => (u : ℤ_[p]) ^ r * (0 : Fin j → ℤ_[p]) i) = 0 := by funext i; simp
    rw [this, ← pow_mul] at h1
    have h2 : ((u : ℤ_[p]) ^ (r * (e + 1)) - 1) * Φ 0 = 0 := by rw [sub_mul, h1]; simp
    exact (mul_eq_zero.1 h2).resolve_left (hne _ (by positivity))
  set v := (u : ℤ_[p]) ^ r with hvd
  have hs := PadicInt.unitCoeff_spec (hne r hr)
  set a := (v - 1).valuation
  let φ' : LC p j (k + a) := ⟨fun t => PadicInt.toZModPow (k + a) (Φ t), (isLocallyConstant_toZModPow₉ _).comp_continuous hc⟩
  have hφ' : ∀ t, φ' t = PadicInt.toZModPow (k + a) (Φ t) := fun _ => rfl
  let ψ := scaleTwistTestFunction (PadicInt.toZModPow (k + a) v ^ e) v φ'
  have hψ : ∀ t, ψ t = PadicInt.toZModPow (k + a) v ^ e * φ' (fun i => v * t i) := fun _ => rfl
  have e1 := it r _ φ' ψ (by rw [hφ', hΦ0, map_zero]) hψ
  have e2 := hm.2 _ _ (AddMonoidHom.mulLeft (PadicInt.toZModPow (k + a) v)) ψ φ' fun t => by
    rw [AddMonoidHom.coe_mulLeft, hψ, hφ', hφ', ← hΦ' t]
    simp only [map_mul, map_pow]
    ring
  have e3 := hm.2 _ _ (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k a)) (ZMod (p ^ k))).toAddMonoidHom φ' φ fun t => by
    simp [hφ', PadicInt.cast_toZModPow _ _ (Nat.le_add_right k a), hl]
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (k + a)) (m _ φ')
  rw [← e1, AddMonoidHom.coe_mulLeft, ← hz] at e2
  have e4 : (v - 1) * z ∈ RingHom.ker (PadicInt.toZModPow (p := p) (k + a)) := by
    rw [RingHom.mem_ker, sub_mul, map_sub, map_mul, one_mul]
    exact sub_eq_zero.2 e2.symm
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, hs, mul_assoc, Units.dvd_mul_left, add_comm, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)), ← Ideal.mem_span_singleton,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker] at e4
  rw [e3, ← hz]
  simp [PadicInt.cast_toZModPow _ _ (Nat.le_add_right k a), e4]
end ProPGrothendieck.MeasureValuedCocycles
