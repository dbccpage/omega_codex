import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.UniformiserChange

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K}

theorem galois_action_root_constant_ratio (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) {T : K ≃+* K} {σ : padicAbsGaloisGroup p}
    (hT : preservesValuationOver p O T σ) {ε : ℕ → Qb p} (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {m : ℕ} {r r' : K} {ρ : Qb p}
    (hr0 : r ≠ 0) (hr0' : r' ≠ 0) (hρ0 : ρ ≠ 0) {x x' a : ℤ_[p]}
    (hx : congruentToConstant O (T r / r) (ε m ^ (PadicInt.toZModPow m x).val))
    (hx' : congruentToConstant O (T r' / r') (ε m ^ (PadicInt.toZModPow m x').val))
    (ha : congruentToConstant O (r' / (r * algebraMap (Qb p) K ρ)) (ε m ^ (PadicInt.toZModPow m a).val)) :
    σ ρ = ε m ^ (PadicInt.toZModPow m (x' - x - (((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) - 1) * a)).val * ρ := by
  have hp : p.Prime := Fact.out
  have hζ : ε m ^ (p ^ m) = 1 := (hε m).1.pow_eq_one
  have hε0 : ε m ≠ 0 := (hε m).1.ne_zero (pow_ne_zero _ hp.ne_zero)
  have hσ0 : σ ρ ≠ 0 := (map_ne_zero_iff σ σ.injective).2 hρ0
  have hA0 : algebraMap (Qb p) K ρ ≠ 0 := (map_ne_zero _).2 hρ0
  have hTr : T r ≠ 0 := (map_ne_zero_iff T T.injective).2 hr0
  have h1 := congruentToConstant_map₂ hT ha
  rw [map_pow, padicCyclotomicChar_bar m (ε m) hζ σ, rootOfUnity_pow_val_pow_val hζ] at h1
  have e : T (r' / (r * algebraMap (Qb p) K ρ)) =
      ((T r' / r') * (r' / (r * algebraMap (Qb p) K ρ)) * algebraMap (Qb p) K ρ) /
        ((T r / r) * algebraMap (Qb p) K (σ ρ)) := by
    rw [map_div₀, map_mul, hT.2]
    have := (map_ne_zero (algebraMap (Qb p) K)).2 hσ0
    field_simp
  rw [e] at h1
  rw [map_sub, map_sub, map_mul, map_sub, map_one]
  generalize PadicInt.toZModPow m x = X at *
  generalize PadicInt.toZModPow m x' = X' at *
  generalize PadicInt.toZModPow m a = A at *
  generalize PadicInt.toZModPow m ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) = Cc at *
  have hd0 : ε m ^ X.val * σ ρ ≠ 0 := mul_ne_zero (pow_ne_zero _ hε0) hσ0
  have h2 := congruentToConstant_div hk hd0 (congruentToConstant_mul hk (congruentToConstant_mul hk hx' ha) (eq_cst ρ)) (congruentToConstant_mul hk hx (eq_cst (σ ρ)))
  have h3 := congruentToConstant_unique hk h1 h2
  rw [eq_div_iff hd0] at h3
  have hB : ε m ^ X'.val * ε m ^ A.val = ε m ^ (X' - X - (Cc - 1) * A).val * ε m ^ (A * Cc + X).val := by
    rw [rootOfUnity_pow_val_mul hζ, rootOfUnity_pow_val_mul hζ]
    congr 2
    ring
  have h4 : ε m ^ (A * Cc).val * ε m ^ X.val = ε m ^ (A * Cc + X).val := rootOfUnity_pow_val_mul hζ _ _
  have hB0 : ε m ^ (A * Cc + X).val ≠ 0 := pow_ne_zero _ hε0
  apply mul_left_cancel₀ hB0
  calc ε m ^ (A * Cc + X).val * σ ρ = ε m ^ (A * Cc).val * ε m ^ X.val * σ ρ := by rw [h4]
    _ = ε m ^ (Cc * A).val * (ε m ^ X.val * σ ρ) := by rw [mul_comm A Cc]; ring
    _ = ε m ^ X'.val * ε m ^ A.val * ρ := h3
    _ = ε m ^ (X' - X - (Cc - 1) * A).val * ε m ^ (A * Cc + X).val * ρ := by rw [hB]
    _ = ε m ^ (A * Cc + X).val * (ε m ^ (X' - X - (Cc - 1) * A).val * ρ) := by ring

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
