import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.PadicExponent

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K}

theorem congruentToConstant_exponent_unique (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) {ε : ℕ → Qb p} (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε)
    {m : ℕ} {z : K} {a b : ZMod (p ^ m)} (ha : congruentToConstant O z (ε m ^ a.val)) (hb : congruentToConstant O z (ε m ^ b.val)) : a = b :=
  primitiveRoot_pow_val_injective (hε m).1 (congruentToConstant_unique hk ha hb)

theorem congruentToConstant_padic_exponent_unique (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) {ε : ℕ → Qb p} (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε)
    {z : ℕ → K} {x y : ℤ_[p]} (hx : ∀ m : ℕ, congruentToConstant O (z m) (ε m ^ (PadicInt.toZModPow m x).val))
    (hy : ∀ m : ℕ, congruentToConstant O (z m) (ε m ^ (PadicInt.toZModPow m y).val)) : x = y :=
  PadicInt.ext_of_toZModPow.1 fun m => congruentToConstant_exponent_unique hk hε (hx m) (hy m)

theorem ratio_exponent_cocycle {T1 T2 : K ≃+* K} {σ1 : padicAbsGaloisGroup p} (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O)
    (hT1 : preservesValuationOver p O T1 σ1) {ε : ℕ → Qb p} (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {r : K} (hr : r ≠ 0) {m : ℕ}
    {x1 x2 : ℤ_[p]} (h1 : congruentToConstant O (T1 r / r) (ε m ^ (PadicInt.toZModPow m x1).val))
    (h2 : congruentToConstant O (T2 r / r) (ε m ^ (PadicInt.toZModPow m x2).val)) :
    congruentToConstant O (T1 (T2 r) / r)
      (ε m ^ (PadicInt.toZModPow m (x1 + ((padicCyclotomicChar σ1 : ℤ_[p]ˣ) : ℤ_[p]) * x2)).val) := by
  have hζ : ε m ^ (p ^ m) = 1 := (hε m).1.pow_eq_one
  have e : T1 (T2 r) / r = T1 (T2 r / r) * (T1 r / r) := by
    rw [map_div₀]
    have : T1 r ≠ 0 := (map_ne_zero_iff T1 T1.injective).2 hr
    field_simp
  rw [e]
  have h3 := congruentToConstant_map₂ hT1 h2
  rw [map_pow, padicCyclotomicChar_bar m (ε m) hζ σ1, rootOfUnity_pow_val_pow_val hζ] at h3
  have h4 := congruentToConstant_mul hk h3 h1
  rw [rootOfUnity_pow_val_mul hζ, add_comm] at h4
  rwa [map_add, map_mul]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
