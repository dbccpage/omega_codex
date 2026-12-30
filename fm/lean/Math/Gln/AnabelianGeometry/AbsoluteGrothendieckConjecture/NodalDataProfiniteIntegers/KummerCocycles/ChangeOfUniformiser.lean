import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.RatioExponents

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K} {ε : ℕ+ → Qb p}

theorem compatible_roots_pow_eq_apply_one {L : Type} [CommMonoid L] {ρ : ℕ+ → L} (hρ : ∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m) (m : ℕ+) :
    ρ m ^ (m : ℕ) = ρ 1 := by
  rw [← hρ 1 m, one_mul]

theorem chg_a (hR : constantsSurjectOnResidue p O) (hε : IsCompatiblePrimitiveRootSystem₃ ε) {s s' : K} (hs0 : s ≠ 0)
    (hs0' : s' ≠ 0) {r r' : ℕ+ → K} (hr : compatibleRootsModUnits p O s r) (hr' : compatibleRootsModUnits p O s' r') {ρ : ℕ+ → Qb p}
    (hρ : ∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m) (hρ0 : ρ 1 ≠ 0) (hss : congruentToConstant O (s' / s) (ρ 1)) :
    ∃ a : ProfiniteInt₂, ∀ m : ℕ+, congruentToConstant O (r' m / (r m * algebraMap (Qb p) K (ρ m))) (ε m ^ ex a m) := by
  have hk := hR.1
  have hρm : ∀ m, ρ m ≠ 0 := fun m h => hρ0 (by rw [← compatible_roots_pow_eq_apply_one hρ m, h, zero_pow m.pos.ne'])
  have hA : ∀ m, algebraMap (Qb p) K (ρ m) ≠ 0 := fun m => (map_ne_zero _).2 (hρm m)
  refine exists_exponent_of_compatible_units hR hε (fun m => ?_) (fun m m' => ?_)
  · obtain ⟨hr0, hr1, -⟩ := hr m
    obtain ⟨hr0', hr1', -⟩ := hr' m
    have e : (r' m / (r m * algebraMap (Qb p) K (ρ m))) ^ (m : ℕ) =
        (r' m ^ (m : ℕ) / s') / (r m ^ (m : ℕ) / s) * ((s' / s) / algebraMap (Qb p) K (ρ 1)) := by
      rw [← compatible_roots_pow_eq_apply_one hρ m, map_pow, div_pow, mul_pow]
      have := hA m
      field_simp
    rw [e]
    have h1 := congruentToConstant_mul hk (congruentToConstant_div hk one_ne_zero hr1' hr1) (congruentToConstant_div hk hρ0 hss (eq_cst (ρ 1)))
    rwa [div_one, div_self hρ0, mul_one] at h1
  · obtain ⟨hr0, -, hq⟩ := hr m
    obtain ⟨hr0', -, hq'⟩ := hr' m
    obtain ⟨hr0s, -, -⟩ := hr (m * m')
    obtain ⟨hr0s', -, -⟩ := hr' (m * m')
    have e : (r' (m * m') / (r (m * m') * algebraMap (Qb p) K (ρ (m * m')))) ^ (m' : ℕ) /
        (r' m / (r m * algebraMap (Qb p) K (ρ m))) =
        (r' (m * m') ^ (m' : ℕ) / r' m) / (r (m * m') ^ (m' : ℕ) / r m) := by
      rw [← hρ m m', map_pow, div_pow, mul_pow]
      have := hA (m * m')
      field_simp
    rw [e]
    have h1 := congruentToConstant_div hk one_ne_zero (hq' m') (hq m')
    rwa [div_one] at h1

theorem chg_T (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) {T : K ≃+* K} {σ : padicAbsGaloisGroup p} {c : ProfiniteInt₂}
    (hχ : IsChi p σ c) (hT : preservesValuationOver p O T σ) (hε : IsCompatiblePrimitiveRootSystem₃ ε) {m : ℕ+} {r r' : K} {ρ : Qb p}
    (hr0 : r ≠ 0) (hr0' : r' ≠ 0) (hρ0 : ρ ≠ 0) {x x' a : ProfiniteInt₂}
    (hx : congruentToConstant O (T r / r) (ε m ^ ex x m)) (hx' : congruentToConstant O (T r' / r') (ε m ^ ex x' m))
    (ha : congruentToConstant O (r' / (r * algebraMap (Qb p) K ρ)) (ε m ^ ex a m)) :
    σ ρ = ε m ^ ex (x' - x - (c - 1) * a) m * ρ := by
  have hσ0 : σ ρ ≠ 0 := (map_ne_zero_iff σ σ.injective).2 hρ0
  have hA0 : algebraMap (Qb p) K ρ ≠ 0 := (map_ne_zero _).2 hρ0
  have hTr : T r ≠ 0 := (map_ne_zero_iff T T.injective).2 hr0
  have h1 := congruentToConstant_map₂ hT ha
  rw [e_chi hε hχ] at h1
  have e : T (r' / (r * algebraMap (Qb p) K ρ)) =
      ((T r' / r') * (r' / (r * algebraMap (Qb p) K ρ)) * algebraMap (Qb p) K ρ) /
        ((T r / r) * algebraMap (Qb p) K (σ ρ)) := by
    rw [map_div₀, map_mul, hT.2]
    have := (map_ne_zero (algebraMap (Qb p) K)).2 hσ0
    field_simp
  rw [e] at h1
  have hd0 : ε m ^ ex x m * σ ρ ≠ 0 := mul_ne_zero (rootsOfUnity_pow_ne_zero hε m _) hσ0
  have h2 := congruentToConstant_div hk hd0 (congruentToConstant_mul hk (congruentToConstant_mul hk hx' ha) (eq_cst ρ)) (congruentToConstant_mul hk hx (eq_cst (σ ρ)))
  have h3 := congruentToConstant_unique hk h1 h2
  rw [eq_div_iff hd0, ← mul_assoc, ← rootsOfUnity_pow_exponent_add hε, ← rootsOfUnity_pow_exponent_add hε,
    show x' + a = (c * a + x) + (x' - x - (c - 1) * a) by ring, rootsOfUnity_pow_exponent_add hε m (c * a + x), mul_assoc] at h3
  exact mul_left_cancel₀ (rootsOfUnity_pow_ne_zero hε m _) h3

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
