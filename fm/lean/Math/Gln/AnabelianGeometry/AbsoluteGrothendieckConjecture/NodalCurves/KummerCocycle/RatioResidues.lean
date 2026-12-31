import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.Congruences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.PadicAdditiveMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.CyclotomicCharacter

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K}

variable (p) in
def constantsSurjectOnResidue (O : ValuationSubring K) : Prop := (∀ c : Qb p, algebraMap (Qb p) K c ∈ O) ∧
  ∀ z : K, O.valuation z = 1 → ∃ c : Qb p, c ≠ 0 ∧ congruentToConstant O z c

variable (p) in
def preservesValuationOver (O : ValuationSubring K) (T : K ≃+* K) (σ : padicAbsGaloisGroup p) : Prop :=
  (∀ z : K, z ∈ O ↔ T z ∈ O) ∧ ∀ c : Qb p, T (algebraMap (Qb p) K c) = algebraMap (Qb p) K (σ c)

omit [Fact p.Prime] [Algebra (Qb p) K] in
theorem valuation_map_lt_one_iff₄ {T : K ≃+* K} (hT : ∀ z : K, z ∈ O ↔ T z ∈ O) (w : K) :
    O.valuation (T w) < 1 ↔ O.valuation w < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, ← map_inv₀, ← hT, map_eq_zero_iff T T.injective]

theorem congruentToConstant_map₂ {T : K ≃+* K} {σ : padicAbsGaloisGroup p} (hT : preservesValuationOver p O T σ) {z : K} {c : Qb p} (h : congruentToConstant O z c) :
    congruentToConstant O (T z) (σ c) := by
  unfold congruentToConstant at *
  rw [← hT.2, ← map_sub, valuation_map_lt_one_iff₄ hT.1]
  exact h

theorem congruentToConstant_one_map {T : K ≃+* K} {σ : padicAbsGaloisGroup p} (hT : preservesValuationOver p O T σ) {z : K} (h : congruentToConstant O z (1 : Qb p)) :
    congruentToConstant O (T z) (1 : Qb p) := by
  have := congruentToConstant_map₂ hT h
  rwa [map_one] at this

theorem exists_rootOfUnity_congruent_of_residue_surj (hR : constantsSurjectOnResidue p O) {q : K} {n : ℕ} (hn : n ≠ 0) (h : congruentToConstant O (q ^ n) (1 : Qb p)) :
    ∃ c : Qb p, c ^ n = 1 ∧ congruentToConstant O q c := by
  have hv := valuation_eq_one_of_pow₂ hn (congruentToConstant_valuation_eq_one hR.1 one_ne_zero h)
  obtain ⟨c, -, hc⟩ := hR.2 q hv
  exact ⟨c, congruentToConstant_unique hR.1 (congruentToConstant_pow hR.1 hc n) h, hc⟩

omit [Algebra (Qb p) K] in
theorem primitiveRoot_pow_val_injective {m : ℕ} {ζ : Qb p} (hζ : IsPrimitiveRoot ζ (p ^ m)) {a b : ZMod (p ^ m)}
    (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

omit [Algebra (Qb p) K] in
theorem rootOfUnity_pow_val_mul {m : ℕ} {ζ : Qb p} (hζ : ζ ^ (p ^ m) = 1) (a b : ZMod (p ^ m)) :
    ζ ^ a.val * ζ ^ b.val = ζ ^ (a + b).val := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hζ]

omit [Algebra (Qb p) K] in
theorem rootOfUnity_pow_val_pow_val {m : ℕ} {ζ : Qb p} (hζ : ζ ^ (p ^ m) = 1) (a b : ZMod (p ^ m)) :
    (ζ ^ a.val) ^ b.val = ζ ^ (a * b).val := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]

omit [Algebra (Qb p) K] in
theorem pow_eq_cast {k : ℕ} [NeZero k] {ζ : Qb p} (hζ : IsPrimitiveRoot ζ k) {a b : ℕ}
    (h : ζ ^ a = ζ ^ b) : (a : ZMod k) = b := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [pow_eq_pow_mod a hζ.pow_eq_one, pow_eq_pow_mod b hζ.pow_eq_one] at h
  exact hζ.pow_inj (Nat.mod_lt _ (NeZero.pos k)) (Nat.mod_lt _ (NeZero.pos k)) h

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
