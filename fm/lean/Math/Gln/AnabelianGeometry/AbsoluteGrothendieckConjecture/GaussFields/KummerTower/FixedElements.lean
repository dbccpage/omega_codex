import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.FiniteLevelStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem continuous_isometricAutFixing {K : Subfield CC} (σ : isometricAutFixing K) : Continuous σ.1 :=
  (AddMonoidHomClass.isometry_of_norm σ.1 (fun a => isometricAutFixing_norm σ a)).continuous

theorem isometricAut_fix_closure_subfield {K : Subfield CC} (σ : isometricAutFixing K) (T : Set CC)
    (hT : ∀ a ∈ T, σ.1 a = a) : ∀ a ∈ closure (Subfield.closure T : Set CC), σ.1 a = a := by
  have h1 : Subfield.closure T ≤ RingHom.eqLocusField (σ.1 : CC →+* CC) (RingHom.id CC) := by
    rw [Subfield.closure_le]
    intro a ha
    exact hT a ha
  have hcl : IsClosed {a : CC | σ.1 a = a} := isClosed_eq (continuous_isometricAutFixing σ) continuous_id
  intro a ha
  exact (closure_minimal (fun b hb => h1 hb) hcl) ha

theorem pow_mod_eq_of_pow_eq_one₄ {x : CC} {N : ℕ} (h : x ^ N = 1) (a : ℕ) : x ^ (a % N) = x ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a N, pow_add, pow_mul, h, one_pow, mul_one]

theorem dualGenerator_apply_root (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ) {m0 : ℕ}
    {s : Fin S.g → isometricAutFixing S.FF} (hs : isKummerDualGenerators S κ m0 s) (i j : Fin S.g) (n : ℕ) :
    (s j).1 (r i n) = ε n ^ ((if i = j then p ^ m0 else 0) % p ^ n) * r i n := by
  have hv : (PadicInt.toZModPow n (κ i (s j))).val = (if i = j then p ^ m0 else 0) % p ^ n := by
    rw [hs i j]
    split_ifs
    · rw [show ((p : ℤ_[p]) ^ m0) = ((p ^ m0 : ℕ) : ℤ_[p]) by push_cast; rfl, map_natCast,
        ZMod.val_natCast]
    · rw [map_zero, ZMod.val_zero, Nat.zero_mod]
  rw [(h.2 i).2 (s j) n, hv]

theorem dualGeneratorsFixLevelAt_thm (S : gaussFieldSetting p CC) : dualGeneratorsFixLevelAt S := by
  intro ε r κ h m0 s hs j
  have hε := h.1
  constructor
  · apply isometricAut_fix_closure_subfield (s j)
    rintro a (ha | ⟨i, rfl⟩)
    · exact isometricAutFixing_fix (s j) ha
    · rw [dualGenerator_apply_root S h hs i j m0]
      have e : ε m0 ^ ((if i = j then p ^ m0 else 0) % p ^ m0) = 1 := by
        split_ifs <;> simp
      rw [e, one_mul]
  · intro i k
    rw [dualGenerator_apply_root S h hs i j (m0 + k), pow_mod_eq_of_pow_eq_one₄ (isCompatibleRootsOfUnity_pow_eq_one hε (m0 + k))]
    split_ifs
    · congr 1
      rw [Nat.add_comm]
      exact eps_pow_add hε k m0
    · simp

theorem dualGeneratorsFixLevel_thm : dualGeneratorsFixLevel.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact dualGeneratorsFixLevelAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
