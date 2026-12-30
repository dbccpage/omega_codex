import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.ActionExponent

noncomputable section

namespace PadicSections
namespace G
namespace PulledBackKummerCharacters

open RootActionExponent

variable {p l : ℕ} [Fact p.Prime] {K' : Type} [Field K']
  (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
  (ζ ww : ℕ → HE.Cl (RatFunc (ZMod p))) (ξ : ℕ → HE.Cl K')

noncomputable def kk (c : ℕ) (g : HE.GK K') : ℕ := kx (ζ c) (ww c) (th g (ww c))

noncomputable def KummerCharacter₅ (c : ℕ) (g : HE.GK K') : HE.Cl K' := ξ c ^ kk th ζ ww c g

theorem tr2 {A B : Type} [Field A] [Field B] {x : A} {y : B} {N : ℕ} (hN : 0 < N)
    (hx : IsPrimitiveRoot x N) (hy : IsPrimitiveRoot y N) (i j : ℕ) :
    x ^ i = x ^ j ↔ y ^ i = y ^ j := by
  rw [(isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hx.pow_eq_one⟩).pow_eq_pow_iff_modEq,
    (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hy.pow_eq_one⟩).pow_eq_pow_iff_modEq,
    ← hx.eq_orderOf, ← hy.eq_orderOf]

variable {th ζ ww ξ} {h : HE.Cl (RatFunc (ZMod p))}

theorem primitiveRoot_pow_mul_root_eq_map (hl : 0 < l) (hζ : ∀ c, IsPrimitiveRoot (ζ c) (l ^ c)) (h0 : h ≠ 0)
    (hw : ∀ c, ww c ^ (l ^ c) = h) {g : HE.GK K'} (hg : th g h = h) (c : ℕ) :
    ζ c ^ kk th ζ ww c g * ww c = th g (ww c) :=
  primitiveRoot_pow_mul_root_eq (pow_pos hl c) (hζ c) h0 (hw c) (by rw [← map_pow, hw c, hg])

theorem root_ne_zero_of_pow_eq (hl : 0 < l) (h0 : h ≠ 0) (hw : ∀ c, ww c ^ (l ^ c) = h) (c : ℕ) : ww c ≠ 0 := by
  intro e; have := hw c; rw [e, zero_pow (pow_ne_zero c hl.ne')] at this
  exact h0 this.symm

theorem xi_mul (hl : 0 < l) (hζ : ∀ c, IsPrimitiveRoot (ζ c) (l ^ c))
    (hξ : ∀ c, IsPrimitiveRoot (ξ c) (l ^ c)) (h0 : h ≠ 0) (hw : ∀ c, ww c ^ (l ^ c) = h)
    {g g' : HE.GK K'} (hg : th g h = h) (hg' : th g' h = h) (c : ℕ) (hz : th g (ζ c) = ζ c) :
    KummerCharacter₅ th ζ ww ξ c (g * g') = KummerCharacter₅ th ζ ww ξ c g * KummerCharacter₅ th ζ ww ξ c g' := by
  have hgg : th (g * g') h = h := by rw [map_mul, AlgEquiv.mul_apply, hg', hg]
  have e1 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hg c
  have e2 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hg' c
  have e3 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hgg c
  have e4 : ζ c ^ kk th ζ ww c (g * g') * ww c =
      ζ c ^ (kk th ζ ww c g + kk th ζ ww c g') * ww c := by
    rw [e3, map_mul, AlgEquiv.mul_apply, ← e2, map_mul, map_pow, hz, ← e1, pow_add]; ring
  have e5 := mul_right_cancel₀ (root_ne_zero_of_pow_eq hl h0 hw c) e4
  unfold KummerCharacter₅
  rw [← pow_add]
  exact (tr2 (pow_pos hl c) (hζ c) (hξ c) _ _).1 e5

theorem xi_pow (hξ : ∀ c, IsPrimitiveRoot (ξ c) (l ^ c)) (c : ℕ) (g : HE.GK K') :
    KummerCharacter₅ th ζ ww ξ c g ^ (l ^ c) = 1 := by
  unfold KummerCharacter₅; rw [← pow_mul, mul_comm, pow_mul, (hξ c).pow_eq_one, one_pow]

theorem Xi_succ_pow (hl : 0 < l) (hζ : ∀ c, IsPrimitiveRoot (ζ c) (l ^ c))
    (hζs : ∀ c, ζ (c + 1) ^ l = ζ c) (hξ : ∀ c, IsPrimitiveRoot (ξ c) (l ^ c))
    (hξs : ∀ c, ξ (c + 1) ^ l = ξ c) (h0 : h ≠ 0) (hw : ∀ c, ww c ^ (l ^ c) = h)
    (hws : ∀ c, ww (c + 1) ^ l = ww c) {g : HE.GK K'} (hg : th g h = h) (c : ℕ) :
    KummerCharacter₅ th ζ ww ξ (c + 1) g ^ l = KummerCharacter₅ th ζ ww ξ c g := by
  have e1 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hg c
  have e2 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hg (c + 1)
  have e4 : ζ c ^ kk th ζ ww (c + 1) g * ww c = ζ c ^ kk th ζ ww c g * ww c := by
    rw [e1, ← hws c, map_pow, ← e2, mul_pow, ← pow_mul, mul_comm _ l, pow_mul, hζs c]
  have e5 := mul_right_cancel₀ (root_ne_zero_of_pow_eq hl h0 hw c) e4
  unfold KummerCharacter₅
  rw [← pow_mul, mul_comm, pow_mul, hξs c]
  exact (tr2 (pow_pos hl c) (hζ c) (hξ c) _ _).1 e5

theorem xi_one_iff (hl : 0 < l) (hζ : ∀ c, IsPrimitiveRoot (ζ c) (l ^ c))
    (hξ : ∀ c, IsPrimitiveRoot (ξ c) (l ^ c)) (h0 : h ≠ 0) (hw : ∀ c, ww c ^ (l ^ c) = h)
    {g : HE.GK K'} (hg : th g h = h) (c : ℕ) :
    KummerCharacter₅ th ζ ww ξ c g = 1 ↔ th g (ww c) = ww c := by
  have e1 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hg c
  unfold KummerCharacter₅
  rw [← e1]
  constructor
  · intro hx
    have : ζ c ^ kk th ζ ww c g = ζ c ^ 0 :=
      (tr2 (pow_pos hl c) (hζ c) (hξ c) _ _).2 (by rw [hx, pow_zero])
    rw [this, pow_zero, one_mul]
  · intro hx
    have : ζ c ^ kk th ζ ww c g = ζ c ^ 0 := by
      rw [pow_zero]; exact mul_eq_right₀ (root_ne_zero_of_pow_eq hl h0 hw c) |>.1 hx
    have := (tr2 (pow_pos hl c) (hζ c) (hξ c) _ _).1 this
    rw [this, pow_zero]

end PulledBackKummerCharacters
end G
end PadicSections
