import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.KummerCharacters
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteInteger

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterEquivariance

open RootActionExponent PulledBackKummerCharacters

theorem modPow {A : Type} [Field A] {x : A} {N a b : ℕ} (hx : x ^ N = 1) (hab : a ≡ b [MOD N]) :
    x ^ a = x ^ b := by
  rw [pow_eq_pow_mod_of_pow_eq_one₇ hx a, hab, ← pow_eq_pow_mod_of_pow_eq_one₇ hx b]

theorem ordPos {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (c : ℕ) :
    0 < orderOf (p : ZMod (l ^ c)) ∧ p ^ orderOf (p : ZMod (l ^ c)) ≡ 1 [MOD l ^ c] := by
  have hcop : Nat.Coprime p (l ^ c) :=
    Nat.Coprime.pow_right c ((Nat.coprime_primes hp hl).2 hpl)
  have ht : (p : ZMod (l ^ c)) ^ Nat.totient (l ^ c) = 1 := by
    have := Nat.ModEq.pow_totient hcop
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 this
    push_cast at h2; exact h2
  have hpos : 0 < orderOf (p : ZMod (l ^ c)) :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨_, Nat.totient_pos.2 (pow_pos hl.pos c), ht⟩)
  refine ⟨hpos, ?_⟩
  have h3 : ((p ^ orderOf (p : ZMod (l ^ c)) : ℕ) : ZMod (l ^ c)) = ((1 : ℕ) : ZMod (l ^ c)) := by
    push_cast; exact pow_orderOf_eq_one _
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h3

theorem samePow {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {K' : Type} [Field K']
    [CharP (HE.Cl K') p] {th : HE.GK K' →* HE.GK (RatFunc (ZMod p))} {a : ProfiniteInteger}
    (hin : IsGaloisHomToRatFuncDatum p l K' th a) {c : ℕ} (hc : 1 ≤ c) {z : HE.Cl (RatFunc (ZMod p))}
    {x : HE.Cl K'} (hz : z ^ (l ^ c) = 1) (hx : x ^ (l ^ c) = 1) (s : HE.GK K') :
    ∃ P : ℕ, th s z = z ^ P ∧ s x = x ^ P := by
  haveI : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  obtain ⟨dg, hdg, -⟩ := constantDegreeExists_holds p (RatFunc (ZMod p))
  obtain ⟨hpos, hmod⟩ := ordPos (Fact.out : p.Prime) hl hpl c
  let n : ℕ+ := ⟨orderOf (p : ZMod (l ^ c)), hpos⟩
  have he : ActsOnConstantsWithDegree p (th s) (dg (th s)) := hdg (th s)
  have hae : ActsOnConstantsWithDegree p s (ProfiniteInteger.mul a (dg (th s))) := hin.deg s _ he
  have heq := hin.degree_modEq s _ _ he hae c hc n rfl
  have hzn : z ^ (p ^ (n : ℕ)) = z := by
    show z ^ (p ^ orderOf (p : ZMod (l ^ c))) = z; rw [modPow hz hmod, pow_one]
  have hxn : x ^ (p ^ (n : ℕ)) = x := by
    show x ^ (p ^ orderOf (p : ZMod (l ^ c))) = x; rw [modPow hx hmod, pow_one]
  refine ⟨p ^ ((dg (th s)).1 n).val, he n z ⟨n, n.pos, hzn⟩ hzn, ?_⟩
  rw [hae n x ⟨n, n.pos, hxn⟩ hxn, heq]

theorem xi_conj {p l : ℕ} [Fact p.Prime] {K' : Type} [Field K']
    {th : HE.GK K' →* HE.GK (RatFunc (ZMod p))} {ζ ww : ℕ → HE.Cl (RatFunc (ZMod p))}
    {ξ : ℕ → HE.Cl K'} {h : HE.Cl (RatFunc (ZMod p))} (hl : 0 < l)
    (hζ : ∀ c, IsPrimitiveRoot (ζ c) (l ^ c)) (hξ : ∀ c, IsPrimitiveRoot (ξ c) (l ^ c))
    (h0 : h ≠ 0) (hw : ∀ c, ww c ^ (l ^ c) = h) {s g : HE.GK K'} (hs : th s h = h)
    (hg : th g h = h) (c : ℕ) (hgz : th g (ζ c) = ζ c) {P : ℕ} (hP1 : th s (ζ c) = ζ c ^ P)
    (hP2 : s (ξ c) = ξ c ^ P) :
    KummerCharacter₅ th ζ ww ξ c (s * g * s⁻¹) = s (KummerCharacter₅ th ζ ww ξ c g) := by
  have hsi : th s⁻¹ h = h := by
    calc th s⁻¹ h = th s⁻¹ (th s h) := by rw [hs]
      _ = h := by rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  have hconj : th (s * g * s⁻¹) h = h := by
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hsi, hg, hs]
  have hv : (th s⁻¹ (ww c)) ^ (l ^ c) = h := by rw [← map_pow, hw, hsi]
  obtain ⟨j, hj⟩ := rootRel (pow_pos hl c) (hζ c) h0 (hw c) hv
  have e1 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hg c
  have hgv : th g (th s⁻¹ (ww c)) = ζ c ^ kk th ζ ww c g * th s⁻¹ (ww c) := by
    rw [← hj]; exact actAll (σ := th g) hgz e1.symm j
  have hsv : th s (th s⁻¹ (ww c)) = ww c := by
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have e2 := primitiveRoot_pow_mul_root_eq_map hl hζ h0 hw hconj c
  have e3 : th (s * g * s⁻¹) (ww c) = ζ c ^ (P * kk th ζ ww c g) * ww c := by
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hgv, map_mul, map_pow, hP1, hsv,
      pow_mul]
  have e4 := mul_right_cancel₀ (root_ne_zero_of_pow_eq hl h0 hw c) (e2.trans e3)
  unfold KummerCharacter₅
  rw [map_pow, hP2, ← pow_mul]
  exact (tr2 (pow_pos hl c) (hζ c) (hξ c) _ _).1 e4

end KummerCharacterEquivariance
end G
end PadicSections
