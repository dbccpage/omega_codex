import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.Statements

noncomputable section

namespace PadicSections
namespace G

private lemma forall_pow_pow_mul_eq_self₂ {C : Type} [Field C] (p n : ℕ) (x : C) (hx : x ^ (p ^ n) = x) :
    ∀ k : ℕ, x ^ (p ^ (n * k)) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

private lemma exists_sub_pow_pow_eq_self {C : Type} [Field C] (p : ℕ) [Fact p.Prime] [CharP C p] (x y : C)
    (hx : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) (hy : ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y) :
    ∃ n : ℕ, 1 ≤ n ∧ (x - y) ^ (p ^ n) = x - y := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, forall_pow_pow_mul_eq_self₂ p n x hxn m, mul_comm,
    forall_pow_pow_mul_eq_self₂ p m y hym n]

theorem kummerClassesPullBack_top {p : ℕ} [Fact p.Prime] {K' : Type} [Field K'] [CharP (HE.Cl K') p]
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (h : HasLinearKummerMatch p th) :
    KummerClassesPullBack p (⊤ : Subgroup (HE.GK K')) (th.comp (⊤ : Subgroup (HE.GK K')).subtype) := by
  obtain ⟨j, b, hat, hy⟩ := h
  have h0 : (0 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, by simp [(Fact.out : p.Prime).pos.ne']⟩
  obtain ⟨hbij, hring, -, -⟩ := hat 0 h0
  refine ⟨j, b 0 + j 0, hbij, hring, ?_, ?_⟩
  · intro hk
    obtain ⟨-, -, hb0, -⟩ := hat 0 h0
    apply hb0
    have := exists_sub_pow_pow_eq_self p (b 0 + j 0) (j 0) hk (hbij.mapsTo h0)
    simpa [HE.kSet] using this
  · intro g hg
    have hg' : (g : HE.GK K') ∈ HE.barPart (K := K') p ⊤ := hg
    refine ⟨?_, ?_⟩
    · obtain ⟨-, -, -, hfix⟩ := hat 0 h0
      rw [map_add, (hfix g hg').1, hg'.2 _ (hbij.mapsTo h0)]
    · intro c hc n hn hpn w w' hw hw'
      obtain ⟨-, -, -, hfix⟩ := hat c hc
      have hbc : w' ^ n = b c := by
        rw [hw', hy 0 h0 c hc]; ring
      exact (hfix g hg').2 n hn hpn w w' hw hbc

theorem uniformKummerMatch_of_constantMapsAgree (h7a : KummerMatchAtEachConstant) (h7b : ConstantMapsAgree) : UniformKummerMatch := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha
  exact h7b hC hN hH h0 p l hl hpl F K' hK th a hin ha (h7a hC hN hH h0 p l hl hpl F K' hK th a hin ha)

theorem kummerMatchLinearForm_of_kummerMatchScaling (h8a : KummerMatchScaling) : KummerMatchLinearForm := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha h7
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  exact kummerClassesPullBack_top th (h8a hC hN hH h0 p l hl hpl F K' hK th a hin ha h7)

theorem linear_kummer_match_of_scaling (h7a : KummerMatchAtEachConstant) (h7b : ConstantMapsAgree)
    (h8a : KummerMatchScaling) : KummerPullBackOfExponentOne :=
  linear_kummer_match_of_uniform (uniformKummerMatch_of_constantMapsAgree h7a h7b) (kummerMatchLinearForm_of_kummerMatchScaling h8a)

end G
end PadicSections
