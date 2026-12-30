import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.Statements

noncomputable section

namespace PadicSections
namespace G

def HasKummerPowerMatchRatio (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (c c0 : HE.Cl (RatFunc (ZMod p))) : Prop :=
  ∃ (j' : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (N : ℕ) (f : HE.Cl K'), HE.ConstIso p j' ∧ 1 ≤ N ∧
    f ≠ 0 ∧ f ∈ IntermediateField.adjoin K' (HE.kSet (K := K') p) ∧
    ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ w : HE.Cl (RatFunc (ZMod p)), w ^ n = (HE.ratFuncVariableInClosure - c) / (HE.ratFuncVariableInClosure - c0) →
      ∀ w' : HE.Cl K', w' ^ n = f → ∀ g ∈ HE.barPart (K := K') p ⊤,
        j' (th g w / w) ^ N = g w' / w'

def DifferByFrobeniusPower (p : ℕ) [Fact p.Prime] {K' : Type} [Field K'] (j j0 : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') :
    Prop :=
  ∃ k : ℕ, (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, j x ^ (p ^ k) = j0 x) ∨
    (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, j0 x ^ (p ^ k) = j x)

def KummerPowerMatchRatio : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c0 ∈ HE.kSet (K := RatFunc (ZMod p)) p, c ≠ c0 →
      HasKummerPowerMatchRatio p th c c0

def ConstantMapsFrobeniusRelated : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ j b, IsKummerMatchAt p th j b c) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c0 ∈ HE.kSet (K := RatFunc (ZMod p)) p, c ≠ c0 →
      ∀ j0 b0, IsKummerMatchAt p th j0 b0 c0 → HasKummerPowerMatchRatio p th c c0 →
        ∃ j b, IsKummerMatchAt p th j b c ∧ DifferByFrobeniusPower p j j0


namespace FrobeniusRelatedConstantMaps

private theorem powInj {R : Type} [Field R] {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ) {x y : R}
    (h : x ^ (p ^ k) = y ^ (p ^ k)) : x = y :=
  iterateFrobenius_inj R p k (by simpa [iterateFrobenius_def] using h)

private theorem powMem {K' : Type} [Field K'] {p : ℕ} (k : ℕ) {x : HE.Cl K'}
    (hx : x ∈ HE.kSet (K := K') p) : x ^ (p ^ k) ∈ HE.kSet (K := K') p := by
  obtain ⟨m, hm, hxm⟩ := hx
  exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, hxm]⟩

private theorem rootMem {K' : Type} [Field K'] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K') p] (k : ℕ)
    {x : HE.Cl K'} (hx : x ^ (p ^ k) ∈ HE.kSet (K := K') p) : x ∈ HE.kSet (K := K') p := by
  obtain ⟨m, hm, hxm⟩ := hx
  refine ⟨m, hm, powInj k ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hxm]

theorem ratioMem {p : ℕ} [Fact p.Prime] (s : HE.GK (RatFunc (ZMod p)))
    (hs : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, s x = x) {c : HE.Cl (RatFunc (ZMod p))}
    (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    {w : HE.Cl (RatFunc (ZMod p))} (hw : w ^ n = HE.ratFuncVariableInClosure - c) :
    s w / w ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have hp : p.Prime := Fact.out
  by_cases hw0 : w = 0
  · subst hw0
    refine ⟨1, le_rfl, ?_⟩
    simp [hp.pos.ne']
  have hne : HE.ratFuncVariableInClosure - c ≠ 0 := hw ▸ pow_ne_zero n hw0
  have h1 : (s w / w) ^ n = 1 := by
    rw [div_pow, ← map_pow, hw, map_sub, hs c hc]
    have : s (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure := by
      simp only [HE.ratFuncVariableInClosure, AlgEquiv.commutes]
    rw [this, div_self hne]
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  have hmod := Nat.ModEq.pow_totient hcop
  refine ⟨Nat.totient n, Nat.totient_pos.2 hn, ?_⟩
  rw [← Nat.div_add_mod (p ^ Nat.totient n) n, pow_add, pow_mul, h1, one_pow, one_mul]
  have hm : p ^ Nat.totient n % n = 1 % n := hmod
  rw [hm]
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · have : n = 1 := by omega
    subst this
    rw [pow_one] at h1
    rw [h1]; simp

end FrobeniusRelatedConstantMaps

namespace FrobeniusRelatedConstantMaps

theorem transA {p : ℕ} [Fact p.Prime] {K' : Type} [Field K'] [CharP (HE.Cl K') p]
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (hker : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x)
    {j j0 : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'} {b : HE.Cl K'} {c : HE.Cl (RatFunc (ZMod p))}
    (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hS : IsKummerMatchAt p th j b c)
    (hB : Set.BijOn j0 (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p))
    (hA : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j0 (x + x') = j0 x + j0 x' ∧ j0 (x * x') = j0 x * j0 x') (k : ℕ)
    (h : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, j x ^ (p ^ k) = j0 x) :
    IsKummerMatchAt p th j0 (b ^ (p ^ k)) c := by
  obtain ⟨-, -, hb, hg⟩ := hS
  refine ⟨hB, hA, fun hm => hb (rootMem k hm), ?_⟩
  intro g hgb
  obtain ⟨hgb1, hgn⟩ := hg g hgb
  refine ⟨by rw [map_pow, hgb1], ?_⟩
  intro n hn hpn w w' hw hw'
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq w' (pow_pos (Fact.out : p.Prime).pos k)
  have hvn : v ^ n = b := by
    apply powInj k
    rw [← pow_mul, mul_comm, pow_mul, hv, hw']
  have h1 := hgn n hn hpn w v hw hvn
  rw [← h _ (ratioMem (th g) (hker g hgb) hc hn hpn hw), h1, div_pow, ← map_pow, hv]

theorem transB {p : ℕ} [Fact p.Prime] {K' : Type} [Field K'] [CharP (HE.Cl K') p]
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (hker : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x)
    {j j0 : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'} {b : HE.Cl K'} {c : HE.Cl (RatFunc (ZMod p))}
    (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hS : IsKummerMatchAt p th j b c)
    (hB : Set.BijOn j0 (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p))
    (hA : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j0 (x + x') = j0 x + j0 x' ∧ j0 (x * x') = j0 x * j0 x') (k : ℕ)
    (h : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, j0 x ^ (p ^ k) = j x)
    (r : HE.Cl K') (hr : r ^ (p ^ k) = b) : IsKummerMatchAt p th j0 r c := by
  obtain ⟨-, -, hb, hg⟩ := hS
  refine ⟨hB, hA, fun hm => hb (hr ▸ powMem k hm), ?_⟩
  intro g hgb
  obtain ⟨hgb1, hgn⟩ := hg g hgb
  refine ⟨powInj k (by rw [← map_pow, hr, hgb1]), ?_⟩
  intro n hn hpn w v hw hv
  have hvn : (v ^ (p ^ k)) ^ n = b := by
    rw [← pow_mul, mul_comm, pow_mul, hv, hr]
  have h1 := hgn n hn hpn w (v ^ (p ^ k)) hw hvn
  apply powInj k
  rw [h _ (ratioMem (th g) (hker g hgb) hc hn hpn hw), h1, div_pow, map_pow]

end FrobeniusRelatedConstantMaps

theorem constantMapsAgree_of_frobeniusRelated (h1 : KummerPowerMatchRatio) (h2 : ConstantMapsFrobeniusRelated) : ConstantMapsAgree := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha h7a
  have hp : p.Prime := Fact.out
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have hker : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      th g x = x := fun g hg => (hin.ker g).2 hg.2
  have h0mem : (0 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, by simp [hp.pos.ne']⟩
  obtain ⟨j0, b0, hS0⟩ := h7a 0 h0mem
  have key : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ b, IsKummerMatchAt p th j0 b c := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0; exact ⟨b0, hS0⟩
    obtain ⟨j, b, hS, k, hk⟩ := h2 hC hN hH h0 p l hl hpl F K' hK th a hin ha h7a c hc 0 h0mem hc0
      j0 b0 hS0 (h1 hC hN hH h0 p l hl hpl F K' hK th a hin ha c hc 0 h0mem hc0)
    rcases hk with hk | hk
    · exact ⟨_, FrobeniusRelatedConstantMaps.transA th hker hc hS hS0.1 hS0.2.1 k hk⟩
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq b (pow_pos hp.pos k)
      exact ⟨r, FrobeniusRelatedConstantMaps.transB th hker hc hS hS0.1 hS0.2.1 k hk r hr⟩
  choose! bb hbb using key
  exact ⟨j0, bb, hS0.1, hS0.2.1, fun c hc => (hbb c hc).2.2⟩

end G
end PadicSections
