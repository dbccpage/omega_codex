import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.PairwiseReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.Statement

noncomputable section

namespace PadicSections
namespace G

def LangKummerRelationScaling : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ u : HE.Cl K', u ∈ HE.kSet (K := K') p ∧ u ≠ 0 ∧
      ∀ (g : HE.GK K') (n : ℕ), 0 < n → ¬ p ∣ n → g (j c) = j c →
        (∀ x : HE.Cl K', x ^ n = 1 → g x = x) →
        ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K'),
          w ^ n = (HE.ratFuncVariableInClosure (F := ZMod p)) - c → w' ^ n = u * b c → j (th g w / w) = g w' / w'

def FrobeniusImageAtInertialPair : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ s W, IsInertialPair p th l s W → ∀ (g : HE.GK K') (N : ℕ), HE.Fr p g s N →
      (∀ x, th g x ∈ W ↔ x ∈ W) → HE.Fr p (th g) W N

def UnitAtInertialPair : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ s W, IsInertialPair p th l s W →
      W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) = 1 → s.valuation (b c) = 1

def InfiniteUnitInertialPairs : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      {v : ValuationSubring K' | ∃ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ ∧ HE.below s = v ∧
        ∃ W, W ≠ ⊤ ∧ IsInertialPair p th l s W ∧ (HE.ratFuncVariableInClosure (F := ZMod p)) ∈ W ∧ W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) = 1 ∧
          W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c') = 1}.Infinite

def IntegralCongruentToConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
    ∀ x ∈ W, ∃ e ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation (x - e) < 1

def PairwiseResidueOfLangKummerScaling : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → LangKummerRelationScaling → FrobeniusImageAtInertialPair →
    UnitAtInertialPair → InfiniteUnitInertialPairs → IntegralCongruentToConstant → PairwiseResidueAfterScaling

end G
end PadicSections

namespace PadicSections
namespace G
namespace InertialPairKummerValue

variable {K : Type} [Field K] {p : ℕ}

theorem sub_mem [Fact p.Prime] [CharP (HE.Cl K) p] {x y : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) : x - y ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, ScalingByConstants.iter hxa b, mul_comm a b, ScalingByConstants.iter hyb a]

theorem two_le_pow (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) : 2 ≤ p ^ N :=
  le_trans hp.two_le (Nat.le_self_pow (by omega) p)

theorem val_one_of_pow (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K} {n : ℕ} (hn : n ≠ 0)
    (h : u.valuation x ^ n = 1) : u.valuation x = 1 := by
  rcases lt_trichotomy (u.valuation x) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le' h1 hn))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hn))

theorem pow_pred_eq_one {x : HE.Cl K} {q : ℕ} (hq : 1 ≤ q) (hx0 : x ≠ 0) (hx : x ^ q = x) :
    x ^ (q - 1) = 1 := by
  apply mul_right_cancel₀ hx0
  rw [← pow_succ, Nat.sub_add_cancel hq, hx, one_mul]

theorem const_val (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) (hx0 : x ≠ 0) : u.valuation x = 1 := by
  obtain ⟨N, hN, hxN⟩ := hx
  have h2 := two_le_pow hp hN
  have h1 := pow_pred_eq_one (by omega) hx0 hxN
  apply val_one_of_pow u (n := p ^ N - 1) (by omega)
  rw [← map_pow, h1, map_one]

theorem const_mem (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : x ∈ u := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact u.zero_mem
  · exact (u.valuation_le_one_iff x).1 (le_of_eq (const_val hp u hx hx0))

theorem const_eq [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K))
    {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p)
    (h : u.valuation (x - y) < 1) : x = y := by
  by_contra hne
  have := const_val (Fact.out : p.Prime) u (sub_mem hx hy) (sub_ne_zero.2 hne)
  rw [this] at h
  exact lt_irrefl _ h

theorem fix_const (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) {N : ℕ}
    (hf : ∀ a : HE.Cl K, a ∈ u → u.valuation (g a - a ^ (p ^ N)) < 1)
    [Fact p.Prime] [CharP (HE.Cl K) p]
    {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hxN : x ^ (p ^ N) = x) : g x = x := by
  have hgx : g x ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, hn, by rw [← map_pow, hxn]⟩
  apply const_eq u hgx hx
  have := hf x (const_mem hp u hx)
  rwa [hxN] at this

theorem keep_pow (u : ValuationSubring (HE.Cl K)) (g : HE.GK K)
    (hk : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u) : ∀ k : ℕ, ∀ a : HE.Cl K, (g ^ k) a ∈ u ↔ a ∈ u
  | 0 => fun a => by simp
  | k + 1 => fun a => by rw [pow_succ', AlgEquiv.mul_apply, hk, keep_pow u g hk k]

theorem fr_pow [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K)) (g : HE.GK K)
    {n : ℕ} (hF : HE.Fr p g u n) : ∀ k : ℕ, ∀ a ∈ u, u.valuation ((g ^ k) a - a ^ (p ^ (n * k))) < 1
  | 0 => fun a _ => by simp
  | k + 1 => fun a ha => by
    have hb : (g ^ k) a ∈ u := (keep_pow u g hF.2.1 k a).2 ha
    have e : (g ^ (k + 1)) a - a ^ (p ^ (n * (k + 1))) =
        (g ((g ^ k) a) - ((g ^ k) a) ^ (p ^ n)) + ((g ^ k) a - a ^ (p ^ (n * k))) ^ (p ^ n) := by
      rw [sub_pow_char_pow, ← pow_mul, ← pow_add, pow_succ', AlgEquiv.mul_apply, Nat.mul_succ]
      ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hF.2.2 _ hb) ?_)
    rw [map_pow]
    exact pow_lt_one₀ zero_le' (fr_pow u g hF k a ha) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem eval_side (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) (h : HE.GK K) {N : ℕ}
    (hf : ∀ a : HE.Cl K, a ∈ u → u.valuation (h a - a ^ (p ^ N)) < 1) (hN : 1 ≤ N)
    {X ζ w : HE.Cl K} (hX : u.valuation X = 1) (hw : w ^ (p ^ N - 1) = X) (hζ : h w = ζ * w) :
    u.valuation (ζ - X) < 1 := by
  have h2 := two_le_pow hp hN
  have hwv : u.valuation w = 1 := val_one_of_pow u (n := p ^ N - 1) (by omega) (by rw [← map_pow, hw, hX])
  have hwu : w ∈ u := (u.valuation_le_one_iff w).1 (le_of_eq hwv)
  have e : h w - w ^ (p ^ N) = (ζ - X) * w := by
    have hs : w ^ (p ^ N) = w ^ (p ^ N - 1) * w := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p ^ N)]
    rw [hζ, hs, hw]
    ring
  have := hf w hwu
  rwa [e, map_mul, hwv, mul_one] at this

end InertialPairKummerValue
end G
end PadicSections

namespace PadicSections
namespace G

open InertialPairKummerValue in
theorem kummerValueOfScaling_holds : PairwiseResidueOfLangKummerScaling := by
  intro h1a h1b h1c hVH hLang hDeg hInt hInf hRes hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a
    hin ha j b hAt
  have hch : CharP (HE.Cl K') p :=
    charP_of_injective_ringHom ((algebraMap K' (HE.Cl K')).comp (algebraMap F K')).injective p
  have hchF : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective p
  have hp : p.Prime := Fact.out
  have hL := hLang h1a h1b h1c hVH hC hN hH h0 p l hl hpl F K' hK th a hin ha j b hAt
  choose! u hu hu0 hcomp using hL
  refine ⟨u, fun c hc => ⟨hu c hc, hu0 c hc⟩, fun c hc c' hc' => ?_⟩
  refine (hInf h1a h1b h1c hVH hC hN hH h0 p l hl hpl F K' hK th a hin ha j b hAt c hc c' hc').mono ?_
  rintro v ⟨s, hs, hsv, W, hW, hhit, hzW, hWc, hWc'⟩
  refine ⟨s, hs, hsv, ?_⟩
  obtain ⟨e, he, hze⟩ := hRes p W hW _ hzW
  have key : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) = 1 →
      s.valuation (u c * b c + j c - j e) < 1 := by
    intro c hc hWc
    have hAc := hAt c hc
    obtain ⟨ta, ph, m, -, -, -, -, -, hFr, hkeep⟩ := id hhit
    obtain ⟨d, hd, hcd⟩ := id hc
    obtain ⟨d', hd', hjd⟩ := hAc.1.mapsTo hc
    have hm : 1 ≤ m := hFr.1
    have hk : 1 ≤ d * d' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hN1 : 1 ≤ m * (d * d') := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hFrg : HE.Fr p (ph ^ (d * d')) s (m * (d * d')) :=
      ⟨hN1, keep_pow s ph hFr.2.1 _, fr_pow s ph hFr _⟩
    have hkeepg : ∀ x, th (ph ^ (d * d')) x ∈ W ↔ x ∈ W := by
      rw [map_pow]; exact keep_pow W (th ph) hkeep _
    have hFrW := hDeg h1a h1b h1c hVH hC hN hH h0 p l hl hpl F K' hK th a hin ha j b hAt s W hhit
      _ _ hFrg hkeepg
    have hcN : c ^ (p ^ (m * (d * d'))) = c := by
      rw [show m * (d * d') = d * (m * d') by ring]; exact ScalingByConstants.iter hcd _
    have hjN : (j c) ^ (p ^ (m * (d * d'))) = j c := by
      rw [show m * (d * d') = d' * (m * d) by ring]; exact ScalingByConstants.iter hjd _
    set g := ph ^ (d * d') with hg
    set N := m * (d * d') with hNdef
    have h2 := two_le_pow hp hN1
    set n := p ^ N - 1 with hn
    have hn0 : 0 < n := by omega
    have hpn : ¬ p ∣ n := by
      intro hdv
      have h1 : p ∣ p ^ N := dvd_pow_self p (by omega)
      have := Nat.dvd_sub h1 hdv
      rw [show p ^ N - n = 1 by omega] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    have hgjc : g (j c) = j c := fix_const hp s g hFrg.2.2 (hAc.1.mapsTo hc) hjN
    have hgmu : ∀ x : HE.Cl K', x ^ n = 1 → g x = x := by
      intro x hx
      have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow hn0.ne'] at hx; exact zero_ne_one hx
      have hxq : x ^ (p ^ N) = x := by
        rw [show p ^ N = n + 1 by omega, pow_succ, hx, one_mul]
      exact fix_const hp s g hFrg.2.2 ⟨N, hN1, hxq⟩ hxq
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) hn0
    obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq (u c * b c) hn0
    have hcmp := hcomp c hc g n hn0 hpn hgjc hgmu w w' hw hw'
    have hzc0 : (HE.ratFuncVariableInClosure (F := ZMod p)) - c ≠ 0 := by
      intro h; rw [h, map_zero] at hWc; exact zero_ne_one hWc
    have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hn0.ne'] at hw; exact hzc0 hw.symm
    have hevW := eval_side hp W (th g) hFrW.2.2 hN1 hWc hw (div_mul_cancel₀ _ hw0).symm
    have hthc : th g c = c := fix_const hp W (th g) hFrW.2.2 hc hcN
    have hthz : th g (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure (F := ZMod p) := (th g).commutes _
    have hζn : (th g w / w) ^ n = 1 := by
      rw [div_pow, ← map_pow, hw, map_sub, hthz, hthc, div_self hzc0]
    have hζq : (th g w / w) ^ (p ^ N) = th g w / w := by
      rw [show p ^ N = n + 1 by omega, pow_succ, hζn, one_mul]
    have hζe : th g w / w = e - c := by
      apply const_eq W ⟨N, hN1, hζq⟩ (sub_mem he hc)
      have ee : th g w / w - (e - c) = (th g w / w - ((HE.ratFuncVariableInClosure (F := ZMod p)) - c)) +
          ((HE.ratFuncVariableInClosure (F := ZMod p)) - e) := by ring
      rw [ee]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hevW hze)
    have hβ : s.valuation (u c * b c) = 1 := by
      rw [map_mul, const_val hp s (hu c hc) (hu0 c hc), hInt h1a h1b h1c hVH hC hN hH h0 p l hl hpl
        F K' hK th a hin ha j b hAt c hc s W hhit hWc, one_mul]
    have hβ0 : u c * b c ≠ 0 := by intro h; rw [h, map_zero] at hβ; exact zero_ne_one hβ
    have hw0' : w' ≠ 0 := by rintro rfl; rw [zero_pow hn0.ne'] at hw'; exact hβ0 hw'.symm
    have hevS := eval_side hp s g hFrg.2.2 hN1 hβ hw' (div_mul_cancel₀ _ hw0').symm
    have hje : j e = j (e - c) + j c := by
      rw [← (hAc.2.1 (e - c) (sub_mem he hc) c hc).1, sub_add_cancel]
    have ee : u c * b c + j c - j e = -(g w' / w' - u c * b c) := by
      rw [hje, ← hcmp, hζe]; ring
    rw [ee, Valuation.map_neg]
    exact hevS
  have e2 : u c * b c + j c - (u c' * b c' + j c') =
      (u c * b c + j c - j e) - (u c' * b c' + j c' - j e) := by ring
  rw [e2]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (key c hc hWc) (key c' hc' hWc'))

end G
end PadicSections
