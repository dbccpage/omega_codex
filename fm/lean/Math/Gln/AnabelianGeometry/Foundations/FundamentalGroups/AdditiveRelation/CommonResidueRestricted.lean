import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidue

noncomputable section

namespace PadicSections
namespace G

def LangKummerRelationScalingFixed : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ u : HE.Cl K', u ∈ HE.kSet (K := K') p ∧ u ≠ 0 ∧
      ∀ (g : HE.GK K') (n : ℕ), 0 < n → ¬ p ∣ n → g (j c) = j c → g (b c) = b c →
        (∀ x : HE.Cl K', x ^ n = 1 → g x = x) →
        ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K'),
          w ^ n = (HE.ratFuncVariableInClosure (F := ZMod p)) - c → w' ^ n = u * b c → j (th g w / w) = g w' / w'

def PairwiseResidueOfLangKummerScalingFixed : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → LangKummerRelationScalingFixed → FrobeniusImageAtInertialPair →
    UnitAtInertialPair → InfiniteUnitInertialPairs → IntegralCongruentToConstant → PairwiseResidueAfterScaling

namespace AutomorphismPowersFixElement

theorem orbit_fix {K : Type} [Field K] (g : HE.GK K) (x : HE.Cl K) : ∃ t, 1 ≤ t ∧ (g ^ t) x = x := by
  classical
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let f : ℕ → (minpoly K x).rootSet (HE.Cl K) := fun k => ⟨(g ^ k) x, by
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hx, ?_⟩
    rw [Polynomial.aeval_algEquiv]
    simp⟩
  have : Finite ((minpoly K x).rootSet (HE.Cl K)) := (Polynomial.rootSet_finite _ _).to_subtype
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq' : (g ^ a) x = (g ^ b) x := by simpa [f] using congrArg Subtype.val heq
  have key : ∀ a b : ℕ, a < b → (g ^ a) x = (g ^ b) x → ∃ t, 1 ≤ t ∧ (g ^ t) x = x := by
    intro a b hab h
    refine ⟨b - a, by omega, ?_⟩
    apply (g ^ a).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, h]
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h heq'
  · exact key b a h heq'.symm

theorem fix_pow {K : Type} [Field K] (g : HE.GK K) (x : HE.Cl K) (h : g x = x) :
    ∀ k : ℕ, (g ^ k) x = x
  | 0 => by simp
  | k + 1 => by rw [pow_succ', AlgEquiv.mul_apply, fix_pow g x h k, h]

end AutomorphismPowersFixElement

end G
end PadicSections

namespace PadicSections
namespace G

open InertialPairKummerValue AutomorphismPowersFixElement in
theorem kummerValueOfScalingFixed_holds : PairwiseResidueOfLangKummerScalingFixed := by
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
    obtain ⟨t, ht, hpt⟩ := orbit_fix ph (b c)
    have hk : 1 ≤ d * d' * t := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
    have hN1 : 1 ≤ m * (d * d' * t) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (Nat.one_le_iff_ne_zero.1 hk))
    have hFrg : HE.Fr p (ph ^ (d * d' * t)) s (m * (d * d' * t)) :=
      ⟨hN1, keep_pow s ph hFr.2.1 _, fr_pow s ph hFr _⟩
    have hkeepg : ∀ x, th (ph ^ (d * d' * t)) x ∈ W ↔ x ∈ W := by
      rw [map_pow]; exact keep_pow W (th ph) hkeep _
    have hFrW := hDeg h1a h1b h1c hVH hC hN hH h0 p l hl hpl F K' hK th a hin ha j b hAt s W hhit
      _ _ hFrg hkeepg
    have hcN : c ^ (p ^ (m * (d * d' * t))) = c := by
      rw [show m * (d * d' * t) = d * (m * d' * t) by ring]; exact ScalingByConstants.iter hcd _
    have hjN : (j c) ^ (p ^ (m * (d * d' * t))) = j c := by
      rw [show m * (d * d' * t) = d' * (m * d * t) by ring]; exact ScalingByConstants.iter hjd _
    have hgb : (ph ^ (d * d' * t)) (b c) = b c := by
      rw [show d * d' * t = t * (d * d') by ring, pow_mul]; exact fix_pow _ _ hpt _
    set g := ph ^ (d * d' * t) with hg
    set N := m * (d * d' * t) with hNdef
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
    have hcmp := hcomp c hc g n hn0 hpn hgjc hgb hgmu w w' hw hw'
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
