import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LangTheorem.CocycleTrivial

noncomputable section

namespace PadicSections
namespace G
namespace LangConstantLemmas

theorem kummer_cocycle_mul₃ {L R : Type} [Field L] [CommRing R] [Algebra R L] (σ τ : L ≃ₐ[R] L) {x : L}
    (hx : x ≠ 0) : (σ * τ) x / x = σ (τ x / x) * (σ x / x) := by
  rw [AlgEquiv.mul_apply]
  conv_lhs => rw [show τ x = τ x / x * x from (div_mul_cancel₀ _ hx).symm]
  rw [map_mul, mul_div_assoc]

theorem unit_of_pow {L : Type} [Field L] {y : L} {m : ℕ} (hm : 0 < m) (h : y ^ m = 1) : y ≠ 0 := by
  rintro rfl; rw [zero_pow hm.ne'] at h; exact zero_ne_one h

theorem not_dvd_pred {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) : ¬ p ∣ p ^ d - 1 := by
  intro hdv
  have h2 : 2 ≤ p ^ d := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h1 : p ∣ p ^ d := dvd_pow_self p (by omega)
  have := Nat.dvd_sub h1 hdv
  rw [show p ^ d - (p ^ d - 1) = 1 by omega] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

end LangConstantLemmas
end G
end PadicSections

namespace PadicSections
namespace G

open LangConstantLemmas in
theorem kummerRelationScalingFixed_of_parts (hLift : FrobeniusPowerExtends₂) (hConst : AdjoinConstantsFiniteField)
    (hCont : StabilizerContainsFiniteFixer) (hDvd : DvdOfFiniteSubfieldLe) : LangKummerRelationScalingFixed := by
  classical
  intro _ _ _ _ _ _ _ _ p l _ _ _ F K' _ _ _ _ _ hK th a hin ha j b hAt c hc
  have hp : p.Prime := Fact.out
  have hch : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  obtain ⟨hb, hr, hbk, hgeo⟩ := hAt c hc
  have hZ0 : HE.ratFuncVariableInClosure (F := ZMod p) - c ≠ 0 := fun h => zz_not_mem_constants (by rw [sub_eq_zero.1 h]; exact hc)
  have hb0 : b c ≠ 0 := fun h => hbk (h ▸ kzero hp)
  let S : Finset (HE.Cl K') := {j c, b c}
  have hSm : ∀ g : HE.GK K', (∀ x ∈ S, g x = x) ↔ (g (j c) = j c ∧ g (b c) = b c) := by
    intro g; simp [S]
  obtain ⟨d, hd, hd1, hd2⟩ := hConst p F K' hK S
  obtain ⟨Φ, hΦS, hΦk⟩ := hLift p F K' hK S 1 d
    (fun y hy hyS => by rw [AlgEquiv.one_apply]; exact (hd1 y hy hyS).symm)
  have hΦS' : ∀ x ∈ S, Φ x = x := fun x hx => (hΦS x hx).trans (AlgEquiv.one_apply x)
  have hthc : ∀ g : HE.GK K', g (j c) = j c → th g c = c := fun g hg =>
    hb.injOn (map_mem_constants₄ _ hc) hc (by rw [compat hin ha hb hr g hc, hg])
  have hA : ∀ g : HE.GK K', g (j c) = j c → ∀ (m : ℕ) (w : HE.Cl (RatFunc (ZMod p))),
      w ^ m = HE.ratFuncVariableInClosure (F := ZMod p) - c → (th g w / w) ^ m = 1 := by
    intro g hg m w hw
    have hz : th g (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure := (th g).commutes _
    rw [div_pow, ← map_pow, hw, map_sub, hz, hthc g hg]
    exact div_self hZ0
  have hB : ∀ g : HE.GK K', g (b c) = b c → ∀ (m : ℕ) (z : HE.Cl K'),
      z ^ m = b c → (g z / z) ^ m = 1 := by
    intro g hg m z hz; rw [div_pow, ← map_pow, hz, hg, div_self hb0]
  have hwne : ∀ {m : ℕ} {w : HE.Cl (RatFunc (ZMod p))}, 0 < m → w ^ m = HE.ratFuncVariableInClosure (F := ZMod p) - c →
      w ≠ 0 := fun hm hw h => hZ0 (by rw [← hw, h, zero_pow hm.ne'])
  have hzne : ∀ {m : ℕ} {z : HE.Cl K'}, 0 < m → z ^ m = b c → z ≠ 0 :=
    fun hm hz h => hb0 (by rw [← hz, h, zero_pow hm.ne'])
  let rho : HE.Cl (RatFunc (ZMod p)) → HE.Cl K' → HE.GK K' → HE.Cl K' :=
    fun w z g => j (th g w / w) / (g z / z)
  have hAk : ∀ g : HE.GK K', g (j c) = j c → ∀ m, 0 < m → ¬ p ∣ m → ∀ w,
      w ^ m = HE.ratFuncVariableInClosure (F := ZMod p) - c → th g w / w ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ th g w / w ≠ 0 :=
    fun g hg m hm hpm w hw => ⟨root_of_unity_mem_constants hp hm hpm (hA g hg m w hw), unit_of_pow hm (hA g hg m w hw)⟩
  have hBk : ∀ g : HE.GK K', g (b c) = b c → ∀ m, 0 < m → ¬ p ∣ m → ∀ z,
      z ^ m = b c → g z / z ∈ HE.kSet (K := K') p ∧ g z / z ≠ 0 :=
    fun g hg m hm hpm z hz => ⟨root_of_unity_mem_constants hp hm hpm (hB g hg m z hz), unit_of_pow hm (hB g hg m z hz)⟩
  have hrk : ∀ g : HE.GK K', g (j c) = j c → g (b c) = b c → ∀ m, 0 < m → ¬ p ∣ m → ∀ w z,
      w ^ m = HE.ratFuncVariableInClosure (F := ZMod p) - c → z ^ m = b c →
      rho w z g ∈ HE.kSet (K := K') p ∧ rho w z g ≠ 0 := by
    intro g hgj hgb m hm hpm w z hw hz
    obtain ⟨h1, h2⟩ := hAk g hgj m hm hpm w hw
    obtain ⟨h3, h4⟩ := hBk g hgb m hm hpm z hz
    exact ⟨div_mem_constants (hb.mapsTo h1) h3, div_ne_zero (constantMap_ne_aux hb hr hp h1 h2) h4⟩
  have hrpow : ∀ g : HE.GK K', g (j c) = j c → ∀ m, 0 < m → ¬ p ∣ m → ∀ w z,
      w ^ m = HE.ratFuncVariableInClosure (F := ZMod p) - c → ∀ k : ℕ, rho (w ^ k) (z ^ k) g = rho w z g ^ k := by
    intro g hgj m hm hpm w z hw k
    show j (th g (w ^ k) / w ^ k) / (g (z ^ k) / z ^ k) = (j (th g w / w) / (g z / z)) ^ k
    rw [map_pow, map_pow, ← div_pow (th g w) w k, constantMap_pow hb hr hp (hAk g hgj m hm hpm w hw).1,
      div_pow (j _) (g z / z), div_pow (g z) z]
  have hQ : 2 ≤ p ^ d := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hn0 : 0 < p ^ d - 1 := by omega
  have hpn0 := not_dvd_pred hp hd
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq (HE.ratFuncVariableInClosure (F := ZMod p) - c) hn0
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_pow_nat_eq (b c) hn0
  obtain ⟨hΦj, hΦb⟩ := (hSm Φ).1 hΦS'
  obtain ⟨hu1, hu2⟩ := hrk Φ hΦj hΦb _ hn0 hpn0 w0 z0 hw0 hz0
  refine ⟨rho w0 z0 Φ, hu1, hu2, ?_⟩
  intro g n hn hpn hgj hgb hgmu w w' hw hw'
  have hN : 0 < n * (p ^ d - 1) := Nat.mul_pos hn hn0
  have hpN : ¬ p ∣ n * (p ^ d - 1) := fun h => (hp.dvd_mul.1 h).elim hpn hpn0
  obtain ⟨wN, hwN⟩ := IsAlgClosed.exists_pow_nat_eq w0 hn
  obtain ⟨zN, hzN⟩ := IsAlgClosed.exists_pow_nat_eq z0 hn
  have hwNN : wN ^ (n * (p ^ d - 1)) = HE.ratFuncVariableInClosure (F := ZMod p) - c := by rw [pow_mul, hwN, hw0]
  have hzNN : zN ^ (n * (p ^ d - 1)) = b c := by rw [pow_mul, hzN, hz0]
  have hwn : (wN ^ (p ^ d - 1)) ^ n = HE.ratFuncVariableInClosure (F := ZMod p) - c := by rw [← pow_mul, mul_comm, hwNN]
  have hzn : (zN ^ (p ^ d - 1)) ^ n = b c := by rw [← pow_mul, mul_comm, hzNN]
  obtain ⟨hvk, hv0⟩ := hrk Φ hΦj hΦb _ hN hpN wN zN hwNN hzNN
  have hvnu : rho wN zN Φ ^ n = rho w0 z0 Φ := by
    rw [← hrpow Φ hΦj _ hN hpN wN zN hwNN n, hwN, hzN]
  have hvΦ : Φ (rho wN zN Φ) = rho wN zN Φ ^ (p ^ d - 1) * rho wN zN Φ := by
    rw [hΦk _ hvk, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p ^ d)]
  have hrn : rho (wN ^ (p ^ d - 1)) (zN ^ (p ^ d - 1)) Φ = rho wN zN Φ ^ (p ^ d - 1) :=
    hrpow Φ hΦj _ hN hpN wN zN hwNN _
  set vn := rho wN zN Φ with hvndef
  set wn := wN ^ (p ^ d - 1) with hwndef
  set zn := zN ^ (p ^ d - 1) with hzndef
  have hwn0 : wn ≠ 0 := hwne hn hwn
  have hzn0 : zn ≠ 0 := hzne hn hzn
  obtain ⟨S1, hS1⟩ := hCont K' (RatFunc (ZMod p)) th hin.cont wn
  let κ : HE.GK K' → HE.Cl K' := fun g => rho wn zn g / (g vn / vn)
  have hcoc : ∀ g h : HE.GK K', (∀ x ∈ S, g x = x) → (∀ x ∈ S, h x = x) →
      κ (g * h) = κ g * g (κ h) := by
    intro g h hg hh
    obtain ⟨hgj', -⟩ := (hSm g).1 hg
    obtain ⟨hhj, -⟩ := (hSm h).1 hh
    have hAh := (hAk h hhj n hn hpn wn hwn).1
    have hAg := (hAk g hgj' n hn hpn wn hwn).1
    show j (th (g * h) wn / wn) / ((g * h) zn / zn) / ((g * h) vn / vn) =
      j (th g wn / wn) / (g zn / zn) / (g vn / vn) * g (j (th h wn / wn) / (h zn / zn) / (h vn / vn))
    rw [map_mul th g h, kummer_cocycle_mul₃ _ _ hwn0, kummer_cocycle_mul₃ _ _ hzn0, kummer_cocycle_mul₃ _ _ hv0,
      (hr _ (map_mem_constants₄ _ hAh) _ hAg).2, compat hin ha hb hr g hAh]
    simp only [map_div₀]
    ring
  have hgeoκ : ∀ g : HE.GK K', (∀ x ∈ S, g x = x) → (∀ y ∈ HE.kSet (K := K') p, g y = y) →
      κ g = 1 := by
    intro g hg hgk
    have hbar : g ∈ HE.barPart (K := K') p ⊤ := ⟨Subgroup.mem_top g, hgk⟩
    have e1 := (hgeo g hbar).2 n hn hpn wn zn hwn hzn
    show j (th g wn / wn) / (g zn / zn) / (g vn / vn) = 1
    rw [e1, hgk vn hvk, div_self (hBk g ((hSm g).1 hg).2 n hn hpn zn hzn).2, div_self hv0, div_one]
  let S0 : Finset (HE.Cl K') := S1 ∪ {zn, vn}
  have hopen : ∀ g : HE.GK K', (∀ x ∈ S, g x = x) → (∀ x ∈ S0, g x = x) → κ g = 1 := by
    intro g _ hg0
    have h1 : th g wn = wn := hS1 g (fun x hx => hg0 x (Finset.mem_union_left _ hx))
    have h2 : g zn = zn := hg0 zn (by simp [S0])
    have h3 : g vn = vn := hg0 vn (by simp [S0])
    show j (th g wn / wn) / (g zn / zn) / (g vn / vn) = 1
    rw [h1, h2, h3, div_self hwn0, div_self hzn0, div_self hv0, constantMap_one hb hr hp, div_one, div_one]
  have hκΦ : κ Φ = 1 := by
    show rho wn zn Φ / (Φ vn / vn) = 1
    rw [hrn, hvΦ, mul_div_assoc, div_self hv0, mul_one, div_self (pow_ne_zero _ hv0)]
  have hκg := triv hLift hConst hDvd hK S d hd hd2 Φ hΦS' hΦk κ hcoc hgeoκ S0 hopen hκΦ g
    ((hSm g).2 ⟨hgj, hgb⟩)
  have hBg := hBk g hgb n hn hpn zn hzn
  have hCg : g vn / vn ≠ 0 := div_ne_zero ((map_ne_zero g).2 hv0) hv0
  have hmain : j (th g wn / wn) = g vn / vn * (g zn / zn) := by
    have h4 : j (th g wn / wn) / (g zn / zn) / (g vn / vn) = 1 := hκg
    rw [div_eq_one_iff_eq hCg, div_eq_iff hBg.2] at h4
    exact h4
  obtain ⟨ζ, rfl⟩ : ∃ ζ, w = ζ * wn := ⟨w / wn, (div_mul_cancel₀ w hwn0).symm⟩
  have hζn : ζ ^ n = 1 := by
    rw [mul_pow, hwn] at hw
    exact (mul_eq_right₀ hZ0).1 hw
  have hζk := root_of_unity_mem_constants hp hn hpn hζn
  have hζ0 := unit_of_pow hn hζn
  have hjζ : j ζ ^ n = 1 := by rw [← constantMap_pow hb hr hp hζk, hζn, constantMap_one hb hr hp]
  have hθζ : th g ζ = ζ :=
    hb.injOn (map_mem_constants₄ _ hζk) hζk (by rw [compat hin ha hb hr g hζk, hgmu _ hjζ])
  have hvz0 : vn * zn ≠ 0 := mul_ne_zero hv0 hzn0
  obtain ⟨ζ', rfl⟩ : ∃ ζ', w' = ζ' * (vn * zn) := ⟨w' / (vn * zn), (div_mul_cancel₀ w' hvz0).symm⟩
  have hζ'n : ζ' ^ n = 1 := by
    rw [mul_pow, mul_pow, hzn, hvnu] at hw'
    exact (mul_eq_right₀ (mul_ne_zero hu2 hb0)).1 hw'
  have hgζ' : g ζ' = ζ' := hgmu _ hζ'n
  rw [map_mul (th g) ζ wn, hθζ, mul_div_mul_left _ _ hζ0, hmain, map_mul g ζ' (vn * zn),
    map_mul g vn zn, hgζ', mul_div_mul_left _ _ (unit_of_pow hn hζ'n), mul_div_mul_comm]

end G
end PadicSections
