import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.RootApproximation

noncomputable section

namespace PadicSections
namespace G
namespace ValuesSamePrimePart

open RootActionExponent PulledBackKummerCharacters

theorem common_ell_part_at_inertial_pairs {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {F K' : Type} [Field F]
    [Finite F] [CharP F p] [Field K'] [Algebra F K'] {th : HE.GK K' →* HE.GK (RatFunc (ZMod p))}
    {a : ProfiniteInteger} (hin : IsGaloisHomToRatFuncDatum p l K' th a) {h : HE.Cl (RatFunc (ZMod p))} (h0 : h ≠ 0)
    (hunit : ∀ s W, IsInertialPair p th l s W → W.valuation h = 1)
    (hA : ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → ∀ (c : ℕ)
      (w : HE.Cl (RatFunc (ZMod p))), w ^ (l ^ c) = h → th g w = w) :
    ∀ s W s' W' (c c' : HE.Cl (RatFunc (ZMod p))), IsInertialPair p th l s W → IsInertialPair p th l s' W' →
      c ∈ HE.kSet (K := RatFunc (ZMod p)) p → c' ∈ HE.kSet (K := RatFunc (ZMod p)) p →
      W.valuation (h - c) < 1 → W'.valuation (h - c') < 1 → HE.COneLPart l c c' := by
  intro s W s' W' c c' hW hW' hc hc' hhc hhc'
  haveI : CharP (HE.Cl K') p := HE.charP_algClosure_of_algebra (ka := F) p
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p := HE.charP_algClosure_of_algebra (ka := ZMod p) p
  have hcop : ∀ c : ℕ, Nat.Coprime p (l ^ c) := fun c =>
    Nat.Coprime.pow_right c ((Nat.coprime_primes (Fact.out) hl).2 hpl)
  have hvW := hunit s W hW
  have hvW' := hunit s' W' hW'
  have hc0 : c ≠ 0 := by rintro rfl; rw [sub_zero, hvW] at hhc; exact lt_irrefl _ hhc
  have hc0' : c' ≠ 0 := by rintro rfl; rw [sub_zero, hvW'] at hhc'; exact lt_irrefl _ hhc'
  obtain ⟨-, ph, n, -, -, -, -, -, hFr, hkeep⟩ := hW
  obtain ⟨-, ph', n', -, -, -, -, -, hFr', hkeep'⟩ := hW'
  have hph : ∀ x ∈ HE.kSet (K := K') p, ph x = x ^ (p ^ n) := fun x hx => HE.frobenius_eq_pow_on_kSet p hFr hx
  have hph' : ∀ x ∈ HE.kSet (K := K') p, ph' x = x ^ (p ^ n') := fun x hx =>
    HE.frobenius_eq_pow_on_kSet p hFr' hx
  obtain ⟨d, hd, hdh⟩ := exists_closureAut_pow_apply_eq_self (th ph) h
  obtain ⟨d', hd', hdh'⟩ := exists_closureAut_pow_apply_eq_self (th ph') h
  have hn := hFr.1
  have hn' := hFr'.1
  set D := n * n' * d * d' with hD
  have hD1 : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn hn') hd) hd'
  set φ := ph ^ (n' * d * d') with hφ
  set φ' := ph' ^ (n * d * d') with hφ'
  have hφc : ∀ x ∈ HE.kSet (K := K') p, φ x = x ^ (p ^ D) := by
    intro x hx; rw [hφ, RootNearConstantRoot.powFr p hph _ x hx, hD]; congr 2; ring
  have hφc' : ∀ x ∈ HE.kSet (K := K') p, φ' x = x ^ (p ^ D) := by
    intro x hx; rw [hφ', RootNearConstantRoot.powFr p hph' _ x hx, hD]; congr 2; ring
  have hτh : th φ h = h := by
    rw [hφ, map_pow, show n' * d * d' = d * (n' * d') by ring]; exact closureAut_pow_mul_apply_eq_self _ hdh _
  have hτh' : th φ' h = h := by
    rw [hφ', map_pow, show n * d * d' = d' * (n * d) by ring]; exact closureAut_pow_mul_apply_eq_self _ hdh' _
  have hkφ : ∀ x, th φ x ∈ W ↔ x ∈ W := by
    rw [hφ, map_pow]; exact RootNearConstantRoot.keepPow hkeep _
  have hkφ' : ∀ x, th φ' x ∈ W' ↔ x ∈ W' := by
    rw [hφ', map_pow]; exact RootNearConstantRoot.keepPow hkeep' _
  have hρ : ∀ x ∈ HE.kSet (K := K') p, (φ'⁻¹ * φ) x = x := by
    intro x hx
    rw [AlgEquiv.mul_apply, hφc x hx, ← hφc' x hx, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]
  have hgeoE := (hin.ker (φ'⁻¹ * φ)).2 hρ
  have hsplit : th φ = th φ' * th (φ'⁻¹ * φ) := by rw [← map_mul, mul_inv_cancel_left]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq h (pow_pos hl.pos (p ^ D))
  have hAw : th (φ'⁻¹ * φ) w = w := hA _ hρ _ w hw
  have hττ : th φ w = th φ' w := by rw [hsplit, AlgEquiv.mul_apply, hAw]
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hw; exact h0 hw.symm
  set ζ := th φ w / w with hζ
  have hζL : ζ ^ (l ^ (p ^ D)) = 1 := by rw [hζ, div_pow, ← map_pow, hw, hτh, div_self h0]
  obtain ⟨m0, hm0, hζm⟩ := exists_pow_pow_eq_self_of_pow_eq_one p _ (Nat.one_le_pow _ _ hl.pos) (hcop _) ζ hζL
  have hζc : ζ ∈ HE.kSet (K := RatFunc (ZMod p)) p := ⟨m0, hm0, hζm⟩
  have hζ0 : ζ ≠ 0 := by
    intro e; rw [e, zero_pow (pow_ne_zero _ hl.ne_zero)] at hζL; exact zero_ne_one hζL
  have hφw : th φ w = ζ * w := by rw [hζ, div_mul_cancel₀ _ hw0]
  have hφw' : th φ' w = ζ * w := by rw [← hττ, hφw]
  obtain ⟨κ, hκc, hκL, hκv⟩ :=
    RootNearConstantRoot.nearRoot p W hc hc0 hhc (Nat.one_le_pow _ _ hl.pos) (hcop _) hw
  obtain ⟨κ', hκc', hκL', hκv'⟩ :=
    RootNearConstantRoot.nearRoot p W' hc' hc0' hhc' (Nat.one_le_pow _ _ hl.pos) (hcop _) hw
  have key : ∀ (V : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) (σ : HE.GK (RatFunc (ZMod p)))
      (k : HE.Cl (RatFunc (ZMod p))), (∀ x, σ x ∈ V ↔ x ∈ V) → σ w = ζ * w →
      k ∈ HE.kSet (K := RatFunc (ZMod p)) p → V.valuation (w - k) < 1 → σ k = ζ * k := by
    intro V σ k hσV hσw hk hv
    have h1 : V.valuation (σ (w - k)) < 1 := (RootNearConstantRoot.keepLt V σ hσV _).2 hv
    have h2 : V.valuation (ζ * (w - k)) < 1 := by
      rw [map_mul, HE.valuation_of_mem_kSet p V hζc hζ0, one_mul]; exact hv
    have h3 : V.valuation (ζ * (w - k) - σ (w - k)) < 1 := Valuation.map_sub_lt _ h2 h1
    have e : ζ * (w - k) - σ (w - k) = σ k - ζ * k := by rw [map_sub, hσw]; ring
    rw [e] at h3
    exact GeometricInertiaUnitRoots.constEq p V (HE.galois_apply_of_mem_kSet₃ p σ hk) (HE.constants_closed_add_mul p hζc hk).2.1 h3
  have hk1 : th φ κ = ζ * κ := key W _ κ hkφ hφw hκc hκv
  have hk2 : th φ' κ' = ζ * κ' := key W' _ κ' hkφ' hφw' hκc' hκv'
  have hk3 : th φ κ' = ζ * κ' := by rw [hsplit, AlgEquiv.mul_apply, hgeoE κ' hκc', hk2]
  have hκ0' : κ' ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hκL'; exact hc0' hκL'.symm
  have hκ0 : κ ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hκL; exact hc0 hκL.symm
  have hfx : th φ (κ / κ') = κ / κ' := by rw [map_div₀, hk1, hk3, mul_div_mul_left _ _ hζ0]
  have hxc : κ / κ' ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    obtain ⟨M', hM', hM'e⟩ := hκc'
    rw [div_eq_mul_inv]; exact (HE.constants_closed_add_mul p hκc ⟨M', hM', by rw [inv_pow, hM'e]⟩).2.1
  have hxL : (κ / κ') ^ (l ^ (p ^ D)) = c / c' := by rw [div_pow, hκL, hκL']
  have hx0 : κ / κ' ≠ 0 := div_ne_zero hκ0 hκ0'
  set x := κ / κ' with hx
  obtain ⟨M, hM, hxM⟩ := hxc
  have hpM : 1 < p ^ M := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hxo : x ^ (p ^ M - 1) = 1 := by
    have e : x ^ (p ^ M - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hpM.le, hxM, one_mul]
    exact mul_right_cancel₀ hx0 e
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by omega, hxo⟩
  have ho : orderOf x ≠ 0 := (orderOf_pos_iff.2 hfin).ne'
  obtain ⟨j, o', hno, hoo⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho l hl.ne_one
  have ho' : o' ≠ 0 := by rintro rfl; rw [mul_zero] at hoo; exact ho hoo
  refine ⟨o', ((Nat.Prime.coprime_iff_not_dvd hl).2 hno).symm, ?_⟩
  rw [← hxL, ← pow_mul, mul_comm, pow_mul]
  have hyo : orderOf (x ^ o') = l ^ j := by
    rw [orderOf_pow' x ho', hoo, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ho')]
  apply orderOf_dvd_iff_pow_eq_one.1
  rw [hyo]
  apply pow_dvd_pow
  rcases Nat.eq_zero_or_pos j with hj | hj
  · omega
  · have hyp : IsPrimitiveRoot (x ^ o') (l ^ j) := IsPrimitiveRoot.iff_orderOf.2 hyo
    obtain ⟨ξ, hξ⟩ := CompatibleRootSystems.compat (A := HE.Cl K') p l hl hpl
    obtain ⟨P, hP1, hP2⟩ :=
      KummerCharacterEquivariance.samePow hl hpl hin hj hyp.pow_eq_one (hξ j).1.pow_eq_one φ
    obtain ⟨m1, hm1, hξm⟩ := exists_pow_pow_eq_self_of_pow_eq_one p _ (Nat.one_le_pow _ _ hl.pos) (hcop j) (ξ j)
      (hξ j).1.pow_eq_one
    have hzP : ξ j ^ P = ξ j ^ (p ^ D) := by rw [← hP2, hφc _ ⟨m1, hm1, hξm⟩]
    have hyP : (x ^ o') ^ P = (x ^ o') ^ (p ^ D) := (tr2 (pow_pos hl.pos j) (hξ j).1 hyp _ _).1 hzP
    have hfy : th φ (x ^ o') = x ^ o' := by rw [map_pow, hfx]
    have hy1 : (x ^ o') ^ (p ^ D) = (x ^ o') ^ 1 := by rw [← hyP, ← hP1, hfy, pow_one]
    have hfin' : IsOfFinOrder (x ^ o') :=
      isOfFinOrder_iff_pow_eq_one.2 ⟨l ^ j, pow_pos hl.pos j, hyp.pow_eq_one⟩
    have hmod := hfin'.pow_eq_pow_iff_modEq.1 hy1
    rw [hyo] at hmod
    have hdvd : l ^ j ∣ p ^ D - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).1 hmod.symm
    have hpD : 1 < p ^ D := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    have h1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : j < l ^ j := Nat.lt_pow_self hl.one_lt
    omega

end ValuesSamePrimePart
end G
end PadicSections
