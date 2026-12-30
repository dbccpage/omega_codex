import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.InertiaPowers

noncomputable section

namespace PadicSections
namespace G
namespace InertiaImageFixesRoots

theorem inertFix {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l)
    {F K' : Type} [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K']
    (hK : B.IsFunField F K') {th : HE.GK K' →* HE.GK (RatFunc (ZMod p))} {a : ProfiniteInteger}
    (hin : IsGaloisHomToRatFuncDatum p l K' th a) (hL1 : InertialPairOfNontrivialImage) {h : HE.Cl (RatFunc (ZMod p))} (h0 : h ≠ 0)
    (hfix : ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → th g h = h)
    (hunit : ∀ s W, IsInertialPair p th l s W → W.valuation h = 1)
    {g : HE.GK K'} {s : ValuationSubring (HE.Cl K')} (hs : s ≠ ⊤) (hg : HE.InertAt g s)
    {c : ℕ} {w : HE.Cl (RatFunc (ZMod p))} (hw : w ^ (l ^ c) = h) : th g w = w := by
  haveI : CharP (HE.Cl K') p := HE.charP_algClosure_of_algebra (ka := F) p
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p := HE.charP_algClosure_of_algebra (ka := ZMod p) p
  have hcop : Nat.Coprime p (l ^ c) :=
    Nat.Coprime.pow_right c ((Nat.coprime_primes (Fact.out) hl).2 hpl)
  have hlc : 1 ≤ l ^ c := Nat.one_le_pow _ _ hl.pos
  obtain ⟨τ, hτI, hτP, hτU⟩ := InertiaPowersProPart.exists_inertia_proL_part hl hg
  have hτw : th τ w = w := by
    by_cases h1 : th τ = 1
    · rw [h1]; rfl
    · obtain ⟨W, hW, hWi⟩ := hL1 p l hl hpl F K' hK th a hin l s τ hl hpl.symm hs hτP hτI h1
      exact GeometricInertiaUnitRoots.unitRoot p hWi (hunit s W hW) (hfix τ (GeometricInertiaUnitRoots.inertGeo p hτI)) hlc hcop hw
  let M : Subgroup (HE.GK K') :=
    Subgroup.comap th (MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) w)
  have hM : IsOpen (M : Set (HE.GK K')) :=
    hin.cont.isOpen_preimage _ (stabilizer_isOpen_of_isIntegral w)
  obtain ⟨S, hS⟩ := GeometricInertiaUnitRoots.openFin M hM
  obtain ⟨n0, hn0⟩ := hτU S
  have hρ : τ⁻¹ * g ^ ProPartExponent hl (max n0 c) ∈ M := hS _ fun x hx => by
    rw [AlgEquiv.mul_apply, ← hn0 _ (le_max_left _ _) x hx, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]
  have hρ' : th (τ⁻¹ * g ^ ProPartExponent hl (max n0 c)) w = w :=
    MulAction.mem_stabilizer_iff.1 (Subgroup.mem_comap.1 hρ)
  have hge : th (g ^ ProPartExponent hl (max n0 c)) w = w := by
    have h2 : th (g ^ ProPartExponent hl (max n0 c)) =
        th τ * th (τ⁻¹ * g ^ ProPartExponent hl (max n0 c)) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [h2, AlgEquiv.mul_apply, hρ', hτw]
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow (by positivity)] at hw; exact h0 hw.symm
  have hgh : th g h = h := hfix g (GeometricInertiaUnitRoots.inertGeo p hg)
  set z := th g w / w with hz
  have hzN : z ^ (l ^ c) = 1 := by rw [hz, div_pow, ← map_pow, hw, hgh, div_self h0]
  obtain ⟨n1, hn1, hzn⟩ := exists_pow_pow_eq_self_of_pow_eq_one p (l ^ c) hlc hcop z hzN
  have hgeo : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x :=
    (hin.ker g).2 (GeometricInertiaUnitRoots.inertGeo p hg)
  have hgz : th g z = z := hgeo z ⟨n1, hn1, hzn⟩
  have hgw : th g w = z * w := by rw [hz, div_mul_cancel₀ _ hw0]
  have hpow : ∀ k : ℕ, (th g ^ k) w = z ^ k * w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hgz, hgw, pow_succ]; ring
  have hze : z ^ ProPartExponent hl (max n0 c) = 1 := by
    have := hge
    rw [map_pow, hpow] at this
    exact mul_right_cancel₀ hw0 (this.trans (one_mul w).symm)
  have hz1 : z = 1 := by
    rw [← hze, pow_eq_pow_mod_of_pow_eq_one₇ hzN, proPartExponent_modEq_one hl (le_max_right n0 c),
      ← pow_eq_pow_mod_of_pow_eq_one₇ hzN, pow_one]
  rw [hgw, hz1, one_mul]

end InertiaImageFixesRoots
end G
end PadicSections
