import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.TameInertiaParts
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProPrimePart
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.FromCharacters
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace TameInertiaOnLine

theorem iI {C : Type} [Field C] {g : HE.GK C} {w : ValuationSubring (HE.Cl C)} :
    HE.InertAt g w ↔ IsInertiaElement (g : GaloisClosureAutGroup C (HE.Cl C)) w := by
  unfold IsInertiaElement HE.InertAt
  rw [fixesValuationSubring_iff]

theorem fix_constantExtension_of_fix_constants {p : ℕ} [Fact p.Prime] [CharP (HE.Cl (RatFunc (ZMod p))) p]
    {g : HE.GK (RatFunc (ZMod p))} {W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))}
    (hg : HE.InertAt g W) : ∀ x ∈ HE.kz (F := ZMod p) p, g x = x := by
  intro x hx
  have hle : HE.kz (F := ZMod p) p ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    unfold HE.kz
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have h1 : g y = y := ConstantPowerLemmas.inertK (p := p) hg hy
    have hs : g ∈ MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) y := by
      rw [MulAction.mem_stabilizer_iff]; exact h1
    have := (MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) y).zpow_mem hs n
    rw [MulAction.mem_stabilizer_iff] at this
    exact this
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) g (Subgroup.mem_zpowers g)

theorem pz {A : Type} [Field A] (z : A) (n : ℤ) (m : ℕ) : (z ^ n) ^ m = (z ^ m) ^ n := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

end TameInertiaOnLine
end G
end PadicSections

namespace PadicSections
namespace G
namespace TameInertiaOnLine

theorem dvdCut {l N0 e m' c : ℕ} (hl : l.Prime) (hm : ¬ l ∣ m')
    (h : l ^ (N0 + e) ∣ c * (l ^ e * m')) : l ^ N0 ∣ c := by
  have h2 : l ^ N0 * l ^ e ∣ (c * m') * l ^ e := by
    rw [← pow_add]; rw [show c * m' * l ^ e = c * (l ^ e * m') by ring]; exact h
  have h3 : l ^ N0 ∣ c * m' := Nat.dvd_of_mul_dvd_mul_right (pow_pos hl.pos e) h2
  have hc : Nat.Coprime (l ^ N0) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hm)
  exact hc.dvd_of_dvd_mul_right h3

theorem main : TameInertiaMovesRoot := by
  intro p l _ hl hpl g W hg hg1 hgI h hh h0 hv
  by_contra H
  push Not at H
  have : Fact l.Prime := ⟨hl⟩
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hS : IsFiniteFunctionFieldSetting p (ZMod p) (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) :=
    ⟨Fact.out, inferInstance, inferInstance, ratFunc_isFunctionField p, inferInstance⟩
  have hW : W ≠ ⊤ := by
    rintro rfl
    exact hv (TameInertiaPowerRelation.valOne ⊤ h0 (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
  have hpn : ∀ k : ℕ, ¬ p ∣ l ^ k := fun k hd =>
    hpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 ((Fact.out : p.Prime).dvd_of_dvd_pow hd))
  have hlk : ∀ k : ℕ, 0 < l ^ k := fun k => pow_pos hl.pos k
  obtain ⟨τ, t, sN, ζ, hτI, hτR, hτK⟩ := InertiaProPrimePart.tameKummerElementOfPrime_holds p (ZMod p) (RatFunc (ZMod p))
    (HE.Cl (RatFunc (ZMod p))) l hl hS (Ne.symm hpl) W hW
  obtain ⟨ht0, -, hsN⟩ := id hτK
  have hgR : IsProPrimeElement l (g : GaloisClosureAutGroup (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) :=
    (proL_iff_isProPrimeElement l g).mp hg
  obtain ⟨w, hwI, -, b, hb⟩ := proInertiaConjugacyOfFunctionField_holds p (ZMod p) (RatFunc (ZMod p))
    (HE.Cl (RatFunc (ZMod p))) l hS (Ne.symm hpl) W hW τ t sN ζ hτI hτR hτK g (iI.mp hgI) hgR
  have hwI' : HE.InertAt w W := iI.mpr hwI
  have hτI' : HE.InertAt τ W := iI.mpr hτI
  obtain ⟨hN5, hN5t⟩ := tameGeneratorOverFunctionField_holds₂ p (ZMod p) (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) hS
  obtain ⟨t', -, -, ht'v⟩ := hN5t W hW ∅
  have hkzle : HE.kz (F := ZMod p) p ≤ IntermediateField.adjoin (RatFunc (ZMod p))
      ({a | IsFrobeniusPeriodicConstant p (HE.Cl (RatFunc (ZMod p))) a} ∪
        ((∅ : Finset (HE.Cl (RatFunc (ZMod p)))) : Set (HE.Cl (RatFunc (ZMod p))))) :=
    IntermediateField.adjoin.mono _ _ _ (fun x hx => Or.inl hx)
  set T : HE.Cl (RatFunc (ZMod p)) := algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) t
    with hTdef
  have hTk : T ∈ HE.kz (F := ZMod p) p := (HE.kz (F := ZMod p) p).algebraMap_mem t
  have hT0 : T ≠ 0 := by
    rw [hTdef]; exact (map_ne_zero (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))))).mpr ht0
  obtain ⟨n1, hn1⟩ := ht'v h (hkzle hh) h0
  obtain ⟨n2, hn2⟩ := ht'v T (hkzle hTk) hT0
  have hn10 : n1 ≠ 0 := by
    rintro rfl; exact hv (by rw [hn1, zpow_zero])
  set u : HE.Cl (RatFunc (ZMod p)) := h ^ n2 / T ^ n1 with hudef
  have hu0 : u ≠ 0 := div_ne_zero (zpow_ne_zero _ h0) (zpow_ne_zero _ hT0)
  have huv : W.valuation u = 1 := by
    have e1 : W.valuation T ^ n1 = W.valuation h ^ n2 := by
      rw [hn1, hn2, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [hudef, map_div₀, map_zpow₀, map_zpow₀, e1]
    exact div_self (zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr h0))
  have huk : u ∈ HE.kz (F := ZMod p) p :=
    div_mem (zpow_mem hh _) (zpow_mem hTk _)
  have hgu : g u = u := fix_constantExtension_of_fix_constants hgI u huk
  have key : ∀ N : ℕ, ζ N ^ (((PadicInt.appr b N : ℕ) : ℤ) * n1) = 1 := by
    intro N
    obtain ⟨hs1, hz1, hs2⟩ := hsN N
    set y := w⁻¹ (sN N) with hy
    have hyT : y ^ (l ^ N) = T := by
      rw [hy, ← map_pow, hs1]
      exact AlgEquiv.commutes _ t
    have hy0 : y ≠ 0 := fun e => hT0 (by rw [← hyT, e, zero_pow (hlk N).ne'])
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq h (hlk N)
    have hz0 : z ≠ 0 := fun e => h0 (by rw [← hz, e, zero_pow (hlk N).ne'])
    have hgz : g z = z := H N z hz
    set v := z ^ n2 / y ^ n1 with hvdef
    have hvu : v ^ (l ^ N) = u := by
      rw [hvdef, div_pow, pz, pz, hz, hyT]
    have hgv : g v = v := ConstantPowerLemmas.inertia_fixes_root_of_unit (p := p) hgI huv hgu (hlk N) (hpn N) hvu
    have hyn : y ^ n1 = z ^ n2 / v := by
      rw [hvdef]; field_simp
    have hgyn : (g y) ^ n1 = y ^ n1 := by
      rw [← map_zpow₀, hyn, map_div₀, map_zpow₀, hgz, hgv]
    set ρ := g y / y with hρ
    have hρn : ρ ^ n1 = 1 := by rw [hρ, div_zpow, hgyn, div_self (zpow_ne_zero _ hy0)]
    have hρl : ρ ^ (l ^ N) = 1 := by
      rw [hρ, div_pow, ← map_pow, hyT]
      rw [show g T = T from AlgEquiv.commutes _ t, div_self hT0]
    have hρk : ρ ∈ HE.kSet (K := RatFunc (ZMod p)) p := ConstantMapPowerRelations.memOfRoot (hlk N) (hpn N) hρl
    have hwρ : w ρ = ρ := ConstantPowerLemmas.inertK (p := p) hwI' hρk
    have hζk : ζ N ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
      ConstantMapPowerRelations.memOfRoot (hlk N) (hpn N) hz1.pow_eq_one
    have hτζ : τ (ζ N) = ζ N := ConstantPowerLemmas.inertK (p := p) hτI' hζk
    have hτj : ∀ j : ℕ, (τ ^ j) (sN N) = ζ N ^ j * sN N := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hτζ, hs2]; ring
    have hfix : (τ ^ (l ^ N)) (sN N) = sN N := by rw [hτj, hz1.pow_eq_one, one_mul]
    have e1 := hb N (sN N) hfix
    have e2 : (w * g * w⁻¹) (sN N) = ρ * sN N := by
      show w (g y) = ρ * sN N
      have : g y = ρ * y := by rw [hρ, div_mul_cancel₀ _ hy0]
      rw [this, map_mul, hwρ, hy]
      congr 1
      exact w.apply_symm_apply (sN N)
    have hsN0 : sN N ≠ 0 := fun e => hT0 (by rw [← hs1, e, zero_pow (hlk N).ne'])
    rw [e2, hτj] at e1
    have e3 : ρ = ζ N ^ (PadicInt.appr b N) := mul_right_cancel₀ hsN0 e1
    rw [zpow_mul, zpow_natCast, ← e3, hρn]
  obtain ⟨e, m', hm', he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn10) l hl.one_lt.ne'
  have hg' : ∀ a, (w * g * w⁻¹) a = a := by
    intro a
    obtain ⟨N0, hN0⟩ := hτR a
    have hfa := isProPrimeElement_up hN0 (N0 + e) (Nat.le_add_right _ _)
    rw [hb (N0 + e) a hfa]
    have hd := (hsN (N0 + e)).2.1.zpow_eq_one_iff_dvd _ |>.mp (key (N0 + e))
    have hd2 : l ^ (N0 + e) ∣ PadicInt.appr b (N0 + e) * (l ^ e * m') := by
      have := Int.natAbs_dvd_natAbs.mpr hd
      rw [Int.natAbs_mul, Int.natAbs_natCast, he] at this
      simpa using this
    obtain ⟨q, hq⟩ := dvdCut hl hm' hd2
    rw [hq, pow_mul]
    have hfq : ∀ j : ℕ, ((τ ^ (l ^ N0)) ^ j) a = a := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, hN0, ih]
    exact hfq q
  apply hg1
  have h1 : w * g * w⁻¹ = 1 := AlgEquiv.ext hg'
  have := congrArg (fun x => w⁻¹ * x * w) h1
  simpa [mul_assoc] using this

end TameInertiaOnLine

theorem tameInertiaMovesRoot_holds : TameInertiaMovesRoot := TameInertiaOnLine.main

end G
end PadicSections
