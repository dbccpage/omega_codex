import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.TameInertiaParts
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProPrimePart
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.FromCharacters
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.InertiaAction

noncomputable section

namespace PadicSections
namespace G

theorem tameInertiaKummerRelation_holds : TameInertiaKummerRelation := by
  classical
  intro p _ F K' _ _ _ _ _ hK s hs b f hb0 hf0
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p := charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  have hS : IsFiniteFunctionFieldSetting p F K' (HE.Cl K') := ⟨Fact.out, inferInstance, inferInstance, hK, inferInstance⟩
  obtain ⟨h5, h5t⟩ := tameGeneratorOverFunctionField_holds₂ p F K' (HE.Cl K') hS
  obtain ⟨t, ht, hvt, hint⟩ := h5t s hs {b, f}
  obtain ⟨σ, hσI, hσE, hσp⟩ := (h5 s hs).1 {b, f} t ht hvt hint
  set E' := IntermediateField.adjoin K' ({a | IsFrobeniusPeriodicConstant p (HE.Cl K') a} ∪ (({b, f} : Finset (HE.Cl K')) : Set (HE.Cl K'))) with hE'
  have hbE : b ∈ E' := IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
  have hfE : f ∈ E' := IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
  have hcE : ∀ x ∈ HE.kSet (K := K') p, x ∈ E' := fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have ht0 : t ≠ 0 := by
    intro h0
    have := hσp 1 le_rfl (Nat.Prime.not_dvd_one Fact.out) t (pow_one t)
    rw [h0, map_zero, div_zero] at this
    exact zero_ne_one (this.pow_eq_one.symm.trans (pow_one _)).symm
  obtain ⟨u, hu⟩ := hint b hbE hb0
  obtain ⟨v, hv⟩ := hint f hfE hf0
  refine ⟨u, v, fun h => by rw [hu, h, zpow_zero], fun h => by rw [hv, h, zpow_zero], ?_⟩
  intro r hr hrp
  have hτI : HE.InertAt (ProPartAut hr σ) s := by
    have h := InertiaProPrimePart.tau_inert hr hσI
    exact ⟨fixesValuationSubring_iff.mp h.1, h.2⟩
  refine ⟨ProPartAut hr σ, hτI, (proL_iff_isProPrimeElement r _).mpr (InertiaProPrimePart.isProPrimeElement_proPartAut₂ hr σ), ?_⟩
  intro k
  have hn : 0 < r ^ k := pow_pos hr.pos k
  have hpn : ¬ p ∣ r ^ k := fun h =>
    hrp ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t hn
  have hy0 : y ≠ 0 := fun h0 => ht0 (by rw [← hy, h0, zero_pow hn.ne'])
  have hζ := hσp (r ^ k) hn hpn y hy
  have hζ0 : σ y / y ≠ 0 := hζ.ne_zero hn.ne'
  have hζk : σ y / y ∈ HE.kSet (K := K') p := ConstantMapPowerRelations.memOfRoot hn hpn hζ.pow_eq_one
  have hσζ : σ (σ y / y) = σ y / y := hσE _ (hcE _ hζk)
  have hσy : σ y = (σ y / y) ^ (1 : ℤ) * y := by rw [zpow_one, div_mul_cancel₀ _ hy0]
  have hτy := InertiaProPrimePart.tau_act hr hζ hσζ hσy
  rw [zpow_one] at hτy
  have hvt0 : s.valuation t ≠ 0 := by simpa using ht0
  have key : ∀ (x : HE.Cl K') (m : ℤ), x ∈ E' → s.valuation x = s.valuation t ^ m →
      ∀ w' : HE.Cl K', w' ^ (r ^ k) = x → x ≠ 0 →
        ProPartAut hr σ w' / w' = (σ y / y) ^ m := by
    intro x m hxE hxv w' hw' hx0
    have heE : x / t ^ m ∈ E' := div_mem hxE (zpow_mem ht m)
    have hev : s.valuation (x / t ^ m) = 1 := by
      rw [map_div₀, map_zpow₀, hxv, div_self (zpow_ne_zero _ hvt0)]
    have hσe : σ (x / t ^ m) = (σ y / y) ^ (0 : ℤ) * (x / t ^ m) := by
      rw [zpow_zero, one_mul]; exact hσE _ heE
    have hτe := InertiaProPrimePart.tau_act hr hζ hσζ hσe
    rw [zpow_zero, one_mul] at hτe
    have hw'0 : w' ≠ 0 := fun h0 => hx0 (by rw [← hw', h0, zero_pow hn.ne'])
    have hε : (w' / y ^ m) ^ (r ^ k) = x / t ^ m := by
      rw [div_pow, hw', ← zpow_natCast (y ^ m), ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, hy]
    have hτε := ConstantPowerLemmas.inertia_fixes_root_of_unit hτI hev hτe hn hpn hε
    have e : w' = (w' / y ^ m) * y ^ m := by field_simp
    calc ProPartAut hr σ w' / w'
        = (ProPartAut hr σ (w' / y ^ m) * (ProPartAut hr σ y) ^ m) / ((w' / y ^ m) * y ^ m) := by
          conv_lhs => rw [e]
          rw [map_mul, map_zpow₀]
      _ = (σ y / y) ^ m := by
          rw [hτε, hτy, mul_zpow]
          field_simp
  exact ⟨σ y / y, hζ, fun w' hw' => key b u hbE hu w' hw' hb0, fun w' hw' => key f v hfE hv w' hw' hf0⟩

theorem powerRelationAtFiniteHit_holds : PowerRelationAtFiniteHit :=
  powerRelationAtFiniteHit_of_tameInertia tameInertiaKummerRelation_holds tameInertiaMovesRoot_holds

theorem powerRelationAtInfiniteHit_holds : PowerRelationAtInfiniteHit :=
  powerRelationAtInfiniteHit_of_tameInertia tameInertiaKummerRelation_holds tameInertiaMovesRoot_holds

end G
end PadicSections
