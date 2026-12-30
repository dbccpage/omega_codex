import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.FiniteFieldModel
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.FrobeniusFiniteOrbits
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

private theorem divisibility_of_mem_closureConstantField_aux (p : ℕ) [Fact p.Prime] (c : HE.Cl (RatFunc (ZMod p)))
    (hc : c ∈ ClosureConstantField (K := RatFunc (ZMod p)) p) : c ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  rw [closureConstantField_eq_algebraicClosure (Fact.out : p.Prime)] at hc
  exact (mem_kSet_iff_isAlgebraic (Fact.out : p.Prime) c).2 (mem_algebraicClosure_iff.1 hc)

theorem nonconstant_not_prime_power_power : NonconstantNotPrimePowerPower := by
  intro p l _ hl L' hkz hfin z hz hzk
  have hL : ClosureConstantField (K := RatFunc (ZMod p)) p ≤ L'.toSubfield :=
    Subfield.closure_le.mpr fun x hx => hkz (IntermediateField.subset_adjoin _ _ hx)
  let := SubfieldInclusionAlgebra hL
  obtain ⟨hac, hfun, -⟩ := finiteExtensionHasFrobenius_holds p L' hkz hfin hL
  have := hac
  obtain ⟨-, hU, hDiv, hL0, -, -, -⟩ :=
    PadicSections.V.CBaseT_base (ClosureConstantField (K := RatFunc (ZMod p)) p) L'.toSubfield hfun
  have hz0 : (⟨z, hz⟩ : L'.toSubfield) ≠ 0 := by
    intro h0
    apply hzk
    have : z = 0 := congrArg Subtype.val h0
    exact ⟨1, le_rfl, by rw [this, pow_one, zero_pow (Fact.out : p.Prime).ne_zero]⟩
  have hex : ∃ V : B.HPlace (ClosureConstantField (K := RatFunc (ZMod p)) p) L'.toSubfield,
      V.1.valuation (⟨z, hz⟩ : L'.toSubfield) ≠ 1 := by
    by_contra hno
    push Not at hno
    have hmem : (⟨z, hz⟩ : L'.toSubfield) ∈ B.LSp (0 : B.HDiv (ClosureConstantField (K := RatFunc (ZMod p)) p) L'.toSubfield) :=
      Submodule.subset_span (fun V t _ => by rw [hno V]; simp)
    have h1mem : (1 : L'.toSubfield) ∈ B.LSp (0 : B.HDiv (ClosureConstantField (K := RatFunc (ZMod p)) p) L'.toSubfield) :=
      Submodule.subset_span (fun V t _ => by simp)
    let : Module (ClosureConstantField (K := RatFunc (ZMod p)) p) ↥(B.LSp (0 : B.HDiv (ClosureConstantField (K := RatFunc (ZMod p)) p) L'.toSubfield)) :=
      Submodule.module _
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1mem⟩ : B.LSp _)
      (fun h => one_ne_zero (congrArg Subtype.val h))).mp hL0 ⟨_, hmem⟩
    have hc' : c • (1 : L'.toSubfield) = ⟨z, hz⟩ := congrArg Subtype.val hc
    rw [Algebra.smul_def, mul_one] at hc'
    have hzc : z = (c : HE.Cl (RatFunc (ZMod p))) := (congrArg Subtype.val hc').symm
    exact hzk (hzc ▸ divisibility_of_mem_closureConstantField_aux p _ c.2)
  obtain ⟨V, hV⟩ := hex
  obtain ⟨π, hπ⟩ := hU V
  obtain ⟨D, hD⟩ := hDiv _ hz0
  have hDV : D V ≠ 0 := fun h0 => hV (by rw [hD V π hπ, h0, zpow_zero])
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (D V).natAbs < l ^ m := ⟨_, Nat.lt_pow_self hl.one_lt⟩
  refine ⟨m, fun v hv he => ?_⟩
  have hvv : (⟨v, hv⟩ : L'.toSubfield) ^ (l ^ m) = ⟨z, hz⟩ := Subtype.ext (by simpa using he)
  have hv0 : (⟨v, hv⟩ : L'.toSubfield) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_pos hl.pos m).ne'] at hvv
    exact hz0 hvv.symm
  obtain ⟨E, hE⟩ := hDiv _ hv0
  have h1 := hD V π hπ
  rw [← hvv, map_pow, hE V π hπ, ← zpow_natCast, ← zpow_mul] at h1
  have hπ0 : V.1.valuation π ≠ 0 := B.Voc_unif_ne_zero V hπ
  have hinj : E V * ((l ^ m : ℕ) : ℤ) = D V :=
    zpow_right_injective₀ (zero_lt_iff.mpr hπ0) hπ.1.ne h1
  have hdvd : l ^ m ∣ (D V).natAbs := by
    rw [← hinj, Int.natAbs_mul, Int.natAbs_natCast]
    exact Dvd.intro_left _ rfl
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hDV) hdvd) (not_le.mpr hm)

end G
end PadicSections
