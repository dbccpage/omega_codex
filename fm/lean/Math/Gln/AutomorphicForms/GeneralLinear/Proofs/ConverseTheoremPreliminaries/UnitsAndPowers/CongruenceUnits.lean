import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.RootsOfUnity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.ComplexConjugation

open NumberField IsDedekindDomain

namespace GeneralLinearForms.Proofs₂.UnitRootOfUnityCongruence
open GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.ChevalleySUnitCongruence → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.NumberFieldPlaces.St_q3 → GeneralLinearForms.ConverseTheoremPreliminaries.St_unit := by
  intro hchev hup hq3 k _ _ _ K _ _ _ _ hrank
  classical
  have : Algebra.IsQuadraticExtension k K := ⟨hrank⟩
  obtain ⟨T0, -, hT0⟩ := hchev k ∅ 1 one_pos
  obtain ⟨hS', hunder, -⟩ := hup k K
  obtain ⟨T0', hT0'⟩ := hS' T0
  obtain ⟨T3, h3, -⟩ := hq3 K ((3 : ℕ) : 𝓞 K) (Nat.cast_ne_zero.mpr (by norm_num))
  obtain ⟨T5, h5, -⟩ := hq3 K ((5 : ℕ) : 𝓞 K) (Nat.cast_ne_zero.mpr (by norm_num))
  refine ⟨T0' ∪ T3 ∪ T5, ?_⟩
  have hcl : ∀ P ∈ T0' ∪ T3 ∪ T5, cp P ∈ T0' ∪ T3 ∪ T5 := by
    intro P hP
    simp only [Finset.mem_union] at hP ⊢
    rcases hP with (hP | hP) | hP
    · left; left; rw [hT0', under_cp_eq_under k]; exact (hT0' P).mp hP
    · left; right; rw [h3, mem_conjPrime_iff, map_natCast]; exact (h3 P).mp hP
    · right; rw [h5, mem_conjPrime_iff, map_natCast]; exact (h5 P).mp hP
  intro x hx hT
  have hxv : ∀ v : Pl K, v.valuation K x = 1 := fun v => hx.2 v (by simp)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := K) (x := x) (h := fun v => (hxv v).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := K) (x := x⁻¹)
    (h := fun v => by rw [map_inv₀, hxv v, inv_one])
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx.1]
  let u : (𝓞 K)ˣ := ⟨a, b, hab, by rw [mul_comm]; exact hab⟩
  have hcong : ∀ P ∈ T0' ∪ T3 ∪ T5, Ideal.Quotient.mk P.asIdeal a = 1 := by
    intro P hP
    have h := hT P hP
    rw [← ha, ← map_one (algebraMap (𝓞 K) K), ← map_sub,
      HeightOneSpectrum.valuation_lt_one_iff_mem] at h
    rw [← map_one (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq]; exact h
  have hcongc : ∀ P ∈ T0' ∪ T3 ∪ T5, Ideal.Quotient.mk P.asIdeal (cc a) = 1 := by
    intro P hP
    have h := hcong (cp P) (hcl P hP)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h ⊢
    rw [mem_conjPrime_iff, map_sub, map_one] at h; exact h
  set ζ := IsCMField.unitsMulComplexConjInv K u with hζdef
  have hζval : ((ζ : (𝓞 K)ˣ) : 𝓞 K) * cc a = a := by
    have e1 : ((IsCMField.unitsComplexConj K u : (𝓞 K)ˣ) : 𝓞 K) = cc a := rfl
    have e2 : ((ζ : (𝓞 K)ˣ) : 𝓞 K) = (u : 𝓞 K) * (((IsCMField.unitsComplexConj K u)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := rfl
    rw [e2, mul_assoc, ← e1, Units.inv_mul, mul_one]
  have hζP : ∀ P ∈ T0' ∪ T3 ∪ T5, Ideal.Quotient.mk P.asIdeal ((ζ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    intro P hP
    have := congrArg (Ideal.Quotient.mk P.asIdeal) hζval
    rw [map_mul, hcongc P hP, hcong P hP, mul_one] at this
    exact this
  obtain ⟨P3, hP3⟩ := exists_over (K := K) 3 (by norm_num)
  obtain ⟨P5, hP5⟩ := exists_over (K := K) 5 (by norm_num)
  have hP3T : P3 ∈ T0' ∪ T3 ∪ T5 := Finset.mem_union_left _ (Finset.mem_union_right _ ((h3 P3).mpr hP3))
  have hP5T : P5 ∈ T0' ∪ T3 ∪ T5 := Finset.mem_union_right _ ((h5 P5).mpr hP5)
  have hζ1 : (ζ : (𝓞 K)ˣ) = 1 :=
    rootOfUnity_eq_one_of_mod_three_five (ζ : (𝓞 K)ˣ) ((CommGroup.mem_torsion _).mp ζ.2) P3.asIdeal P5.asIdeal hP3 hP5
      (hζP P3 hP3T) (hζP P5 hP5T)
  have hfix : cc a = a := by
    rw [hζ1, Units.val_one, one_mul] at hζval; exact hζval
  have hxc : IsCMField.complexConj K x = x := by
    rw [← ha]
    have := congrArg (fun z : 𝓞 K => (z : K)) hfix
    exact this
  have hxK : x ∈ maximalRealSubfield K := (IsCMField.complexConj_eq_self_iff K x).mp hxc
  set y0 := (CMExtension.equivMaximalRealSubfield k K).symm ⟨x, hxK⟩ with hyp523
  have hy0 : algebraMap k K y0 = x := by
    rw [hyp523, CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply]; rfl
  have hi1 : IsIntegral ℤ y0 := (isIntegral_algebraMap_iff (B := K)).mp
    (by rw [hy0, ← ha]; exact RingOfIntegers.isIntegral_coe a)
  have hi2 : IsIntegral ℤ y0⁻¹ := (isIntegral_algebraMap_iff (B := K)).mp
    (by rw [map_inv₀, hy0, ← hb]; exact RingOfIntegers.isIntegral_coe b)
  let r : 𝓞 k := ⟨y0, hi1⟩
  let r' : 𝓞 k := ⟨y0⁻¹, hi2⟩
  have hyp525 : y0 ≠ 0 := by intro h; apply hx.1; rw [← hy0, h, map_zero]
  have hrr : r * r' = 1 := RingOfIntegers.ext (by
    change y0 * y0⁻¹ = 1
    exact mul_inv_cancel₀ hyp525)
  have hr : algebraMap (𝓞 k) k r = y0 := rfl
  have hSU : GeneralLinearForms.ConverseTheoremPreliminaries.SU (∅ : Finset (Pl k)) y0 := by
    refine ⟨hyp525, fun v _ => ?_⟩
    rw [← hr, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hm
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm ⟨⟨r, r', hrr, by rw [mul_comm]; exact hrr⟩, rfl⟩)
  have har : a = algebraMap (𝓞 k) (𝓞 K) r := RingOfIntegers.ext (by
    rw [GeneralLinearForms.Proofs₂.TowerIntegers.coe_algebraMap]
    change (a : K) = algebraMap k K y0
    rw [hy0, ← ha])
  have hcong0 : ∀ v ∈ T0, v.valuation k (y0 - 1) < 1 := by
    intro v hv
    obtain ⟨W, hW⟩ := hunder v
    have hWT : W ∈ T0' ∪ T3 ∪ T5 :=
      Finset.mem_union_left _ (Finset.mem_union_left _ ((hT0' W).mpr (hW ▸ hv)))
    have h1 := hcong W hWT
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h1
    have hmem : r - 1 ∈ v.asIdeal := by
      rw [← hW]
      change algebraMap (𝓞 k) (𝓞 K) (r - 1) ∈ W.asIdeal
      rw [map_sub, map_one, ← har]; exact h1
    have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := k) v (r - 1)).mpr hmem
    exact this
  obtain ⟨⟨z, hz⟩, -⟩ := hT0 y0 hSU hcong0
  refine ⟨z, ?_⟩
  rw [← hy0, hz, map_mul, sq]

end GeneralLinearForms.Proofs₂.UnitRootOfUnityCongruence
