import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.ClassMapInjective

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B HE

variable {K : Type} [Field K] {L : Subfield (Cl K)} {k : Type} [Field k] [Algebra k L]
  {p n : ℕ} {S : Subfield (Cl K)}

theorem KummerClassHypotheses.onto (H : KummerClassHypotheses (L := L) k p n S) (x : PicardZero k L) (hx : n • x = 0) :
    ∃ χ : GK K → Cl K, IsUnramifiedGeometricCharacter n L χ ∧ KummerDivisorClass (L := L) k n χ = x := by
  obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at hx
  obtain ⟨f, hf, hfD⟩ := hx
  have hfD' : IsDivOf k L f (n • D) := by simpa using hfD
  have hn0 : 0 < n := H.hn
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (f : Cl K) hn0
  have hf0 : (f : Cl K) ≠ 0 := fun h0 => hf (Subtype.ext (by simpa using h0))
  have ha0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hα
    exact hf0 hα.symm
  have hgn : ∀ g ∈ GeometricGroupOfSubfield L, (g α * α⁻¹) ^ n = 1 := by
    intro g hg
    rw [mul_pow, ← map_pow, hα, hg _ f.2, inv_pow, hα, mul_inv_cancel₀ hf0]
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd H.hp).mpr H.hpn
  have hgS : ∀ g ∈ GeometricGroupOfSubfield L, g α * α⁻¹ ∈ S := by
    intro g hg
    exact H.hS _ (frobenius_exists_pow_prime_pow_eq_self_of_pow_eq_one H.hp hn0 hcop _ (hgn g hg))
  have hgα : ∀ g : GK K, g α = (g α * α⁻¹) * α := by
    intro g
    rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
  have hr : IsCharKummerDatum k n (fun g => g α * α⁻¹) f α D := ⟨hf, hα, fun g _ => hgα g, hfD'⟩
  refine ⟨fun g => g α * α⁻¹, ⟨?_, hgn, ?_, ?_⟩, kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr hD⟩
  · intro g hg h hh
    simp only
    have e := hgα h
    rw [AlgEquiv.mul_apply]
    conv_lhs => rw [e]
    rw [map_mul, hg _ (H.hSL (hgS h hh))]
    ring
  · let F := IntermediateField.adjoin K ({α} : Set (Cl K))
    have : FiniteDimensional K F :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) α)
    refine ⟨F.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen F, fun g hgN _ => ?_⟩
    have : g α = α := (IntermediateField.mem_fixingSubgroup_iff F g).mp hgN α
      (IntermediateField.mem_adjoin_simple_self K α)
    simp only
    rw [this, mul_inv_cancel₀ ha0]
  · intro w hw g hg hi
    have := (H.unr f hf α hα).mpr ⟨D, hfD'⟩ w hw g hg hi
    simp only
    rw [this, mul_inv_cancel₀ ha0]

theorem KummerClassHypotheses.compat {m : ℕ} (H : KummerClassHypotheses (L := L) k p n S) (H' : KummerClassHypotheses (L := L) k p (n * m) S)
    {χ : GK K → Cl K} (hχ : IsUnramifiedGeometricCharacter (n * m) L χ) :
    KummerDivisorClass (L := L) k n (fun g => χ g ^ m) = m • KummerDivisorClass (L := L) k (n * m) χ := by
  obtain ⟨f, α, D, hr, hD⟩ := H'.rep_ex hχ
  have hr2 : IsCharKummerDatum k n (fun g => χ g ^ m) f (α ^ m) (m • D) := by
    refine ⟨hr.1, ?_, ?_, ?_⟩
    · rw [← pow_mul, mul_comm, hr.2.1]
    · intro g hg
      rw [map_pow, hr.2.2.1 g hg, mul_pow]
    · rw [smul_smul]; exact hr.2.2.2
  rw [kummerDivisorClass_spec H.hn H.hdiv H.uniq H.fix hr2 (AddSubgroup.nsmul_mem _ hD m),
    kummerDivisorClass_spec H'.hn H'.hdiv H'.uniq H'.fix hr hD, ← QuotientAddGroup.mk_nsmul]
  rfl

end G
end PadicSections

end
