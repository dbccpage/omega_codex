import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.GaloisStatements

noncomputable section
namespace PadicSections
namespace G

open IntermediateField

variable {K : Type} [Field K]

theorem fixes_subextension_of_fixes_separable_part (E : IntermediateField K (HE.Cl K)) (σ : HE.GK K)
    (hσ : ∀ x ∈ E ⊓ separableClosure K (HE.Cl K), σ x = x) : ∀ x ∈ E, σ x = x := by
  intro x hx
  obtain ⟨q, hq⟩ := ExpChar.exists K
  have : ExpChar (HE.Cl K) q := expChar_of_injective_algebraMap (algebraMap K _).injective q
  have : ExpChar (separableClosure K (HE.Cl K)) q :=
    expChar_of_injective_algebraMap (algebraMap K _).injective q
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K (HE.Cl K)) q x
  have hmem : x ^ q ^ n ∈ E ⊓ separableClosure K (HE.Cl K) := by
    refine ⟨pow_mem hx _, ?_⟩
    rw [← hy]; exact y.2
  have h1 : σ (x ^ q ^ n) = x ^ q ^ n := hσ _ hmem
  rw [map_pow] at h1
  have h2 : (σ x - x) ^ q ^ n = 0 := by
    rw [sub_pow_expChar_pow, h1, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _ (expChar_pos (HE.Cl K) q).ne')).1 h2)

theorem krullClosedSubgroupSeparation_holds : KrullClosedSubgroupSeparation := by
  intro K _ N hN g hg
  set s : Set (HE.GK K) := {u | g * u ∉ N} with hs
  have hso : IsOpen s := hN.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have hs1 : s ∈ nhds (1 : HE.GK K) := hso.mem_nhds (by simpa [hs] using hg)
  obtain ⟨E, hEf, hEs⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) s).1 hs1
  set Es : IntermediateField K (HE.Cl K) := E ⊓ separableClosure K (HE.Cl K) with hEsd
  have : FiniteDimensional K Es := FiniteDimensional.of_injective
    (IntermediateField.inclusion (inf_le_left : Es ≤ E)).toLinearMap
    (IntermediateField.inclusion (inf_le_left : Es ≤ E)).injective
  have : Algebra.IsSeparable K Es := ⟨fun x => CompatibilityTheory.IsSeparable.of_algHom Es.val
    ((mem_separableClosure_iff).1 ((inf_le_right : Es ≤ _) x.2))⟩
  set M := normalClosure K Es (HE.Cl K) with hMd
  have hMsep : M ≤ separableClosure K (HE.Cl K) := by
    rw [hMd, normalClosure_def]
    refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    rw [mem_separableClosure_iff]
    have hx : IsSeparable K x := Algebra.IsSeparable.isSeparable K x
    unfold IsSeparable at *
    change (minpoly K (f x)).Separable
    rwa [minpoly.algHom_eq f f.injective]
  have : Algebra.IsSeparable K M := ⟨fun x => CompatibilityTheory.IsSeparable.of_algHom M.val
    ((mem_separableClosure_iff).1 (hMsep x.2))⟩
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K Es (HE.Cl K)
  have : IsGalois K M := ⟨⟩
  have hEsM : Es ≤ M := le_normalClosure Es
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := HE.Cl K) M
  have hr : ∀ (u : HE.GK K) (x : M), ((r u x : M) : HE.Cl K) = u x := fun u x =>
    AlgEquiv.restrictNormal_commutes u M x
  let Nb : Subgroup (M ≃ₐ[K] M) := N.map r
  have hgNb : r g ∉ Nb := by
    rintro ⟨n, hn, hng⟩
    have hu : g⁻¹ * n ∈ s := by
      apply hEs
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
      refine fixes_subextension_of_fixes_separable_part E _ fun x hx => ?_
      have hxM : x ∈ M := hEsM hx
      have h1 : (r n ⟨x, hxM⟩ : HE.Cl K) = (r g ⟨x, hxM⟩ : HE.Cl K) := by rw [hng]
      rw [hr, hr] at h1
      change g⁻¹ (n x) = x
      rw [h1]; exact g.symm_apply_apply x
    apply hu
    rw [mul_inv_cancel_left]; exact hn
  rw [← fixingSubgroup_fixedField Nb, IntermediateField.mem_fixingSubgroup_iff] at hgNb
  push Not at hgNb
  obtain ⟨x, hx, hgx⟩ := hgNb
  refine ⟨(x : HE.Cl K), mem_separableClosure_iff.1 (hMsep x.2), fun h hh => ?_, fun h => hgx ?_⟩
  · have h1 : (r h) x = x := (mem_fixedField_iff Nb x).1 hx (r h) ⟨h, hh, rfl⟩
    rw [← hr, h1]
  · exact Subtype.ext (by rw [hr]; exact h)

end G
end PadicSections
