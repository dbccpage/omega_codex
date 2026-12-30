import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.KernelFieldStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.GaloisCorrespondence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] in
theorem trivAt_of_isHecke_empty (hB : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) {R : Type} [CommMonoid R]
    {ch : Ide ka K →* Rˣ} (hH : IsHecke ∅ ch) (x0 : B.HPlace ka K)
    (h1 : ch (piE pi (Finsupp.single x0 1)) = 1) : TrivAt x0 ch := by
  intro x hx
  obtain ⟨D, hD⟩ := hB _ ((x : B.HPlace ka K → Kˣ) x0).ne_zero
  have hy : ch (x * (piE pi (Finsupp.single x0 (D x0)))⁻¹) = 1 := by
    refine hH.2.2 _ (fun v => ?_) (fun v hv => absurd hv (Finset.notMem_empty v))
    by_cases hv : v = x0
    · subst hv
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, piE,
        Finsupp.single_eq_same, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
        map_mul, map_inv₀, map_zpow₀]
      rw [hD v _ (hpi v)]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (B.Voc_unif_ne_zero v (hpi v)))
    · simp [piE, Finsupp.single_apply, Ne.symm hv, hx v hv]
  have e : x = (x * (piE pi (Finsupp.single x0 (D x0)))⁻¹) * piE pi (Finsupp.single x0 (D x0)) := by
    group
  rw [e, map_mul, hy, one_mul, piE_single_eq_zpow, map_zpow, h1, one_zpow]

theorem cFPCut_of (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback) (hD1 : DegreeOnePlaceOfFrobeniusFixes) (hO : PullbackCharacterOrderDvd) : PrimePowerOrderReduction := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi x0 a hdeg ch hch hT0 et1 het1 hG1
  have : Fact p.Prime := ⟨hp⟩
  have : IsAlgClosure K (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  have : Normal K (HE.Cl K) := IsAlgClosure.normal K (HE.Cl K)
  have hHo : IsOpen ((et1.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := het1.1
  obtain ⟨E0, hE0f, hE0n, hE0s⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) _).1
    (hHo.mem_nhds et1.ker.one_mem)
  have : FiniteDimensional K E0 := hE0f
  have : Normal K E0 := hE0n
  have hE0 : E0.fixingSubgroup ≤ et1.ker := fun x hx => hE0s hx
  have hfd : FiniteDimensional K (separableFixedField et1.ker) :=
    separableFixedField_fd E0 hE0
  have hgal : IsGalois K (separableFixedField et1.ker) :=
    separableFixedField_galois (MonoidHom.normal_ker et1)
  have hfix : (separableFixedField et1.ker).fixingSubgroup = et1.ker := by
    apply le_antisymm (fixing_le E0 hE0)
    intro u hu
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (mem_sepFix.1 hx).1 u hu
  have hsep : Algebra.IsSeparable K (separableFixedField et1.ker) := hgal.to_isSeparable
  set K1 := separableFixedField et1.ker with hyp195
  obtain ⟨ka1, _, _, _, _, hK1⟩ := finiteExtensionIsFunctionField_holds p ka K hK K1 hfd
  have hB1 := base_holds ka1 K1 hK1
  choose t ht using hB1.1
  have ht0 : ∀ V, t V ≠ 0 := fun V h0 => B.Voc_unif_ne_zero V (ht V) (by rw [h0, map_zero])
  let pi1 : B.HPlace ka1 K1 → K1ˣ := fun V => Units.mk0 (t V) (ht0 V)
  have hpi1 : ∀ V, B.IsUnif V (pi1 V : K1) := fun V => ht V
  have hch0 : ch (piE pi (Finsupp.single x0 1)) = 1 :=
    hT0 _ (fun w hw => by simp [piE, Finsupp.single_apply, Ne.symm hw])
  have hFH : ∀ F, IsFrobeniusOverPlace x0 F → F ∈ K1.fixingSubgroup := by
    intro F hF
    rw [hfix, MonoidHom.mem_ker, hG1.2.2 x0 (Finset.notMem_empty x0) F hF]
    simp [hch0]
  obtain ⟨x1, hx1, hx1o⟩ := hD1 p hp ka K hK x0 hdeg K1 hfd hFH ka1 hK1
  obtain ⟨ch1, hH1, hrel, -, -⟩ := hSourceGaloisDataForLargePrimes l p hp hlp ka K hK pi hpi K1 hfd hsep ka1 hK1 pi1 hpi1
    ∅ ∅ (fun w => by simp) ch hch.1
  have hm := hO l p hp hlp ka K hK pi hpi K1 hfd ka1 hK1 pi1 hpi1 ch ch1 hH1 hrel (p ^ a) et1
    hfix.symm hG1
  have hv1 : ch1 (piE pi1 (Finsupp.single x1 1)) = 1 := by
    obtain ⟨r, -, hr⟩ := hrel x1 (Finset.notMem_empty _) x0 hx1o
    have hr' : ch1 (piE pi1 (Finsupp.single x1 1)) = ch (piE pi (Finsupp.single x0 1)) ^ r := hr
    rw [hr', hch0, one_pow]
  exact ⟨K1, hfd, hfix, ka1, inferInstance, inferInstance, inferInstance, inferInstance, hK1, pi1,
    hpi1, x1, hx1, ch1, ⟨hH1, hm⟩, trivAt_of_isHecke_empty hB1.2.2.2.2.1 pi1 hpi1 hH1 x1 hv1, hrel⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
