import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Markings.FrobeniusCuspClasses
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.DensityStep
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.ConjugacyClassStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.OuterFrobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RigidLayers.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDatumAction

open B HR
open scoped Pointwise

private theorem conj_smul_map_subtype_eq {E : Type} [Group E] (F : Subgroup E) (Z : Subgroup F) (e : E) (f : F)
    (h : (fun z : F => e * (z : E) * e⁻¹) '' (Z : Set F) =
      (fun z : F => (f : E) * z * (f : E)⁻¹) '' (Z : Set F)) :
    MulAut.conj e • Z.map F.subtype = MulAut.conj (f : E) • Z.map F.subtype := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_pointwise_smul, Subgroup.coe_pointwise_smul, Subgroup.coe_map,
    ← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
  simpa [MulAut.smul_def, MulAut.conj_apply] using h

private theorem conj_smul_map_eq_of_conj_eq_on {E : Type} [Group E] (F : Subgroup E) (Z : Subgroup F) (e f : E)
    (h : ∀ x ∈ F, e * x * e⁻¹ = f * x * f⁻¹) :
    MulAut.conj e • Z.map F.subtype = MulAut.conj f • Z.map F.subtype := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_pointwise_smul, Subgroup.coe_pointwise_smul, Subgroup.coe_map,
    ← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro z _
  simp only [MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_subtype]
  exact h z z.2

theorem cuspClassesInvariant_holds : CuspClassesInvariant := by
  intro p l n g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy e i
  obtain ⟨hp, hl, hpl, -, hπc, hπs, hSf, hInn, hPLS, hDen, hFr⟩ := hy
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (HE.Cl K) p :=
    charP_of_injective_ringHom ((algebraMap K (HE.Cl K)).comp (algebraMap ka K)).injective p
  have : T2Space (HE.GK K) := krullTopology_t2
  have hkc : IsAlgClosed (kF (K := K) p) := LR.isAlgClosed_constantField₂ (K := K) (p := p)
  have hlk := LR.natCast_ne_zero_constantField (K := K) (p := p) l hp hl hpl
  obtain ⟨H, hHc, hKH, hHm⟩ := FamCut.kernelConjClassStabilizer_holds E (HE.GK K) π hπc
    (Subgroup.zpowers (c i)).topologicalClosure (Subgroup.isClosed_topologicalClosure _)
  have hdense : ∀ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) → N.Normal →
      ∀ q : HE.GK K, ∃ e ∈ H, q⁻¹ * π e ∈ N := by
    intro N hNo hNn q
    obtain ⟨u, hu, hbu, ph, m, hdeg, hfr, hqN⟩ := hDen.2.2 N hNo hNn q S₀ hSf
    obtain ⟨d, hdd, L, A, _, _, _, _, S, hC, al, hM, ph', hFb, hKS, e0, hFe, hR⟩ := hFr u hu
    have hdm : d = m := Nat.pow_right_injective hp.two_le (hdd.symm.trans hdeg)
    subst hdm
    have hB : twBase (kF (K := K) p) L A l := ⟨hkc, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
    have he0 : e0 ∈ H := by
      rw [hHm]
      obtain ⟨f, hf⟩ := FrobeniusKeepsCuspClass.keep hB π.normal_ker c S al hM ph' _ hFb hKS e0 hR i
      exact ⟨f, f.2, conj_smul_map_subtype_eq π.ker _ e0 f hf⟩
    have hw : HE.InertAt ((π e0)⁻¹ * ph) u := inertAt_inv_mul_of_frobenius₂ hFe hfr
    have hne : u ≠ ⊤ := fun h => hDen.1 (h ▸ hu)
    obtain ⟨e1, he1⟩ := hπs ((π e0)⁻¹ * ph)
    obtain ⟨f1, hf1, hconj⟩ := hInn u hne (hPLS u hu) e1 (he1 ▸ hw)
    have he1H : e1 ∈ H := by
      rw [hHm]
      exact ⟨f1, hf1, conj_smul_map_eq_of_conj_eq_on π.ker _ e1 f1 hconj⟩
    refine ⟨e0 * e1, H.mul_mem he0 he1H, ?_⟩
    rw [map_mul, he1, mul_inv_cancel_left]
    exact hqN
  have hHtop : H = ⊤ := FamCut.closedMeetsCosetsEqUniv_holds E (HE.GK K) π hπc hπs H hHc hKH hdense
  exact (hHm e).1 (hHtop ▸ Subgroup.mem_top e)

end FrobeniusDatumAction
end G
end PadicSections
