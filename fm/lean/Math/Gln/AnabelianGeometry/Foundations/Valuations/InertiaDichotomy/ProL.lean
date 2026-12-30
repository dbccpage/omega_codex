import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.ActiveCaseStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.InvariantCharacter

noncomputable section

namespace PadicSections
namespace G

open HE

theorem isProfinitePow_ofNat_pow {G : Type} [Group G] [TopologicalSpace G] (x : G) (n : ℕ) :
    IsProfinitePow x (ProfiniteInteger.ofNat n) (x ^ n) := by
  intro N _ hN
  exact ⟨n, rfl, by simp [N.one_mem]⟩

theorem partnerIsProL_holds : PartnerIsProL := by
  intro p l _ K _ D io ch m t e1 MD hC g hg hgl x hx N hN
  obtain ⟨hCC, h01, -⟩ := hC.2.1
  have := h01.isProfinite₂.1
  have := h01.isProfinite₂.2.1
  obtain ⟨N0, hN0n, hN0o, hN0le⟩ := exists_open_normal_le_of_isOpen₂ N hN
  have := hN0n
  obtain ⟨N'', ⟨hN''o, _⟩, hC1⟩ := h01.C1 N0 hN0o
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp hN''o
  have h1V : (1 : GK K) ∈ V := by
    have h1 : (1 : (D.Km m).fixingSubgroup) ∈ (N'' : Set (D.Km m).fixingSubgroup) := N''.one_mem
    rw [← hV] at h1
    exact h1
  obtain ⟨E, hEf, hEV⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) V).mp (hVo.mem_nhds h1V)
  have := hEf
  obtain ⟨a, ha⟩ := hgl E.fixingSubgroup E.fixingSubgroup_isOpen
  refine ⟨a, hN0le ?_⟩
  let g' : (D.Km m).fixingSubgroup := ⟨g, hg⟩
  have hg'x : (g', x) ∈ MD.CC := by rw [hCC]; exact hx
  have hpow : (g' ^ (l ^ a), x ^ (l ^ a)) ∈ MD.CC :=
    h01.pow _ _ _ _ (ProfiniteInteger.ofNat (l ^ a)) hg'x (isProfinitePow_ofNat_pow _ _) (isProfinitePow_ofNat_pow _ _)
  have hmem : g' ^ (l ^ a) ∈ N'' := by
    have hv : ((g' ^ (l ^ a) : (D.Km m).fixingSubgroup) : GK K) ∈ V := by
      apply hEV
      simpa [g'] using ha
    rw [← SetLike.mem_coe, ← hV]
    exact hv
  exact PrimaryElementsModSubgroup.inN h01 N0 N'' hC1 _ _ hmem hpow

end G
end PadicSections

end
