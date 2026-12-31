import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.ContinuousSection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.CuspMalnormal
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.DescentThroughFilledPoint
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.ProfiniteQuotient

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

open B HR MultiplicityOne₂ GenusOneFreeBasis

theorem filledCuspSectionWitnessDescent_holds : FilledCuspSectionWitnessDescent := by
  intro l hl m n K _ S E _ _ _ _ _ _ π c hπc hπs hInn hKp hWt σ hσ i₀ hi₀
  have : T2Space (HE.GK K) := krullTopology_t2
  set N : Subgroup E :=
    (Subgroup.normalClosure ((fun j => (c j : E)) '' {j | j ∉ Set.range σ})).topologicalClosure with hN
  have hNn : N.Normal := Subgroup.is_normal_topologicalClosure _
  have hNc : IsClosed (N : Set E) := Subgroup.isClosed_topologicalClosure _
  have := totallyDisconnectedSpace_quotient_of_isClosed₃ N hNc
  have hFc : IsClosed (π.ker : Set E) := by
    have : (π.ker : Set E) = π ⁻¹' {1} := by ext x; simp
    rw [this]; exact isClosed_singleton.preimage hπc
  have hNle : N ≤ π.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hFc
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, -, rfl⟩
    exact (c j).2
  let q : E →* E ⧸ N := QuotientGroup.mk' N
  have hqc : Continuous q := QuotientGroup.continuous_mk
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hqk : q.ker = N := QuotientGroup.ker_mk' N
  let π' : E ⧸ N →* HE.GK K := QuotientGroup.lift N π hNle
  have hπq : π'.comp q = π := MonoidHom.ext fun x => rfl
  have hπ'c : Continuous π' := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 hπc
  have hπq' : ∀ x, π' (q x) = π x := fun x => rfl
  let c' : Fin m → π'.ker := fun j => ⟨q (c (σ j)), by rw [MonoidHom.mem_ker, hπq']; exact (c (σ j)).2⟩
  have hc' : ∀ j, (c' j : E ⧸ N) = q (c (σ j)) := fun j => rfl
  have hFF : ∀ x' ∈ π'.ker, ∃ x ∈ π.ker, q x = x' := by
    intro x' hx'
    obtain ⟨x, rfl⟩ := hqs x'
    refine ⟨x, ?_, rfl⟩
    rw [MonoidHom.mem_ker, ← hπq']; exact hx'
  obtain ⟨g₀, C₀, S₀, lab₀, Q₀, al₀, ph₀, e₀, -, hW₀, -⟩ := hWt
  obtain ⟨hmal, hne⟩ := cuspGroup_malnormal_and_nontrivial π c C₀ S₀ lab₀ Q₀ al₀ ph₀ e₀ hW₀ i₀
  have hin := mem_cuspGroup_of_mem_cuspGroupNormalizer π c i₀ hmal hne
  have hqZ : ∀ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i₀, q (z : E) = 1 := by
    have hcN : (c i₀ : π.ker) ∈ N.comap π.ker.subtype :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i₀, hi₀, rfl⟩)
    have hle : GenusZeroNumberField.KernelMarkedClosure π.ker c i₀ ≤ N.comap π.ker.subtype :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hcN) (hNc.preimage continuous_subtype_val)
    intro z hz
    rw [← MonoidHom.mem_ker, hqk]
    exact hle hz
  obtain ⟨s, hsc, hsπ, hsN⟩ := exists_continuous_section_of_cuspGroupNormalizer π hπc hπs c i₀ hKp hin q hqc hqZ π' hπ'c hπq'
  refine ⟨E ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    q, π', c', s, hπ'c, hqs, hπq, ?_, ⟨hsc, hsπ, ?_⟩, fun e he => hsN e he, ?_⟩
  · intro u hu hb e' hi
    obtain ⟨e, rfl⟩ := hqs e'
    obtain ⟨f, hf, hfx⟩ := hInn u hu hb e (by rwa [hπq'] at hi)
    refine ⟨q f, by rw [MonoidHom.mem_ker, hπq']; exact hf, fun x' hx' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hFF x' hx'
    simp only [← map_mul, ← map_inv, hfx x hx]
  · intro u hu hb g hg x' hx'
    obtain ⟨e₀', rfl⟩ := hπs g
    obtain ⟨f₁, hf₁⟩ := exists_inv_mul_mem_cuspGroupNormalizer π c i₀ hKp e₀'
    have hπe : π ((f₁ : E)⁻¹ * e₀') = π e₀' := by
      rw [map_mul, map_inv, show π (f₁ : E) = 1 from f₁.2, inv_one, one_mul]
    rw [← hπe] at hg ⊢
    rw [hsN _ hf₁]
    set e := (f₁ : E)⁻¹ * e₀'
    obtain ⟨f, hf, hfx⟩ := hInn u hu hb e hg
    have hfN : f ∈ cuspGroupNormalizer π c i₀ := by
      intro x
      have : MulAut.conjNormal f x = MulAut.conjNormal e x :=
        Subtype.ext (by rw [coe_conjNormal_ker, coe_conjNormal_ker]; exact (hfx x x.2).symm)
      rw [this]; exact hf₁ x
    have hqf : q f = 1 := hqZ ⟨f, hf⟩ (hin ⟨f, hf⟩ hfN)
    obtain ⟨x, hx, rfl⟩ := hFF x' hx'
    calc q e * q x = q (e * x * e⁻¹) * q e := by simp only [map_mul, map_inv, inv_mul_cancel_right]
      _ = q (f * x * f⁻¹) * q e := by rw [hfx x hx]
      _ = q x * q e := by simp only [map_mul, map_inv, hqf, inv_one, mul_one, one_mul]
  · intro C lab Q al ph e hW hS
    exact witness_descends_through_filled_point π hπc c hKp σ hσ q hqc hqs hqk π' hπq c' hc' i₀ s hsN C lab Q al ph e hW hS

end PadicSections.G.Kal
