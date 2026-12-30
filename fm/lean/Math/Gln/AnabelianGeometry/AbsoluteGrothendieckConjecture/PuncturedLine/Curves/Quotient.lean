import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.CompactGroupQuotient

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem isOpen_map_padicAbsGaloisGroup₂ (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hs : Function.Surjective π)
    {EU : Subgroup E} (ho : IsOpen (EU : Set E)) :
    IsOpen ((EU.map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  have hcl : IsClosed ((EU.map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact ((EU.isClosed_of_isOpen ho).isCompact.image (continuous_subtype_val.comp hπ)).isClosed
  have : Finite (E ⧸ EU) := Subgroup.quotient_finite_of_isOpen EU ho
  have : EU.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (EU ⊔ (Γ.subtype.comp π).ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (padicAbsGaloisGroup p ⧸ Γ) := Subgroup.quotient_finite_of_isOpen Γ hΓ
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (Γ.subtype.comp π).range.FiniteIndex := Subgroup.finiteIndex_of_le (H := Γ) fun σ hσ => by
    obtain ⟨e, he⟩ := hs ⟨σ, hσ⟩
    exact ⟨e, congrArg Subtype.val he⟩
  have : (EU.map (Γ.subtype.comp π)).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl

theorem exists_quotient_extension_of_openSubgroup (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hs : Function.Surjective π)
    {U : Subgroup π.ker} {F1 : Type} [Group F1] [TopologicalSpace F1] {q : U →* F1} (hq : Up p U q)
    (hc : IsClosed (QuotientKernel q : Set π.ker)) (hn : ∀ (e : E), ∀ u ∈ QuotientKernel q, MulAut.conjNormal e u ∈ QuotientKernel q)
    {EU : Subgroup E} (ho : IsOpen (EU : Set E)) (hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) :
    ∃ (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1) (_ : IsTopologicalGroup E1)
      (_ : CompactSpace E1) (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1) (π1 : E1 →* Γ1) (Q : EU →* E1)
      (q1 : U →* π1.ker), Quo p π U EU π1 Q q1 ∧ ∀ e : EU, Q e = 1 → ∃ f ∈ QuotientKernel q, (f : E) = e := by
  have := TowerChain.as_cpt p hπ
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen ho).isCompact
  let N : Subgroup EU := ((QuotientKernel q).map π.ker.subtype).comap EU.subtype
  have : N.Normal := ⟨fun a ha e => by
    obtain ⟨f, hf, h⟩ := ha
    refine ⟨_, hn e f hf, ?_⟩
    change (e : E) * f * (e : E)⁻¹ = (e : E) * a * (e : E)⁻¹
    rw [show (f : E) = a from h]⟩
  have hN : IsClosed (N : Set EU) :=
    (hc.isCompact.image continuous_subtype_val).isClosed.preimage continuous_subtype_val
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ N hN
  let Γ1 : Subgroup (padicAbsGaloisGroup p) := EU.map (Γ.subtype.comp π)
  let π0 : EU →* Γ1 := ((Γ.subtype.comp π).comp EU.subtype).codRestrict _ fun e => ⟨e, e.2, rfl⟩
  have h0 : Continuous π0 := (continuous_subtype_val.comp (hπ.comp continuous_subtype_val)).subtype_mk _
  let π1 : EU ⧸ N →* Γ1 := QuotientGroup.lift N π0 fun a ha => by
    obtain ⟨f, -, h⟩ := ha
    refine Subtype.ext ?_
    change ((π a : Γ) : padicAbsGaloisGroup p) = 1
    rw [← show (f : E) = a from h, show π f = 1 from f.2]
    rfl
  let i : U →* EU := (π.ker.subtype.comp U.subtype).codRestrict _ fun u => (hm _).2 u.2
  let q1 : U →* π1.ker := ((QuotientGroup.mk' N).comp i).codRestrict _ fun u => Subtype.ext (by
    change ((π (u : π.ker) : Γ) : padicAbsGaloisGroup p) = 1
    rw [show π (u : π.ker) = 1 from (u : π.ker).2]
    rfl)
  refine ⟨Γ1, EU ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π1,
    QuotientGroup.mk' N, q1, ⟨ho, hm, isOpen_map_padicAbsGaloisGroup₂ hΓ hπ hs ho, (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 h0,
      fun σ => ?_, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective N, fun _ => rfl,
      fun u e he => congrArg (QuotientGroup.mk' N) (Subtype.ext he), (QuotientGroup.continuous_mk.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _, fun z => ?_,
      fun u => Iff.trans ?_ (hq.2.2 u)⟩, fun e he => (QuotientGroup.eq_one_iff e).1 he⟩
  · obtain ⟨e, he, h⟩ := σ.2
    exact ⟨(⟨e, he⟩ : EU), Subtype.ext h⟩
  · obtain ⟨e, he⟩ := QuotientGroup.mk'_surjective N z
    have h1 : π1 (QuotientGroup.mk' N e) = 1 := by rw [he]; exact z.2
    let f : π.ker := ⟨e, Subtype.ext (show ((π e : Γ) : padicAbsGaloisGroup p) = 1 from congrArg (fun σ : Γ1 => (σ : padicAbsGaloisGroup p)) h1)⟩
    exact ⟨⟨f, (hm f).1 e.2⟩, Subtype.ext he⟩
  · rw [← Malnormality.coe_mem_quotientKernel_iff (q := q), Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff (i u)).trans (Subgroup.mem_map_iff_mem Subtype.val_injective)

end
end AbsoluteGrothendieck.PuncturedLineGroup.Cv
