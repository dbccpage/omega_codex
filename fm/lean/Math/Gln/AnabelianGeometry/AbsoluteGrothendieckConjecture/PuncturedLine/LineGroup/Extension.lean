import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.ProfiniteGroups

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
noncomputable section

theorem exists_extension_by_quotient_of_kernel {A G N : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [Group G] [TopologicalSpace G] [Group N] [TopologicalSpace N] [CompactSpace N]
    (r : A →* G) (j : N →* A) (I : Subgroup N) (G1 : Subgroup G) (hr : Continuous r) (hrs : Function.Surjective r)
    (hj : Continuous j) (hji : Function.Injective j) (hk : ∀ a : A, r a = 1 ↔ ∃ γ, j γ = a)
    (hI : IsClosed (I : Set N)) (hG : IsOpen (G1 : Set G))
    (hn : ∀ T : A, r T ∈ G1 → ∀ γ ∈ I, ∃ γ' ∈ I, j γ' = T * j γ * T⁻¹) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* G1) (π : N →* pr.ker),
      Continuous pr ∧ Function.Surjective pr ∧ Continuous π ∧ Function.Surjective π ∧ (∀ γ, π γ = 1 ↔ γ ∈ I) ∧
      ∀ e : E, ∃ T : A, r T = pr e ∧ ∀ γ γ' : N, j γ' = T * j γ * T⁻¹ → (π γ' : E) = e * π γ * e⁻¹ := by
  let A1 : Subgroup A := G1.comap r
  have hA1 : IsClosed (A1 : Set A) := Subgroup.isClosed_of_isOpen _ (hG.preimage hr)
  haveI : CompactSpace A1 := isCompact_iff_compactSpace.1 hA1.isCompact
  have hrj : ∀ γ, r (j γ) = 1 := fun γ => (hk _).2 ⟨γ, rfl⟩
  let j1 : N →* A1 := j.codRestrict A1 fun γ => by
    change r (j γ) ∈ G1
    rw [hrj]; exact G1.one_mem
  have hj1 : Continuous j1 := hj.subtype_mk _
  let J : Subgroup A1 := I.map j1
  haveI hJn : J.Normal := ⟨by
    rintro _ ⟨γ, hγ, rfl⟩ T
    obtain ⟨γ', h1, h2⟩ := hn T T.2 γ hγ
    exact ⟨γ', h1, Subtype.ext h2⟩⟩
  have hJ : IsClosed (J : Set A1) := (hI.isCompact.image hj1).isClosed
  haveI := hJ
  haveI := totallyDisconnected_quotient_of_isClosed J hJ
  let r1 : A1 →* G1 := (r.comp A1.subtype).codRestrict G1 fun a => a.2
  have hr1 : Continuous r1 := (hr.comp continuous_subtype_val).subtype_mk _
  have hle : J ≤ r1.ker := by
    rintro _ ⟨γ, _, rfl⟩
    exact Subtype.ext (hrj γ)
  let pr : A1 ⧸ J →* G1 := QuotientGroup.lift J r1 hle
  have hpr : ∀ a : A1, pr a = r1 a := fun a => rfl
  let π : N →* pr.ker := ((QuotientGroup.mk' J).comp j1).codRestrict pr.ker fun γ => Subtype.ext (hrj γ)
  have hπ : ∀ γ, (π γ : A1 ⧸ J) = (j1 γ : A1 ⧸ J) := fun γ => rfl
  refine ⟨A1 ⧸ J, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, pr, π,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (QuotientGroup.isQuotientMap_mk J).continuous_iff.2 hr1
  · intro σ
    obtain ⟨a, ha⟩ := hrs σ
    exact ⟨(⟨a, by change r a ∈ G1; rw [ha]; exact σ.2⟩ : A1), Subtype.ext ha⟩
  · exact (QuotientGroup.continuous_mk.comp hj1).subtype_mk _
  · rintro ⟨e, he⟩
    induction e using QuotientGroup.induction_on with | _ a => ?_
    obtain ⟨γ, hγ⟩ := (hk a).1 (congrArg Subtype.val he)
    refine ⟨γ, Subtype.ext ?_⟩
    rw [hπ, show j1 γ = a from Subtype.ext hγ]
  · intro γ
    rw [Subtype.ext_iff, hπ]
    change (j1 γ : A1 ⧸ J) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨γ', h1, h2⟩
      rwa [← hji (congrArg Subtype.val h2)]
    · exact fun h => ⟨γ, h, rfl⟩
  · intro e
    induction e using QuotientGroup.induction_on with | _ a => ?_
    refine ⟨a, rfl, fun γ γ' h => ?_⟩
    rw [hπ, hπ, show j1 γ' = a * j1 γ * a⁻¹ from Subtype.ext h]
    rfl

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
