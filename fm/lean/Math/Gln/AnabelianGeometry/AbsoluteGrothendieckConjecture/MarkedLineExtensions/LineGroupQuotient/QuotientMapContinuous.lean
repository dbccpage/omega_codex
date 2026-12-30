import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.QuotientMap

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}
variable {Ω : Type} [Field Ω] [Algebra KK Ω] [IsAlgClosure KK Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω] [IsScalarTower (Qb p) KK Ω] [Algebra (RatFunc ℚ_[p]) Ω]
  [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
variable [CompactSpace E] [N.Normal] [IsAlgClosure (RatFunc ℚ_[p]) Ω]

theorem continuous_lineGroupToQuotient (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hc : Continuous pr) (hs : Function.Surjective (prG pr p ι))
    (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t) : Continuous (lineGroupToQuotient hT hc hs hX) := by
  have := gam_cpt pr ι hc
  have : Algebra.IsAlgebraic (RatFunc ℚ_[p]) Ω := IsAlgClosure.isAlgebraic
  apply continuous_of_continuousAt_one
  refine Filter.tendsto_def.2 fun V hV ↦ ?_
  rw [map_one] at hV
  set W := interior ((QuotientGroup.mk : E → E ⧸ N) ⁻¹' V) with hW
  have hNW : ∀ n ∈ N, n ∈ W := by
    intro n hn
    rw [hW, mem_interior_iff_mem_nhds]
    apply (QuotientGroup.continuous_mk.continuousAt (x := n)).preimage_mem_nhds
    rw [(QuotientGroup.eq_one_iff n).2 hn]
    exact hV
  let C : Set (Gam pr p ι) := {g | (g : E × padicAbsGaloisGroup p).1 ∉ W}
  have hC : IsCompact C :=
    (isOpen_interior.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val)).isCompact
  let U : KK → Set (Gam pr p ι) := fun z ↦ {g | ac g z ≠ z}
  have hU : ∀ z, IsOpen (U z) := fun z ↦
    (isClosed_eq_of_isLocallyConstant (isLocallyConstant_fieldAction hT z) (IsLocallyConstant.const z)).isOpen_compl
  have hcov : C ⊆ ⋃ z, U z := by
    intro g hg
    by_contra hne
    have hne' : ∀ z, ac g z = z := fun z ↦ by
      by_contra h
      exact hne (Set.mem_iUnion.2 ⟨z, h⟩)
    have h2 : (g : E × padicAbsGaloisGroup p).2 = 1 := AlgEquiv.ext fun s ↦
      (algebraMap (Qb p) KK).injective (by rw [← hT.semi, hne']; rfl)
    have h1 : ac g = 1 := RingEquiv.ext hne'
    exact hg (hNW _ ((hT.ker g h2).1 h1))
  obtain ⟨u, hu⟩ := hC.elim_finite_subcover U hU hcov
  have hO : IsOpen (⋂ z ∈ u, {γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω | γ (algebraMap KK Ω z) = algebraMap KK Ω z}) :=
    isOpen_biInter_finset fun z _ ↦ stabilizer_isOpen_of_isIntegral (K := RatFunc ℚ_[p]) (algebraMap KK Ω z)
  refine Filter.mem_of_superset (hO.mem_nhds ?_) ?_
  · simp only [Set.mem_iInter]
    intro z _
    rfl
  · intro γ hγ
    simp only [Set.mem_iInter] at hγ
    have hg : lineAutGroupElement hT hc hs hX γ ∉ C := by
      intro hgC
      obtain ⟨z, hz, hz2⟩ := Set.mem_iUnion₂.1 (hu hgC)
      apply hz2
      apply (algebraMap KK Ω).injective
      rw [← lineAutGroupElement_spec, hγ z hz]
    have h3 : ((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).1 ∈ W := not_not.1 hg
    show lineGroupToQuotient hT hc hs hX γ ∈ V
    rw [lineGroupToQuotient_apply]
    exact (interior_subset (s := (QuotientGroup.mk : E → E ⧸ N) ⁻¹' V) h3 :)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
