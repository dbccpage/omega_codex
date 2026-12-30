import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.QuotientMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.ValuationRingsConstants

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
variable [CompactSpace E] (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hc : Continuous pr)
  (hs : Function.Surjective (prG pr p ι)) (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t)

theorem lineAutGroupElement_snd_eq_one {γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω} (hγ : ∀ z : Ω, IsAlgebraic ℚ_[p] z → γ z = z) :
    ((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).2 = 1 := by
  ext s
  apply (algebraMap (Qb p) KK).injective
  apply (algebraMap KK Ω).injective
  rw [← hT.semi, ← lineAutGroupElement_spec hT hc hs hX γ, ← IsScalarTower.algebraMap_apply,
    hγ _ ((Algebra.IsAlgebraic.isAlgebraic s : IsAlgebraic ℚ_[p] s).algebraMap),
    IsScalarTower.algebraMap_apply (Qb p) KK Ω]
  rfl

theorem lineAutGroupElement_stabilises_comap {γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω} {O : ValuationSubring Ω} (hγ : ∀ z : Ω, z ∈ O ↔ γ z ∈ O) :
    St pr p ι ac (lineAutGroupElement hT hc hs hX γ) (O.comap (algebraMap KK Ω)) := fun z ↦ by
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hγ, lineAutGroupElement_spec hT hc hs hX γ]

theorem cn_comap_of_padic_mem {O : ValuationSubring Ω} (hO : ∀ c : ℚ_[p], algebraMap ℚ_[p] Ω c ∈ O) :
    ContainsConstants p (O.comap (algebraMap KK Ω)) := fun s ↦ by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact algebraMap_padicClosure_mem O hO s

variable [N.Normal]

theorem lineGroupToQuotient_inertia_eq_one (O : ValuationSubring Ω) (a : Ω) (ha : IsPlaceOverPoint ℚ_[p] O a)
    (hy : ∀ c : Fin (m + 2), a ≠ algebraMap ℚ_[p] Ω (y c)) (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (hγ : Ine ℚ_[p] O γ) :
    lineGroupToQuotient hT hc hs hX γ = 1 := by
  obtain ⟨a0, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic_padic ha.1
  have h2 := lineAutGroupElement_snd_eq_one hT hc hs hX hγ.1
  have hN := hT.unr (O.comap (algebraMap KK Ω)) a0 (cn_comap_of_padic_mem ha.2.1) ?_ ?_ _ h2 (lineAutGroupElement_stabilises_comap hT hc hs hX hγ.2)
  · rw [lineGroupToQuotient_apply]
    exact (QuotientGroup.eq_one_iff _).2 hN
  · rw [mem_nonunits_comap_iff₂, map_sub, ← IsScalarTower.algebraMap_apply, ← hX]
    exact ha.2.2
  · intro c hc'
    apply hy c
    rw [hc', ← IsScalarTower.algebraMap_apply]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
