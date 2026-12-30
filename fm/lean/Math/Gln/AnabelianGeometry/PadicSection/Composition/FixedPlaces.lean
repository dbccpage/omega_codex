import Gln.AnabelianGeometry.PadicSection.Basic.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Curve
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

namespace SectionFixedPlaces
variable {p : ℕ} [Fact p.Prime] {X : Curve p} {S : X.Cover}
  {ι : AlgebraicClosure X.k →ₐ[X.k] X.universalCover}
  {s : (AlgebraicClosure X.k ≃ₐ[X.k] AlgebraicClosure X.k) →ₜ*
    (X.universalCover ≃ₐ[X.F] X.universalCover)}

variable (s) in
theorem exists_fixedField : ∃ S : X.Cover, ∀ σ : X.Galois,
    σ ∈ S.fixingSubgroup ↔ ∃ γ, ∀ f : X.universalCover, σ f = s γ f := by
  let H : ClosedSubgroup X.Galois :=
    ⟨s.toMonoidHom.range.comap (AlgEquiv.restrictNormalHom X.universalCover),
      (isCompact_range s.continuous).isClosed.preimage
        (InfiniteGalois.restrictNormalHom_continuous X.universalCover)⟩
  refine ⟨.fixedField H.1, fun σ => ?_⟩
  rw [InfiniteGalois.fixingSubgroup_fixedField H]
  refine exists_congr fun γ => AlgEquiv.ext_iff.trans (forall_congr' fun f => ?_)
  rw [Subtype.ext_iff, AlgEquiv.restrictNormalHom_apply]
  exact eq_comm

theorem exists_lift (g : X.universalCover ≃ₐ[X.F] X.universalCover) :
    ∃ σ : X.Galois, ∀ f : X.universalCover, σ f = g f :=
  ⟨g.liftNormal X.Ω, g.liftNormal_commutes X.Ω⟩

variable (hs : ∀ γ a, s γ (ι a) = ι (γ a))
  (hS : ∀ σ : X.Galois, σ ∈ S.fixingSubgroup ↔ ∃ γ, ∀ f : X.universalCover, σ f = s γ f)

include hs hS in
theorem isSection_fixedField : X.IsSection S := by
  let j : AlgebraicClosure X.k →ₐ[X.k] X.Ω := (X.universalCover.val.restrictScalars X.k).comp ι
  refine ⟨eq_bot_iff.2 (inf_geometric_le_iff.2 fun a haS ha => mem_iff_forall_fixed.2 fun σ _ => ?_),
    le_antisymm (sup_le ?_ X.geometric_le_universalCover) ?_⟩
  · obtain ⟨b, rfl⟩ := ha.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) j
    obtain ⟨τ, hτ⟩ := exists_lift (s (pr X.F j σ))
    calc σ (j b) = j (pr X.F j σ b) := (ι_pr j σ b).symm
      _ = τ (j b) := ((hτ (ι b)).trans (congrArg Subtype.val (hs _ b))).symm
      _ = j b := (hS τ).2 ⟨_, hτ⟩ ⟨_, haS⟩
  · exact le_iff_fixingSubgroup_le.2 fun σ hσ => (hS σ).2 ⟨1, fun f => by rw [map_one]; exact hσ f⟩
  · refine le_iff_fixingSubgroup_le.2 fun σ hσ f => ?_
    rw [mem_fixingSubgroup_sup, hS, mem_fixingSubgroup_geometric] at hσ
    obtain ⟨⟨γ, hγ⟩, hσ⟩ := hσ
    obtain rfl : γ = 1 := AlgEquiv.ext fun b => j.injective <|
      ((hγ (ι b)).trans (congrArg Subtype.val (hs γ b))).symm.trans
        (hσ _ ((Algebra.IsAlgebraic.isAlgebraic b).algHom j))
    exact (hγ f).trans (by rw [map_one]; rfl)

include hs hS in
theorem isRational_fixedField_iff (z : ValuationSubring X.Ω) : X.IsRational S z ↔
    IsPlace X.k (z.comap (algebraMap X.universalCover X.Ω)) ∧
      ∀ γ (f : X.universalCover), (s γ f).1 ∈ z ↔ f.1 ∈ z := by
  have : IsScalarTower X.k X.universalCover X.Ω := .of_algebraMap_eq fun _ => rfl
  rw [isRational_iff_isGaloisFixed, isPlace_comap_iff, IsGaloisFixed, (isSection_fixedField hs hS).sup]
  refine and_congr_right' ⟨fun h γ f => ?_, fun h σ hσ f hf => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_lift (s γ)
    rw [← h σ ((hS σ).2 ⟨γ, hσ⟩) _ (s γ f).2, ← hσ, apply_mem_smul]
  · obtain ⟨γ, hγ⟩ := (hS σ⁻¹).1 (inv_mem hσ)
    rw [← h γ ⟨f, hf⟩, ← hγ]
    exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem

theorem existsUnique_fixed_place
    (h : ∀ S, X.IsSection S → ∃ z, X.IsRational S z ∧ ∀ w, X.IsRational S w → w ∈ X.fibre S z)
    (U : X.Cover) (hU : U = X.universalCover) (ι : AlgebraicClosure X.k →ₐ[X.k] U)
    (s : (AlgebraicClosure X.k ≃ₐ[X.k] AlgebraicClosure X.k) →ₜ* (U ≃ₐ[X.F] U))
    (hs : ∀ γ a, s γ (ι a) = ι (γ a)) :
    ∃! w : ValuationSubring U, IsPlace X.k w ∧ ∀ γ f, s γ f ∈ w ↔ f ∈ w := by
  subst hU
  obtain ⟨S, hS⟩ := exists_fixedField s
  have hsec := isSection_fixedField hs hS
  obtain ⟨z, hz, hu⟩ := h S hsec
  refine ⟨_, (isRational_fixedField_iff hs hS z).1 hz, fun w hw => ?_⟩
  obtain ⟨w, rfl⟩ := exists_comap_eq (E := X.Ω) w
  rw [← mem_fibre_iff_comap, ← hsec.sup, hz.isGaloisFixed.fibre_eq]
  exact hu w ((isRational_fixedField_iff hs hS w).2 hw)

end SectionFixedPlaces

end MainClauses.AnabelianReciprocity.PadicSection.Curve
