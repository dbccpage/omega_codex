import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinAllFields.EF

section
variable {p : ℕ} [Fact p.Prime] (K : PField p)

def normOne : Subgroup Kˣ where
  carrier := {u | ‖(u : K)‖ = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, norm_mul] at *
    rw [ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, norm_inv] at *
    rw [ha, inv_one]

theorem isCompact_normOne [FiniteDimensional ℚ_[p] K] : IsCompact (normOne K : Set Kˣ) := by
  have := FiniteDimensional.proper ℚ_[p] K
  show IsCompact {u : Kˣ | ‖(u : K)‖ = 1}
  simp only [← mem_sphere_zero_iff_norm]
  exact Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere (0 : K) 1) fun x h =>
    ⟨.mk0 x (ne_zero_of_mem_unit_sphere ⟨x, h⟩), rfl⟩

end

theorem edge_of_alone {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]
    {G Q : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    [CommGroup Q] [TopologicalSpace Q] [IsFiniteZpModule p Q] [IsMulTorsionFree Q] [T2Space Q]
    {E₀ : Edge p G} {S₀ : Vec.Site K E₀} (al : An.IsAlone S₀)
    (f : Q →ₜ* G) (π : Kˣ →ₜ* Q) (h : ∀ x, f (π x) = S₀.π x) :
    ∃ (E : Edge p Q) (S : Vec.Site K E), E.ℓ = E₀.ℓ.comp f ∧ S.π = π ∧ An.IsAlone S := by
  let D : Subgroup Q := (normOne K).map π.toMonoidHom
  have memD : ∀ x : Kˣ, ‖(x : K)‖ = 1 → π x ∈ D := fun x hx => Subgroup.mem_map.2 ⟨x, hx, rfl⟩
  have toE : ∀ d ∈ D, f d ∈ E₀.D := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hd
    show f (π x) ∈ E₀.D
    rw [h]
    exact S₀.mem x hx
  let F : D →* E₀.D := (f.toMonoidHom.comp D.subtype).codRestrict E₀.D fun d => toE d.1 d.2
  have Fc : Continuous F := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro ⟨d, hd⟩ e
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hd
    have e' : f (π x) = 1 := congrArg Subtype.val e
    rw [h] at e'
    have fo : IsOfFinOrder (π x) := MonoidHom.isOfFinOrder π.toMonoidHom (al.inj x hx e')
    have : π x = 1 := by
      by_contra ne
      exact not_isOfFinOrder_of_isMulTorsionFree ne fo
    exact Subtype.ext this
  have surj : Function.Surjective F := by
    rintro ⟨g, hg⟩
    obtain ⟨x, hx, e⟩ := al.onto g hg
    refine ⟨⟨π x, memD x hx⟩, Subtype.ext ?_⟩
    show f (π x) = g
    rw [h, e]
  have : CompactSpace D := by
    refine (isCompact_iff_compactSpace (s := (D : Set Q))).1 ?_
    show IsCompact (π.toMonoidHom '' (normOne K : Set Kˣ))
    exact (isCompact_normOne K).image π.continuous
  let hm : D ≃ₜ E₀.D := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj, surj⟩) Fc
  let e : D ≃ₜ* E₀.D :=
    { MulEquiv.ofBijective F ⟨inj, surj⟩ with
      continuous_toFun := Fc
      continuous_invFun := hm.symm.continuous }
  have hZ : IsFiniteZpModule p D := IsFiniteZpModule.of_equiv e
  obtain ⟨x₀, hx₀, e₀⟩ := al.onto E₀.γ E₀.γ_mem
  let E : Edge p Q :=
    { ℓ := E₀.ℓ.comp f
      D := D
      zpFinite := hZ
      γ := π x₀
      γ_mem := memD x₀ hx₀
      ℓ_γ := by
        show E₀.ℓ (f (π x₀)) ≠ 1
        rw [h, e₀]
        exact E₀.ℓ_γ
      norm_le := by
        intro d hd
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hd
        show ‖(E₀.ℓ (f (π x))).toAdd‖ ≤ ‖(E₀.ℓ (f (π x₀))).toAdd‖
        rw [h, h, e₀]
        exact E₀.norm_le _ (S₀.mem x hx) }
  let S : Vec.Site K E :=
    { π := π
      mem := memD
      ker := by
        intro x hx
        show E₀.ℓ (f (π x)) = 1 ↔ _
        rw [h]
        exact S₀.ker x hx }
  refine ⟨E, S, rfl, rfl, ⟨fun x hx e => al.inj x hx ?_, fun g hg => ?_⟩⟩
  · show S₀.π x = 1
    rw [← h]
    exact (congrArg f e).trans (map_one f)
  · obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hg
    exact ⟨x, hx, rfl⟩

end ArtinAllFieldsProofs.RetractionTameTwist
