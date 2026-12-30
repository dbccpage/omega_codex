import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.UnramifiedOutsideCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section

theorem isGalois_of_isAlgClosure_charZero {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosure K L] : IsGalois K L := by
  have : IsSepClosure K L := IsSepClosure.of_isAlgClosure_of_perfectField K L
  infer_instance
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}
variable {Ω : Type} [Field Ω] [Algebra KK Ω] [IsAlgClosure KK Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω] [IsScalarTower (Qb p) KK Ω] [Algebra (RatFunc ℚ_[p]) Ω]
  [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
variable [Algebra (RatFunc ℚ_[p]) KK] [IsScalarTower (RatFunc ℚ_[p]) KK Ω]


theorem action_fixes_ratFunc_padic (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hXK : algebraMap (RatFunc ℚ_[p]) KK RatFunc.X = t)
    (hCK : ∀ c : ℚ_[p], algebraMap (RatFunc ℚ_[p]) KK (RatFunc.C c) =
      algebraMap (Qb p) KK (algebraMap ℚ_[p] (Qb p) c)) (g : Gam pr p ι) (f : RatFunc ℚ_[p]) :
    ac g (algebraMap (RatFunc ℚ_[p]) KK f) = algebraMap (RatFunc ℚ_[p]) KK f := by
  have h := rat_ext ((ac g).toRingHom.comp (algebraMap (RatFunc ℚ_[p]) KK)) (algebraMap (RatFunc ℚ_[p]) KK)
    (by change ac g _ = _; rw [hXK]; exact hT.act_fixes_t g)
    (fun c ↦ by change ac g _ = _; rw [hCK, hT.semi, AlgEquiv.commutes])
  exact congrArg (fun φ ↦ φ f) h

theorem exists_inertia_lift_action (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hXK : algebraMap (RatFunc ℚ_[p]) KK RatFunc.X = t)
    (hCK : ∀ c : ℚ_[p], algebraMap (RatFunc ℚ_[p]) KK (RatFunc.C c) =
      algebraMap (Qb p) KK (algebraMap ℚ_[p] (Qb p) c)) {g : Gam pr p ι} (hg : (g : E × padicAbsGaloisGroup p).2 = 1)
    {O : ValuationSubring Ω} (hst : St pr p ι ac g (O.comap (algebraMap KK Ω))) :
    ∃ γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω, Ine ℚ_[p] O γ ∧ ∀ z : KK, γ (algebraMap KK Ω z) = algebraMap KK Ω (ac g z) := by
  have : CharZero KK := charZero_of_injective_algebraMap (algebraMap (Qb p) KK).injective
  have := isGalois_of_isAlgClosure_charZero (K := KK) (L := Ω)
  let Δ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (ac g)
  have hΔ : ∀ z : KK, Δ (algebraMap KK Ω z) = algebraMap KK Ω (ac g z) := fun z ↦
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (ac g) z
  have hΔs : ∀ z : KK, Δ.symm (algebraMap KK Ω z) = algebraMap KK Ω ((ac g).symm z) := fun z ↦ by
    rw [RingEquiv.symm_apply_eq, hΔ, RingEquiv.apply_symm_apply]
  let O2 : ValuationSubring Ω := O.comap (Δ.symm : Ω →+* Ω)
  have h2 : ∀ z : KK, algebraMap KK Ω z ∈ O2 ↔ algebraMap KK Ω z ∈ O := fun z ↦ by
    change Δ.symm (algebraMap KK Ω z) ∈ O ↔ _
    rw [hΔs]
    have h3 := hst ((ac g).symm z)
    rw [RingEquiv.apply_symm_apply] at h3
    exact h3
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois O2 O h2
  let Γ : Ω ≃+* Ω := Δ.trans δ.toRingEquiv
  have hΓ : ∀ z : KK, Γ (algebraMap KK Ω z) = algebraMap KK Ω (ac g z) := fun z ↦ by
    change δ (Δ (algebraMap KK Ω z)) = _
    rw [hΔ, δ.commutes]
  have hR : ∀ f : RatFunc ℚ_[p], Γ (algebraMap (RatFunc ℚ_[p]) Ω f) = algebraMap (RatFunc ℚ_[p]) Ω f := fun f ↦ by
    rw [IsScalarTower.algebraMap_apply (RatFunc ℚ_[p]) KK Ω, hΓ, action_fixes_ratFunc_padic hT hXK hCK]
  refine ⟨AlgEquiv.ofRingEquiv (f := Γ) hR, ⟨fun z hz ↦ ?_, fun z ↦ ?_⟩, hΓ⟩
  · obtain ⟨s, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic_padic hz
    change Γ _ = _
    rw [IsScalarTower.algebraMap_apply (Qb p) KK Ω, hΓ, hT.semi, hg]
    rfl
  · change z ∈ O ↔ δ (Δ z) ∈ O
    rw [← hδ]
    change z ∈ O ↔ Δ.symm (Δ z) ∈ O
    rw [RingEquiv.symm_apply_apply]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
