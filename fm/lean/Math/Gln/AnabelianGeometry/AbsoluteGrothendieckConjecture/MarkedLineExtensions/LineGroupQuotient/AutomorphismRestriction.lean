import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.EmbeddingsOverLine

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}

theorem rat_ext {K L : Type} [Field K] [Field L] (f g : RatFunc K →+* L) (hX : f RatFunc.X = g RatFunc.X)
    (hC : ∀ c : K, f (RatFunc.C c) = g (RatFunc.C c)) : f = g := by
  have hp : f.comp (algebraMap (Polynomial K) (RatFunc K)) = g.comp (algebraMap (Polynomial K) (RatFunc K)) := by
    apply Polynomial.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, RatFunc.algebraMap_C]; exact hC c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]; exact hX
  ext q
  rw [← RatFunc.num_div_denom q, map_div₀, map_div₀]
  have h1 := congrArg (fun φ ↦ φ q.num) hp
  have h2 := congrArg (fun φ ↦ φ q.denom) hp
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2]

variable {Ω : Type} [Field Ω] [Algebra KK Ω] [IsAlgClosure KK Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω] [IsScalarTower (Qb p) KK Ω] [Algebra (RatFunc ℚ_[p]) Ω]
  [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]

theorem exists_action_eq_restriction (hT : IsGaloisFieldOverLine pr x p ι N ac t y) [CompactSpace E] (hc : Continuous pr)
    (hs : Function.Surjective (prG pr p ι))
    (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t) (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) :
    ∃ g : Gam pr p ι, ∀ z : KK, γ (algebraMap KK Ω z) = algebraMap KK Ω (ac g z) := by
  let τ : padicAbsGaloisGroup p := (γ.restrictScalars ℚ_[p]).restrictNormal (Qb p)
  have hτ : ∀ s : Qb p, algebraMap (Qb p) Ω (τ s) = γ (algebraMap (Qb p) Ω s) := fun s ↦
    AlgEquiv.restrictNormal_commutes _ _ s
  obtain ⟨g0, hg0⟩ := hs τ
  have hg0' : (g0 : E × padicAbsGaloisGroup p).2 = τ := hg0
  let Δ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (ac g0)
  have hΔ : ∀ z : KK, Δ (algebraMap KK Ω z) = algebraMap KK Ω (ac g0 z) := fun z ↦
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (ac g0) z
  let φ : KK →+* Ω := Δ.symm.toRingHom.comp (γ.toRingEquiv.toRingHom.comp (algebraMap KK Ω))
  have hφ : ∀ z ∈ (Qb p)⟮t⟯, φ z = algebraMap KK Ω z := by
    intro z hz
    have h := ringHom_eq_on_adjoin_simple (t := t) (γ.toRingEquiv.toRingHom.comp (algebraMap KK Ω))
      (Δ.toRingHom.comp (algebraMap KK Ω)) (fun s ↦ ?_) ?_ hz
    · change Δ.symm (γ (algebraMap KK Ω z)) = _
      change γ (algebraMap KK Ω z) = Δ (algebraMap KK Ω z) at h
      rw [h, Δ.symm_apply_apply]
    · change γ (algebraMap KK Ω (algebraMap (Qb p) KK s)) = Δ (algebraMap KK Ω (algebraMap (Qb p) KK s))
      rw [hΔ, hT.semi, hg0']
      simp only [← IsScalarTower.algebraMap_apply]
      rw [hτ]
    · change γ (algebraMap KK Ω t) = Δ (algebraMap KK Ω t)
      rw [hΔ, hT.act_fixes_t, ← hX]
      exact γ.commutes _
  obtain ⟨h, -, hh⟩ := exists_embedding_eq_comp_action hT hc (algebraMap KK Ω) φ hφ
  refine ⟨g0 * h, fun z ↦ ?_⟩
  have h1 : Δ.symm (γ (algebraMap KK Ω z)) = algebraMap KK Ω (ac h z) := hh z
  calc γ (algebraMap KK Ω z) = Δ (Δ.symm (γ (algebraMap KK Ω z))) := (Δ.apply_symm_apply _).symm
    _ = Δ (algebraMap KK Ω (ac h z)) := by rw [h1]
    _ = algebraMap KK Ω (ac g0 (ac h z)) := hΔ _
    _ = algebraMap KK Ω (ac (g0 * h) z) := by rw [map_mul]; rfl

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
