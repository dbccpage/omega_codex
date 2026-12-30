import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.NearbyRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.FiniteGaloisExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_primitive_element_FF0 (S : gaussFieldSetting p CC) (E : IntermediateField S.FF0 CC)
    [FiniteDimensional S.FF0 E] :
    ∃ x0 : CC, IsIntegral S.FF0 x0 ∧ IntermediateField.adjoin S.FF0 {x0} = E := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element S.FF0 E
  refine ⟨α, (Algebra.IsIntegral.isIntegral α).map (IsScalarTower.toAlgHom S.FF0 E CC), ?_⟩
  rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]

theorem fd_closed (S : gaussFieldSetting p CC) (E : IntermediateField S.FF0 CC)
    [FiniteDimensional S.FF0 E] : IsClosed (E : Set CC) := by
  obtain ⟨x0, hx0, hE⟩ := exists_primitive_element_FF0 S E
  have h := isClosed_adjoin_of_isIntegral_FF0 S x0 hx0
  rw [← adjoin_simple_toSubfield_eq_closure, hE] at h
  exact h

theorem krasner_lemma_FF0 (S : gaussFieldSetting p CC) (x0 x1 : CC) (hx1 : IsIntegral S.FF0 x1) {ρ : ℝ}
    (hρ : ∀ r, aeval r (minpoly S.FF0 x0) = 0 → r ≠ x0 → ρ ≤ ‖x0 - r‖)
    (h : ‖x0 - x1‖ < ρ) : x0 ∈ Subfield.closure ((S.FF0 : Set CC) ∪ {x1}) := by
  set M := Subfield.closure ((S.FF0 : Set CC) ∪ {x1}) with hM
  have hMc : IsClosed (M : Set CC) := isClosed_adjoin_of_isIntegral_FF0 S x1 hx1
  have hK : S.FF0 ≤ M := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hx1M : x1 ∈ M := Subfield.subset_closure (Or.inr rfl)
  have hdense : Dense {s : CC | IsAlgebraic M s} := by
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.closure_algebraic_over_FF0_eq_univ S]
    exact closure_mono fun s hs => isAlgebraic_of_isAlgebraicOverSubfield_of_le S.FF0 M hK hs
  have hfix : ∀ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) → (∀ a ∈ M, σ a = a) →
      ‖σ x0 - x0‖ ≤ 0 := by
    intro σ hσn hσM
    have hroot : aeval (σ x0) (minpoly S.FF0 x0) = 0 := by
      have h1 := Polynomial.aeval_algHom_apply
        (algEquivOfFixingSubfield S.FF0 σ fun a ha => hσM a (hK ha)).toAlgHom x0 (minpoly S.FF0 x0)
      rw [minpoly.aeval, map_zero] at h1
      exact h1
    by_contra hne
    have hne' : σ x0 ≠ x0 := fun e => hne (by rw [e, sub_self, norm_zero])
    have h1 := hρ _ hroot hne'
    have h2 : ‖x0 - σ x0‖ ≤ ‖x0 - x1‖ := by
      have e : x0 - σ x0 = (x0 - x1) + σ (x1 - x0) := by
        rw [map_sub, hσM x1 hx1M]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [hσn, norm_sub_rev]
    linarith
  obtain ⟨y, hyM, hy⟩ := ax_lemma_of_dense_algebraic M hMc S.norm_p hdense x0 0 hfix
  have hxy : x0 = y := by
    have h3 : ‖x0 - y‖ ≤ 0 := by simpa using hy
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  rw [hxy]; exact hyM

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
