import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.GaussFieldDerivations

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem ev_mem_FF0 (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') : ev S P ∈ S.FF0 := by
  have h : ev S P ∈ (S.FF0 : Set CC) := by
    rw [S.FF0_eq]
    refine subset_closure ?_
    exact AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.evalAtCoordinates_mem S P
  exact h

theorem closure_algebraic_over_FF0_eq_univ (S : gaussFieldSetting p CC) : closure {s : CC | isAlgebraicOverSubfield S.FF0 s} = Set.univ := by
  have hl : S.F ∈ Polynomial.lifts (algebraMap S.FF0 CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, (S.F_coeff n).1⟩, rfl⟩
  obtain ⟨F0, hF0⟩ := (Polynomial.mem_lifts S.F).mp hl
  have hF0m : F0.Monic :=
    Polynomial.monic_of_injective (algebraMap S.FF0 CC).injective (hF0 ▸ S.F_monic)
  have hxi : IsIntegral S.FF0 S.x :=
    ⟨F0, hF0m, by rw [← aeval_def, aeval_def, eval₂_eq_eval_map, hF0]; exact S.F_root⟩
  haveI := IntermediateField.adjoin.finiteDimensional hxi
  set E := S.FF0⟮S.x⟯
  have hle : S.FF ≤ E.toSubfield := by
    rw [S.FF_eq, Subfield.closure_le]
    rintro a (ha | ha)
    · exact E.algebraMap_mem ⟨a, ha⟩
    · rw [Set.mem_singleton_iff.mp ha]; exact IntermediateField.mem_adjoin_simple_self _ _
  have hsub : {s : CC | isAlgebraicOverSubfield S.FF s} ⊆ {s : CC | isAlgebraicOverSubfield S.FF0 s} := by
    rintro s ⟨q, hq0, hqc, hqs⟩
    have hlq : q ∈ Polynomial.lifts (algebraMap E CC) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hle (hqc n)⟩, rfl⟩
    obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hlq
    have hsE : IsAlgebraic E s := by
      refine ⟨q', ?_, ?_⟩
      · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
      · rw [aeval_def, eval₂_eq_eval_map, hq']; exact hqs
    obtain ⟨r, hr0, hr⟩ := hsE.restrictScalars (R := S.FF0)
    exact ⟨r.map (algebraMap S.FF0 CC),
      (Polynomial.map_ne_zero_iff (algebraMap S.FF0 CC).injective).2 hr0,
      fun n => by rw [coeff_map]; exact (r.coeff n).2,
      by rw [eval_map, ← aeval_def]; exact hr⟩
  exact Set.eq_univ_of_univ_subset (S.dense ▸ closure_mono hsub)

theorem exists_isometric_conj_root_fixing_FF0 [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C'))
    (hP : Pres S x F) (x' : CC) (hx' : F.eval₂ (ev S) x' = 0) :
    ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧ (∀ a ∈ S.FF0, σ a = a) ∧ σ x = x' := by
  obtain ⟨hFm, hFx, hFmin⟩ := hP
  have hinj : Function.Injective (ev S) := AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.evalAtCoordinates_inj S
  have hdeg : (F.map (ev S)).natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  refine exists_isometric_aut_conj_roots S.FF0 S.norm_p (by rw [S.FF0_eq]; exact isClosed_closure) (closure_algebraic_over_FF0_eq_univ S)
    (F.map (ev S)) (hFm.map _).ne_zero (fun n => by rw [coeff_map]; exact ev_mem_FF0 S _) x x'
    (by rw [eval_map]; exact hFx) (fun q' hq0 hqK hqx => by rw [hdeg]; exact hFmin q' hq0 hqK hqx)
    (by rw [eval_map]; exact hx')

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
