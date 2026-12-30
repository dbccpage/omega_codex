import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Restriction

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_isometric_extension_of_algEquiv (K : Subfield CC) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hKc : IsClosed (K : Set CC))
    (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (L : IntermediateField K CC)
    [FiniteDimensional K L] (e : L ≃ₐ[K] L) :
    ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧ (∀ a ∈ K, σ a = a) ∧ ∀ y : L, σ y = e y := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have hint : IsIntegral K (α : CC) := (Algebra.IsIntegral.isIntegral α).algebraMap
  set m := minpoly K (α : CC)
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  let q : CC[X] := m.map (algebraMap K CC)
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 hm0
  have hqK : ∀ n, q.coeff n ∈ K := fun n => by rw [Polynomial.coeff_map]; exact (m.coeff n).2
  have hev : ∀ w : CC, q.eval w = aeval w m := fun w => by rw [Polynomial.eval_map, aeval_def]
  have hqz : q.eval (α : CC) = 0 := by rw [hev]; exact minpoly.aeval K _
  have hmin : ∀ q' : Polynomial CC, q' ≠ 0 → (∀ n, q'.coeff n ∈ K) → q'.eval (α : CC) = 0 →
      q.natDegree ≤ q'.natDegree := by
    intro q' hq'0 hq'K hq'z
    have hl : q' ∈ Polynomial.lifts (algebraMap K CC) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hq'K n⟩, rfl⟩
    obtain ⟨q0, hq0'⟩ := (Polynomial.mem_lifts q').mp hl
    have hq00 : q0 ≠ 0 := by rintro rfl; apply hq'0; rw [← hq0', Polynomial.map_zero]
    have hdvd : m ∣ q0 := minpoly.dvd K _ (by rw [aeval_def, eval₂_eq_eval_map, hq0']; exact hq'z)
    rw [Polynomial.natDegree_map, ← hq0', Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd hdvd hq00
  have hz' : q.eval ((e α : L) : CC) = 0 := by
    rw [hev]
    have h1 : aeval α m = 0 := by
      apply (algebraMap L CC).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact minpoly.aeval K _
    have h2 : aeval (e α) m = 0 := by
      rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, h1, map_zero]
    show aeval (algebraMap L CC (e α)) m = 0
    rw [Polynomial.aeval_algebraMap_apply, h2, map_zero]
  obtain ⟨σ, hσn, hσK, hσα⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.exists_isometric_aut_conj_roots K hp hKc hdK q hq0 hqK (α : CC) ((e α : L) : CC)
    hqz hmin hz'
  refine ⟨σ, hσn, hσK, fun y => ?_⟩
  let σa : CC ≃ₐ[K] CC := AlgEquiv.ofRingEquiv (f := σ) (fun a => hσK a a.2)
  have hS : L = IntermediateField.adjoin K {(α : CC)} := by
    have h := congrArg (IntermediateField.map L.val) hα
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    show L = IntermediateField.adjoin K {L.val α}
    rw [h]
    ext x
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩; exact y.2
  have key : (σa.toAlgHom.comp L.val : L →ₐ[K] CC) = L.val.comp e.toAlgHom := by
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K) hS fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hσα
  exact congrArg (fun f : L →ₐ[K] CC => f y) key

end

end AbsoluteGrothendieck.W71.GaussFieldBase
