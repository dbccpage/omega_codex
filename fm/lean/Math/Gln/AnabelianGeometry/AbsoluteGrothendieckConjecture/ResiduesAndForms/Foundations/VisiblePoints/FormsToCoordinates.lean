import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.ChangeOfBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FormGrouping
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Transport

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

open scoped Classical in
theorem coordinateDataOfRawForms_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K)
    (hdat : rawFormCoeffData K d HH D' m E yv ρ x) :
    ∃ (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K), (∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) ∧
    ∃ (φ : GaussCompletion K d ≃+* GaussCompletion K d), Continuous φ ∧
      (∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c) ∧
      (∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l) ∧
      (∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionPderiv K d j f)) ∧
    ∃ (HH' : Type) (_ : Field HH') (_ : Algebra (GaussCompletion K d) HH')
      (_ : FiniteDimensional (GaussCompletion K d) HH') (_ : IsGalois (GaussCompletion K d) HH')
      (ψ : HH ≃+* HH'), (∀ f, ψ (algebraMap _ HH f) = algebraMap _ HH' (φ.symm f)) ∧
    ∃ D'' : Fin (d + 1) → Derivation ℤ HH' HH',
      (∀ j z, D'' j (ψ z) = ψ (∑ l, extensionConstHom K d HH (h j l) * D' l z)) ∧
    ∃ (Y : Type) (_ : Fintype Y) (u : Y → Fin (d + 1) → HH') (M : Y → HH'),
      isHyperplaneMomentData K d HH' D'' u M (fun c j => ∑ l, h j l * x c l) ∧
      (∀ y j k, ∑ i, (if (∃ j k, E i j k ≠ 0) ∧
            areProportional (fun j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) (u y)
          then extensionConstHom K d HH' (m i) * ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') *
            extensionConstHom K d HH (h k k') * E i j' k') else 0) = M y * u y j * u y k) ∧
      (∀ v : Fin (d + 1) → HH', v ≠ 0 → (∀ y, ¬ areProportional v (u y)) → ∀ j k,
        ∑ i, (if (∃ j k, E i j k ≠ 0) ∧
            areProportional (fun j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) v
          then extensionConstHom K d HH' (m i) * ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') *
            extensionConstHom K d HH (h k k') * E i j' k') else 0) = 0) := by

  classical
  obtain ⟨hD', hE, hσ, hx, hAb⟩ := hdat
  let _ : Algebra K HH := (extensionConstHom K d HH).toAlgebra
  let J := {i : I // ∃ j k, E i j k ≠ 0}
  let v : J ⊕ Γ → Fin (d + 1) → HH :=
    Sum.elim (fun i => yv i.1) (fun c l => extensionConstHom K d HH (x c l))
  have hv : ∀ t, v t ≠ 0 := by
    rintro (⟨i, hi⟩ | c)
    · rcases hE i with h0 | ⟨_, _, hy0, _⟩
      · obtain ⟨j, k, hjk⟩ := hi
        exact absurd (h0 j k) hjk
      · exact hy0
    · intro h0
      apply hx c
      funext l
      have := congrFun h0 l
      exact (extensionConstHom K d HH).injective (by simpa [v] using this)
  obtain ⟨h, hh, hnz⟩ := exists_matrix_near_one_coords_ne_zero K HH (d + 1) (J ⊕ Γ) v hv
  obtain ⟨_, hinv⟩ := inverseCongruentOne_thm K (d + 1) h hh
  obtain ⟨φ, hφc, -, hφκ, hφθ, hφD⟩ := linearSubstitutionAut_thm K hK d (fun j l => h⁻¹ l j)
    (fun j l => by simpa [eq_comm] using hinv l j)
  have hy : ∀ i, (∃ j k, E i j k ≠ 0) → ∀ j, ∑ l, extensionConstHom K d HH (h j l) * yv i l ≠ 0 :=
    fun i hi j => hnz (Sum.inl ⟨i, hi⟩) j
  have hxc : ∀ c j, ∑ l, h j l * x c l ≠ 0 := by
    intro c j hc
    apply hnz (Sum.inr c) j
    have e : ∑ l, extensionConstHom K d HH (h j l) * extensionConstHom K d HH (x c l) =
        extensionConstHom K d HH (∑ l, h j l * x c l) := by simp [map_sum, map_mul]
    rw [hc, map_zero] at e
    exact e
  obtain ⟨HH', i1, i2, i3, i4, ψ, hψ, D'', hD'', hdatB⟩ := basisChangeTransport_thm K hK d HH D' I m E yv ρ Γ
    x ⟨hD', hE, hσ, hx, hAb⟩ h hh hy hxc φ hφc hφκ hφθ hφD
  obtain ⟨Y, iY, u, M, hyp, hsum, hzero⟩ := coordinateDataOfForms_thm K hK d HH' D'' I m _ _ _ Γ _ hdatB
  have hiff : ∀ i, (∃ j k, ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') *
      E i j' k') ≠ 0) ↔ ∃ j k, E i j k ≠ 0 := by
    intro i
    constructor
    · rintro ⟨j, k, hjk⟩
      by_contra hne
      push Not at hne
      apply hjk
      simp [hne]
    · intro hi
      rcases hE i with h0 | ⟨hρ, hEf, -, -, -, -⟩
      · obtain ⟨j, k, hjk⟩ := hi
        exact absurd (h0 j k) hjk
      · refine ⟨0, 0, ?_⟩
        have e : ∑ j', ∑ k', extensionConstHom K d HH (h 0 j') * extensionConstHom K d HH (h 0 k') * E i j' k' =
            ρ i * (∑ l, extensionConstHom K d HH (h 0 l) * yv i l) *
              (∑ l, extensionConstHom K d HH (h 0 l) * yv i l) := by
          simp only [hEf, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
        rw [e]
        exact (map_ne_zero ψ).mpr (mul_ne_zero (mul_ne_zero hρ (hy i hi 0)) (hy i hi 0))
  refine ⟨h, hh, φ, hφc, hφκ, hφθ, hφD, HH', i1, i2, i3, i4, ψ, hψ, D'', hD'', Y, iY, u, M, hyp,
    ?_, ?_⟩
  · intro y j k
    have := hsum y j k
    simp only [hiff] at this
    exact this
  · intro w hw hnp j k
    have := hzero w hw hnp j k
    simp only [hiff] at this
    exact this

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
