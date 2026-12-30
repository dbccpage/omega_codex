import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IsometryExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Main

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem ax_lemma_of_isAlgebraic (K : Subfield CC) (hKc : IsClosed (K : Set CC)) (hpK0 : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hdense : Dense {s : CC | IsAlgebraic K s})
    (x' : CC) (hx' : IsAlgebraic K x') (e : ℝ)
    (he : ∀ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) → (∀ a ∈ K, σ a = a) → ‖σ x' - x'‖ ≤ e) :
    ∃ y ∈ K, ‖x' - y‖ ≤ (p : ℝ) ^ 2 * e := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpinvK : ((p : CC))⁻¹ ∈ K := K.inv_mem (natCast_mem K p)
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := ⟨⟨(p : CC)⁻¹, hpinvK⟩, by
        change 1 < ‖(p : CC)⁻¹‖
        rw [norm_inv, hpK0, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace K := hKc.completeSpace_coe
  have hpK : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    change ‖((p : K) : CC)‖ = _
    rw [show ((p : K) : CC) = (p : CC) by simp, hpK0]
  set P := minpoly K x' with hP
  set E : IntermediateField K CC := IntermediateField.adjoin K (P.rootSet CC) with hE
  have hspl : (P.map (algebraMap K CC)).Splits := IsAlgClosed.splits _
  have hSF : P.IsSplittingField K E := IntermediateField.adjoin_rootSet_isSplittingField hspl
  have : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E P
  have : Normal K E := Normal.of_isSplittingField P
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have hx'E : x' ∈ E := by
    refine IntermediateField.subset_adjoin K _ ?_
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hx'.isIntegral, minpoly.aeval K x'⟩
  have hKE : ∀ a ∈ K, a ∈ E := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hnE : ∀ z : E, spectralNorm K E z = ‖(z : CC)‖ := by
    intro z
    let f1 : AbsoluteValue E ℝ :=
      { toFun := fun b => ‖(b : CC)‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
    have h1 : ∀ k : K, f1 (algebraMap K E k) = ‖k‖ := fun k => rfl
    exact (spectralNorm_unique_field_norm_ext h1 z).symm
  set Es : Subfield CC := E.toSubfield with hEs
  have hEc : IsClosed (Es : Set CC) :=
    Submodule.closed_of_finiteDimensional (𝕜 := K) (E := CC) E.toSubalgebra.toSubmodule
  have hnt : ∃ k : Es, 1 < ‖(k : CC)‖ := ⟨⟨(p : CC)⁻¹, hKE _ hpinvK⟩, by
    change 1 < ‖(p : CC)⁻¹‖
    rw [norm_inv, hpK0, inv_inv]
    exact hp1⟩
  have hd : Dense {s : CC | IsAlgebraic Es s} := by
    refine hdense.mono ?_
    rintro s ⟨q, hq0, hqs⟩
    have hl : q.map (algebraMap K CC) ∈ lifts (algebraMap Es CC) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map]
      exact ⟨⟨_, hKE _ (q.coeff n).2⟩, rfl⟩
    obtain ⟨q', hq'⟩ := (mem_lifts _).mp hl
    refine ⟨q', ?_, ?_⟩
    · intro h
      apply hq0
      have : q.map (algebraMap K CC) = 0 := by rw [← hq', h, Polynomial.map_zero]
      exact (Polynomial.map_eq_zero_iff (algebraMap K CC).injective).mp this
    · rw [aeval_def, eval₂_eq_eval_map, hq', ← eval₂_eq_eval_map, ← aeval_def, hqs]
  have hτ : ∀ τ : E ≃ₐ[K] E, spectralNorm K E (τ ⟨x', hx'E⟩ - ⟨x', hx'E⟩) ≤ e := by
    intro τ
    rw [hnE]
    have hτn : ∀ b : Es, ‖((τ.toRingEquiv b : E) : CC)‖ = ‖(b : CC)‖ := by
      intro b
      let f2 : AbsoluteValue E ℝ :=
        { toFun := fun b => ‖((τ b : E) : CC)‖
          map_mul' := fun a b => by simp
          nonneg' := fun a => norm_nonneg _
          eq_zero' := fun a => by simp
          add_le' := fun a b => by simpa using norm_add_le ((τ a : E) : CC) (τ b : E) }
      have h2 : ∀ k : K, f2 (algebraMap K E k) = ‖k‖ := fun k => by
        change ‖((τ (algebraMap K E k) : E) : CC)‖ = _
        rw [τ.commutes]
        rfl
      have e2 := spectralNorm_unique_field_norm_ext h2 b
      change f2 b = _
      rw [e2, hnE]
    obtain ⟨σ, hσn, hσE⟩ := AbsoluteGrothendieck.GaussFields.KummerTowerAverages.exists_isometric_ringEquiv_extension Es hEc hnt hd τ.toRingEquiv hτn
    have hσK : ∀ a ∈ K, σ a = a := by
      intro a ha
      have := hσE ⟨a, hKE a ha⟩
      rw [this]
      have hc := τ.commutes ⟨a, ha⟩
      exact congrArg Subtype.val hc
    have := he σ hσn hσK
    rw [hσE ⟨x', hx'E⟩] at this
    exact this
  obtain ⟨y, hy⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axLemmaFiniteNormal_thm K E p hp hpK ⟨x', hx'E⟩ e hτ
  rw [hnE] at hy
  exact ⟨y, y.2, hy⟩

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
