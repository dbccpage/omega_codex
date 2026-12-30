import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.DiscRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TranslationOnLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.CharacterOrthogonality

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {io : ℂ_[p] →+* CC}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem series_bound_of_X_pow_mul (hr : ∀ i, 0 < r i) (j : ℕ) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r (X 0 ^ j * g) (K * r 0 ^ j)) :
    HasGaussNormLe r g K := by
  induction j with
  | zero => simpa using hg
  | succ j ih => exact ih (Le_of_X_mul hr 0 (by rwa [pow_succ', mul_assoc, pow_succ, ← mul_assoc K] at hg))

theorem exists_eq_X_pow_mul_of_translates_dvd [CompleteSpace CC] (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r)
    (hD : ∀ i a, r i * ‖β i a‖ ≤ r 0 * ‖β 0 a‖) {f : PS m CC} (hf : f ∈ CharacterSumFunctions β Set.univ r) (j : ℕ)
    (H : ∀ (χ : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC) (τ : PS m CC →ₗ[CC] PS m CC) (ζ : Fin h → ℂ_[p]),
      isCharacterTranslation β r χ τ → (∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) → (∀ l, χ (fun _ => Pi.single l 1) = io (ζ l)) →
      X 0 ^ j ∣ τ f) : ∃ g ∈ CharacterSumFunctions β Set.univ r, f = X 0 ^ j * g := by
  classical
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hr := Set_nn S
  have hβ := Set_add S
  let T0 := expConvergenceSubgroup (β 0) (hβ 0) (r 0) (hr 0)
  obtain ⟨q, χ, hq, h1, h2, -⟩ := exists_orthogonal_quotient_addChars T0 (Ξ 0) (S.rep 0) ℂ_[p]
  obtain ⟨K, hK, hf'⟩ := exists_nonneg_characterSumBound hr hf.choose_spec
  obtain ⟨g, rfl, hg⟩ := m0_regroup (extendsPadicNorm_of_thickLeaf S) hr hβ (T := Ξ 0) (fun a => by
    obtain ⟨ξ, hξ, h3⟩ := (S.rep 0 a).exists
    exact ⟨ξ, hξ, fun i => (hD i _).trans_lt h3⟩) hK hf'
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (extendsPadicNorm_of_thickLeaf S) hr (fun (l : Fin h) i => β i (Pi.single l 1))
    (c := 1 / 2 * expConvergenceRadius p) (by positivity)
  have hdv : ∀ t, (X 0 : PS m CC) ^ j ∣ ∑ a ∈ Ξ 0, br β a * (C (io (χ t a)) * g a) := fun t => by
    obtain ⟨τ, hτ⟩ := exists_characterTranslation S hG (coordinateAddChar 0 (io.toMonoidHom.compAddChar (χ t))) fun a ha => by
      rw [coordinateAddChar_apply]
      show io (χ t (a 0)) = 1
      rw [h1 t _ (ha 0), map_one]
    have := H _ τ (fun l => χ t (Pi.single l 1)) hτ ⟨k, fun l => by
      rw [← AddChar.map_nsmul_eq_pow]
      refine h1 t _ ?_
      have e := map_nsmul (AddMonoidHom.mk' (β 0) (hβ 0)) (p ^ k) (Pi.single l 1)
      rw [AddMonoidHom.mk'_apply] at e
      rw [mem_expConvergenceSubgroup, e]
      exact (hk l 0).trans_lt (by linarith)⟩ fun l => rfl
    rwa [show τ (∑ a ∈ Ξ 0, br β a * g a) = _ from
      characterTranslation_sum hτ (Ξ 0) (fun a _ => a) g fun a _ => (hg a).1] at this
  have hc : ∀ ξ ∈ Ξ 0, (X 0 : PS m CC) ^ j ∣ g ξ := fun ξ hξ => by
    have h3 := Finset.dvd_sum (s := Finset.univ) fun t _ => (hdv t).mul_left (C (io (χ t (-ξ))))
    have e : ∑ t, C (io (χ t (-ξ))) * ∑ a ∈ Ξ 0, br β a * (C (io (χ t a)) * g a) =
        ∑ a ∈ Ξ 0, br β a * (C (io (∑ t, χ t (a - ξ))) * g a) := by
      simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, map_mul, map_mul]
      ring
    rw [e, Finset.sum_eq_single_of_mem ξ hξ fun a ha hne => by
      rw [h2 _ fun h4 => hne ((S.rep 0 a).unique ⟨ha, by rw [sub_self]; exact T0.zero_mem⟩ ⟨hξ, h4⟩), map_zero,
        map_zero, zero_mul, mul_zero]] at h3
    have h4 := h3.mul_left (C ((q : CC)⁻¹) * br β (-ξ))
    convert h4 using 1
    have e1 : (br β (-ξ) : PS m CC) * br β ξ = 1 := by rw [← character_add₂ hβ, neg_add_cancel, character_zero₂ hβ]
    have e2 : (C ((q : CC)⁻¹) : PS m CC) * C (io (∑ t, χ t (ξ - ξ))) = 1 := by
      rw [← map_mul]
      simp [hq]
    linear_combination (-g ξ) * e2 - (C ((q : CC)⁻¹) * C (io (∑ t, χ t (ξ - ξ))) * g ξ) * e1
  choose! u hu using hc
  refine ⟨∑ a ∈ Ξ 0, br β a * u a, ⟨K / r 0 ^ j, Ξ 0, u, fun _ _ => trivial, rfl, fun a ha =>
    series_bound_of_X_pow_mul S.pos j ?_⟩, ?_⟩
  · rw [← hu a ha, div_mul_cancel₀ _ (pow_pos (S.pos 0) j).ne']
    exact hg a
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hu a ha]; ring

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
