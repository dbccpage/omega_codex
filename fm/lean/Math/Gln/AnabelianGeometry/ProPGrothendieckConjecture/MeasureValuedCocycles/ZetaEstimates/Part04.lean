import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.Part03

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField

theorem zeta_estimate_four_of_lemmas : NontrivialRayCharacterEstimate → EulerProductEstimate → DedekindZetaPoleEstimate → IdealSetExtensionLemma → FiniteAbelianIdealExtensionLemma := by
  intro hQ hE hZ hS K L _ _ _ _ _ A _ _ m d hm hR hs hN
  classical
  have := Fintype.ofFinite A
  let φ : AddChar (Additive A) ℂ → A →* Circle := fun ψ => (AddChar.circleEquivComplex.symm ψ).toMonoidHom
  have hφ : ∀ ψ a, (φ ψ a : ℂ) = ψ (Additive.ofMul a) := fun ψ a => by
    conv_rhs => rw [← AddChar.circleEquivComplex.apply_symm_apply ψ]
    rfl
  have key : ∀ ψ, ∃ C, ∀ s, 1 < s → s < 2 → Ps (fun q => (φ ψ (d q) : ℂ).re) s ≤ (if ψ = 0 then Real.log (1 / (s - 1)) else 0) + C := fun ψ => by
    split_ifs with e
    · obtain ⟨C, hC⟩ := abs_primeIdealSeries_sub_log_le hE hZ K
      refine ⟨C, fun s h1 h2 => ?_⟩
      simp only [hφ, e, AddChar.zero_apply, Complex.one_re]
      linarith [(abs_le.1 (hC s h1 h2)).2]
    · obtain ⟨a, ha⟩ := AddChar.ne_zero_iff.1 e
      obtain ⟨I, hI, hI'⟩ := hs a.toMul
      obtain ⟨C, hC⟩ := hQ K m (fun q => φ ψ (d q)) hm (fun ν h0 h1 => by rw [idealExtension_map, hR ν h0 h1, map_one])
        ⟨I, hI, fun e => ha (by rw [idealExtension_map, hI'] at e; simpa [e] using (hφ ψ a.toMul).symm)⟩
      obtain ⟨C', hC'⟩ := hE K m (fun q => φ ψ (d q)) hm
      refine ⟨C' + Real.log C, fun s h1 h2 => ?_⟩
      linarith [(abs_le.1 (hC' s h1 h2).2).2, Real.log_le_log (norm_pos_iff.2 (hC' s h1 h2).1) (hC s h1 h2)]
  choose C hC using key
  obtain ⟨c, c', -, hz⟩ := hZ K
  refine Nat.cast_le.1 (hS K L {q | d q = 1} m (Nat.card A) hm (fun Q h1 h2 h3 => (om_of_isMaximal d h3).symm.trans (hN Q h1 h2)) ⟨∑ ψ, C ψ, fun s h1 h2 => ?_⟩)
  have h3 := Finset.sum_le_sum fun ψ (_ : ψ ∈ Finset.univ) => hC ψ s h1 h2
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h3
  refine le_trans (le_of_eq ?_) h3
  unfold Ps
  rw [← tsum_mul_left, ← Summable.tsum_finsetSum]
  · refine tsum_congr fun q => ?_
    split_ifs
    · rw [← Finset.sum_mul, ← mul_assoc, ← Complex.re_sum]
      simp only [hφ, AddChar.sum_apply_eq_ite]
      by_cases e : d q = 1 <;> simp [e]
    · simp
  · refine fun ψ _ => (hz s h1 h2).1.of_norm_bounded fun q => ?_
    have r0 : 0 ≤ (Ideal.absNorm q : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    split_ifs
    · rw [norm_mul, Real.norm_of_nonneg r0]
      exact mul_le_of_le_one_left r0 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)
    · simpa using r0
end ProPGrothendieck.MeasureValuedCocycles
