import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Eigenvalues.TracePowers

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
open ComplexConjugate

set_option autoImplicit false

theorem finite_order_traceBound_holds : BoundStatement := by
  intro d e M he hM
  obtain ⟨S, S', w, h1, h2, hw, hMd⟩ := diag_main d e M he hM
  have htr : M.trace = ∑ i, w i := by rw [hMd, trace_conj_diag S S' w h2]
  have hn : ∀ i, ‖w i‖ = 1 := fun i => norm_root he (hw i)
  have hle : ‖M.trace‖ ≤ d := by
    rw [htr]
    calc ‖∑ i, w i‖ ≤ ∑ i, ‖w i‖ := norm_sum_le _ _
      _ = d := by simp [hn]
  refine ⟨hle, fun heq => ?_⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨1, one_pow _, Matrix.ext fun i => i.elim0⟩
  set s := M.trace with hs
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, norm_zero] at heq
    exact (Nat.cast_ne_zero.mpr hd.ne') heq.symm
  have hre_le : ∀ i, (conj s * w i).re ≤ d := fun i =>
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hn, heq, mul_one])
  have hsum : ∑ i, (conj s * w i).re = (d : ℝ) * d := by
    rw [← Complex.re_sum, ← Finset.mul_sum, ← htr, Complex.conj_mul', heq,
      ← Complex.ofReal_pow, Complex.ofReal_re, sq]
  have heach : ∀ i, (conj s * w i).re = d := by
    have h0 : ∑ i, ((d : ℝ) - (conj s * w i).re) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hre_le j))).mp h0 i
      (Finset.mem_univ _)
    linarith
  have hz : ∀ i, conj s * w i = (d : ℂ) := by
    intro i
    have hnorm : ‖conj s * w i‖ = d := by rw [norm_mul, Complex.norm_conj, hn, heq, mul_one]
    apply Complex.ext
    · rw [heach i, Complex.natCast_re]
    · have h := Complex.normSq_eq_norm_sq (conj s * w i)
      rw [Complex.normSq_apply, hnorm, heach i] at h
      have : (conj s * w i).im * (conj s * w i).im = 0 := by nlinarith
      rw [mul_self_eq_zero.mp this, Complex.natCast_im]
  have hc : conj s ≠ 0 := (map_ne_zero _).mpr hs0
  obtain ⟨ω, hω⟩ : ∃ ω, w = fun _ => ω :=
    ⟨w ⟨0, hd⟩, funext fun i => mul_left_cancel₀ hc ((hz i).trans (hz _).symm)⟩
  subst hω
  refine ⟨ω, hw ⟨0, hd⟩, ?_⟩
  rw [hMd, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]

end AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
