import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.LieAlgebra

open Filter Matrix ComplexConjugate MeasureTheory Topology
open ModelCorollaries.Statement (HasMean)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

namespace Larsen

section
variable {d : ℕ}

def torus (θ : Fin d → ℝ) (t : ℝ) : unitaryGroup (Fin d) ℂ := ⟨diagonal fun a => Complex.exp (θ a * Complex.I * t), mem_unitaryGroup_iff.2 (by
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext a
  simp [← Complex.exp_conj, ← Complex.exp_add])⟩

theorem torus_add (θ : Fin d → ℝ) (s t : ℝ) : torus θ (s + t) = torus θ s * torus θ t := by
  apply Subtype.ext
  simp [torus, diagonal_mul_diagonal, ← Complex.exp_add, mul_add]

theorem continuous_torus (θ : Fin d → ℝ) : Continuous (torus θ) := Continuous.subtype_mk (Continuous.matrix_diagonal (by fun_prop)) _

theorem deriv_torus (θ : Fin d → ℝ) : HasDerivAt (fun t => (torus θ t).1) (diagonal fun a => θ a * Complex.I) 0 := by
  refine Der.hasDerivAt_matrix.2 fun a b => ?_
  simp only [torus, diagonal_apply]
  split_ifs
  · simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul (θ a * Complex.I)).cexp.comp_ofReal
  · exact hasDerivAt_const ..

theorem exists_torus (s : unitaryGroup (Fin d) ℂ) (h : s.1.det = 1) :
    ∃ (V : unitaryGroup (Fin d) ℂ) (θ : Fin d → ℝ), ∑ a, θ a = 0 ∧ s = V * torus θ 1 * V⁻¹ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, 0, by simp, Subsingleton.elim ..⟩
  obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal s.2
  have v : star V.1 * V.1 = 1 := V.2.1
  have D : (V⁻¹ * s * V).1 = diagonal x := by
    show star V.1 * s.1 * V.1 = _
    rw [e, ← mul_assoc, ← mul_assoc, v, one_mul, mul_assoc, v, mul_one]
  have N a : Complex.exp ((x a).arg * Complex.I) = x a := by
    have u := (V⁻¹ * s * V).2.2
    rw [D, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal] at u
    have u := congr($u a a)
    simp only [diagonal_apply_eq, one_apply_eq, Pi.star_apply, RCLike.star_def, Complex.mul_conj'] at u
    have u : ‖x a‖ ^ 2 = 1 := by exact_mod_cast u
    have u : ‖x a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 u
    simpa [u] using Complex.norm_mul_exp_arg_mul_I (x a)
  have P : Complex.exp ((∑ a, (x a).arg : ℝ) * Complex.I) = 1 := by
    rw [e, det_mul_comm, ← mul_assoc, v, one_mul, det_diagonal] at h
    rw [← h, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp only [N]
  refine ⟨V, fun a => (x a).arg - if a = ⟨0, hd⟩ then ∑ a, (x a).arg else 0, by simp, Subtype.ext ?_⟩
  rw [e]
  show _ = V.1 * diagonal _ * star V.1
  congr 3; funext a
  rw [Complex.ofReal_one, mul_one, Complex.ofReal_sub, sub_mul, Complex.exp_sub, N]
  split_ifs
  · rw [P, div_one]
  · simp
end

variable {J : Type} [Fintype J] {n : J → ℕ}

def complexify (𝔤 : Submodule ℝ (MM n)) : Submodule ℂ (MM n) where
  carrier := {X | ∃ A ∈ 𝔤, ∃ B ∈ 𝔤, X = A + Complex.I • B}
  zero_mem' := ⟨0, 𝔤.zero_mem, 0, 𝔤.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, a, B, b, rfl⟩ ⟨C, c, D, d, rfl⟩
    exact ⟨_, 𝔤.add_mem a c, _, 𝔤.add_mem b d, by rw [smul_add]; abel⟩
  smul_mem' := by
    rintro z _ ⟨A, a, B, b, rfl⟩
    refine ⟨_, 𝔤.sub_mem (𝔤.smul_mem z.re a) (𝔤.smul_mem z.im b), _, 𝔤.add_mem (𝔤.smul_mem z.im a) (𝔤.smul_mem z.re b), ?_⟩
    ext i p q
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Complex.real_smul]
    have := Complex.re_add_im z
    have I := Complex.I_mul_I
    linear_combination (-(A i p q) - Complex.I * B i p q) * this + z.im * B i p q * I

end Larsen

open scoped Matrix.Norms.L2Operator in
theorem st_larsen {J : Type} [Fintype J] (n : J → ℕ) (proj : St_proj n) : LarsenAlternative n := by
  intro G cpt few ns s hs
  obtain ⟨𝔤, skew, par⟩ := st_lie n G cpt
  have all := proj G (Larsen.complexify 𝔤) few (by
      rintro _ ⟨A, a, B, b, rfl⟩ g hg
      refine ⟨_, (skew A a).2 g hg, _, (skew B b).2 g hg, funext fun i => ?_⟩
      simp [adj, mul_add, add_mul]) fun i => by
    obtain ⟨γ, h, m, no⟩ := ns i
    obtain ⟨X, t, sc⟩ := st_der n γ h
    exact ⟨X, ⟨X, (par γ X h t).1 m, 0, 𝔤.zero_mem, by simp⟩, fun k => no (sc i k)⟩
  choose V θ sum e using fun i => Larsen.exists_torus (s i) (hs i)
  set γ : ℝ → UnitaryGroupProduct₂ n := fun t i => V i * Larsen.torus (θ i) t * (V i)⁻¹ with hγ
  have h : OnePar γ := ⟨continuous_pi fun i => (continuous_const.mul (Larsen.continuous_torus _)).mul continuous_const, fun s t => funext fun i => by
    simp only [hγ, Larsen.torus_add, Pi.mul_apply]; group⟩
  set Y : MM n := fun i => (V i).1 * (diagonal fun a => (θ i a : ℂ) * Complex.I) * star (V i).1 with hY
  have t : Tan γ Y := Der.tan_iff.2 ⟨Der.zero_eq h, fun i => ((Larsen.deriv_torus (θ i)).const_mul (V i).1).mul_const (star (V i).1)⟩
  obtain ⟨A, a, B, b, k⟩ := all Y fun i => by
    simp only [hY]
    rw [trace_mul_comm, ← mul_assoc, show star (V i).1 * (V i).1 = 1 from (V i).2.1, one_mul, trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, sum]
    simp
  have y := Lie.star_eq t
  rw [k, star_add, star_smul, (skew A a).1, (skew B b).1, Complex.star_def, Complex.conj_I, neg_smul_neg, neg_add, add_right_inj] at y
  have z : Complex.I • B = 0 := by
    have : (2 : ℂ) • Complex.I • B = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 y
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [z, add_zero] at k
  have := (par γ Y h t).2 (k ▸ a)
  rwa [show γ 1 = s from funext fun i => (e i).symm] at this

end GeneralLinearForms.Link.ST
