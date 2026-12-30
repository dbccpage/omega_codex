import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SymmetricMeasurability
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.MonomialMatrix
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.MeasurableParameterFamily
open ArtinGalois.AW Polynomial

theorem pow_conj {N : ℕ} (U B : Matrix (Fin N) (Fin N) ℂ) (hU1 : star U * U = 1) (hU2 : U * star U = 1) (m : ℕ) :
    (U * B * star U) ^ m = U * B ^ m * star U := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU2]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc U * B ^ m * star U * (U * B * star U) = U * B ^ m * (star U * U) * B * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (B ^ m * B) * star U := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc U]

theorem eig (n : ℕ) (sp : Prop) (ζ : Circle) (o : grp n sp) : ∃ e : Fin (2 * n + 1) → ℂ,
    (∀ i, ‖e i‖ = 1) ∧ Matrix.charpoly ((ζ : ℂ) • o.val.val) = ∏ i, (X - C (e i)) ∧
    ∀ m : ℕ, (((ζ : ℂ) • o.val.val) ^ m).trace = ∑ i, e i ^ m := by
  obtain ⟨U, hU, hd⟩ := ArtinGaloisProofs.A6Grp.diag_unitary o.val.val o.val.2
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hDmem : star U * o.val.val * U ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hU) o.val.2) hU
  let e : Fin (2 * n + 1) → ℂ := fun i => (ζ : ℂ) * (star U * o.val.val * U) i i
  have hB : star U * ((ζ : ℂ) • o.val.val) * U = Matrix.diagonal e := by
    ext i j
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      rfl
    · rw [hd h, smul_zero]
  have hA : (ζ : ℂ) • o.val.val = U * Matrix.diagonal e * star U := by
    rw [← hB]
    calc (ζ : ℂ) • o.val.val = (U * star U) * ((ζ : ℂ) • o.val.val) * (U * star U) := by
          rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * ((ζ : ℂ) • o.val.val) * U) * star U := by simp only [Matrix.mul_assoc]
  refine ⟨e, fun i => ?_, ?_, fun m => ?_⟩
  · have h1 := ArtinGaloisProofs.ClassFunctionDegree.diag_unit ⟨_, hDmem⟩ hd i
    have h2 : ((‖(star U * o.val.val * U) i i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      exact h1
    have h3 : ‖(star U * o.val.val * U) i i‖ ^ 2 = 1 := by exact_mod_cast h2
    have h4 : ‖(star U * o.val.val * U) i i‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    show ‖(ζ : ℂ) * (star U * o.val.val * U) i i‖ = 1
    rw [norm_mul, Circle.norm_coe, h4, one_mul]
  · rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.charpoly_diagonal]
  · rw [hA, pow_conj U _ hU1 hU2 m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
      Matrix.diagonal_pow, Matrix.trace_diagonal]
    rfl

theorem cont_eval {ι T : Type} [TopologicalSpace T] (f : T → ι → ℂ) (hf : ∀ i, Continuous fun x => f x i)
    (p : MvPolynomial ι ℂ) : Continuous fun x => MvPolynomial.eval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf i)

theorem cont_coeff {T : Type} [TopologicalSpace T] {N : ℕ} (M : T → Matrix (Fin N) (Fin N) ℂ)
    (hM : Continuous M) (j : ℕ) : Continuous fun x => (M x).charpoly.coeff j := by
  have e : ∀ x, (M x).charpoly.coeff j =
      MvPolynomial.eval (fun p : Fin N × Fin N => M x p.1 p.2) ((Matrix.charpoly.univ ℂ (Fin N)).coeff j) := by
    intro x
    have h := Matrix.charpoly.univ_coeff_eval₂Hom (Fin N) (RingHom.id ℂ) (fun p : Fin N × Fin N => M x p.1 p.2) j
    have hm : Matrix.of (Function.curry fun p : Fin N × Fin N => M x p.1 p.2) = M x := by ext a b; rfl
    rw [hm] at h
    exact h.symm
  simp_rw [e]
  refine cont_eval _ (fun p => ?_) _
  exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hM)

end ArtinGaloisProofs.MeasurableParameterFamily
