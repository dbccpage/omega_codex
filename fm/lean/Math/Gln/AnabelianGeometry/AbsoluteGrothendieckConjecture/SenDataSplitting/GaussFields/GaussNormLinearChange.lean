import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.Setting

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def coeffSupNormCp {n : ℕ} (P : MvPolynomial (Fin n) ℂ_[p]) : ℝ := ⨆ m, ‖P.coeff m‖

theorem bddAbove_range_norm_coeff_cp {n : ℕ} (P : MvPolynomial (Fin n) ℂ_[p]) : BddAbove (Set.range fun m => ‖P.coeff m‖) := by
  classical
  refine ⟨∑ m ∈ P.support, ‖P.coeff m‖, ?_⟩
  rintro _ ⟨m, rfl⟩
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => ‖P.coeff m‖) (fun _ _ => norm_nonneg _) hm
  · show ‖P.coeff m‖ ≤ _
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coeffSupNormCp_nonneg {n : ℕ} (P : MvPolynomial (Fin n) ℂ_[p]) : 0 ≤ coeffSupNormCp P :=
  (norm_nonneg _).trans (le_ciSup (bddAbove_range_norm_coeff_cp P) 0)

theorem norm_eval2_le_coeffSupNormCp {CC : Type} [NormedField CC] [IsUltrametricDist CC] {n : ℕ} (f : ℂ_[p] →+* CC)
    (hf : ∀ a, ‖f a‖ = ‖a‖) (z : Fin n → CC) (hz : ∀ i, ‖z i‖ ≤ 1) (P : MvPolynomial (Fin n) ℂ_[p]) :
    ‖eval₂ f z P‖ ≤ coeffSupNormCp P := by
  rw [CompatibilityTheory.MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (coeffSupNormCp_nonneg P) fun m _ => ?_
  rw [norm_mul, hf, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (le_ciSup (bddAbove_range_norm_coeff_cp P) m)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i)

variable {g : ℕ} (G : GaussField₂ p g)

theorem norm_eval2_theta_eq_coeffSupNormCp (P : MvPolynomial (Fin g) ℂ_[p]) : ‖eval₂ G.io G.θ P‖ = coeffSupNormCp P := by
  let e : ℂ_[p] →+* G.C' := G.io.codRestrict G.C' (fun a => (G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩)
  have h : eval₂ G.io G.θ P = eval₂ G.C'.subtype G.θ (map e P) := by
    rw [eval₂_map]; rfl
  rw [h, G.gauss, GaussFieldAbelConverse.Ch.mvPolynomialGaussNorm_eq_iSup]
  exact iSup_congr fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact G.io_norm _

theorem norm_gaussField_theta_le_one (k : Fin g) : ‖G.θ k‖ ≤ 1 := by
  have h := norm_eval2_theta_eq_coeffSupNormCp G (X k)
  rw [eval₂_X] at h
  rw [h]
  refine ciSup_le fun m => ?_
  rw [CompatibilityTheory.MvPolynomial.coeff_X]
  split_ifs <;> simp

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
