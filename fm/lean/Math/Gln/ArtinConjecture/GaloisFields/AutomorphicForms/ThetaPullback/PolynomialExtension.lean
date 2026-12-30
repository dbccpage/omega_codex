import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.Summation
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z


theorem anti_step {N : ℕ} (f : Fin N → ℤ) (hf : StrictAnti f) :
    ∀ d : ℕ, ∀ i j : Fin N, j.val = i.val + d → f j + d ≤ f i := by
  intro d
  induction d with
  | zero =>
    intro i j h
    have e : j = i := Fin.ext (by simpa using h)
    subst e; simp
  | succ d ih =>
    intro i j h
    have hj := j.isLt
    set j' : Fin N := ⟨i.val + d, by omega⟩
    have h1 := ih i j' rfl
    have h2 : f j < f j' := hf (Fin.lt_def.mpr (by simp only [j']; omega))
    push_cast
    linarith

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem hi_bound (σ : K →+* ℂ) (h : σ ∈ X.Φ) (i : Fin N) : (N : ℤ) ≤ X.k σ i + (i.val : ℤ) := by
  have hN := X.pos
  set last : Fin N := ⟨N - 1, by omega⟩
  have h1 : 1 ≤ X.k σ last := (X.crit σ last).mpr h
  have hi := i.isLt
  have h2 := anti_step (X.k σ) (X.anti σ) (N - 1 - i.val) i last (by simp only [last]; omega)
  have e : ((N - 1 - i.val : ℕ) : ℤ) = (N : ℤ) - 1 - i.val := by omega
  rw [e] at h2
  linarith

theorem lo_bound (σ : K →+* ℂ) (h : σ ∉ X.Φ) (i : Fin N) : X.k σ i + (i.val : ℤ) ≤ 0 := by
  have hN := X.pos
  set first : Fin N := ⟨0, hN⟩
  have h1 : X.k σ first < 1 := lt_of_not_ge fun h' => h ((X.crit σ first).mp h')
  have h2 := anti_step (X.k σ) (X.anti σ) i.val first i (by simp [first])
  linarith

theorem pol_ex (hHi : PolHi) (hLo : PolLo) (σ : K →+* ℂ) :
    ∃ R : Matrix (Fin (X.d σ)) (Fin (X.d σ)) (MvPolynomial (Fin N × Fin N) ℂ), ∀ g : GL (Fin N) ℂ,
      evalPolynomialMatrix R g.val = if σ ∈ X.Φ then g.val.det ^ (-(N : ℤ)) • X.ξ σ g⁻¹ else X.ξ σ g := by
  obtain ⟨ξ', hξ', hw⟩ := X.hw σ
  by_cases h : σ ∈ X.Φ
  · obtain ⟨R, hR⟩ := hHi N (X.d σ) _ ξ' N hw (hi_bound X σ h)
    refine ⟨Rᵀ, fun g => ?_⟩
    rw [if_pos h]
    have e : X.ξ σ g⁻¹ = (ξ' g)ᵀ := by rw [hξ', Matrix.transpose_transpose]
    rw [e, ← Matrix.transpose_smul, hR g]
    rfl
  · obtain ⟨R, hR⟩ := hLo N (X.d σ) _ ξ' 0 hw (lo_bound X σ h)
    refine ⟨R, fun g => ?_⟩
    rw [if_neg h, ← hR g, zpow_zero, one_smul, hξ', inv_inv, Matrix.transpose_transpose]

theorem continuous_evm {d : ℕ} (R : Matrix (Fin d) (Fin d) (MvPolynomial (Fin N × Fin N) ℂ)) :
    Continuous (evalPolynomialMatrix R) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [evalPolynomialMatrix, Matrix.map_apply]
  exact MvPolynomial.continuous_eval (R i j) |>.comp
    (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))

theorem isPol_ex (hHi : PolHi) (hLo : PolLo) : ∃ P, X.IsPol P := by
  choose R hR using pol_ex X hHi hLo
  exact ⟨fun σ => evalPolynomialMatrix (R σ), fun σ => ⟨continuous_evm (R σ), hR σ⟩⟩

theorem ext_gl {d : ℕ} (f g : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin d) (Fin d) ℂ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x : GL (Fin N) ℂ, f x.val = g x.val) (A : Matrix (Fin N) (Fin N) ℂ) : f A = g A := by
  set S : Set ℂ := {t | (-A).charpoly.IsRoot t}
  have hS : S.Finite := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
  have hd : Dense Sᶜ := hS.countable.dense_compl ℂ
  have hc : Continuous fun t : ℂ => t • (1 : Matrix (Fin N) (Fin N) ℂ) + A :=
    (continuous_id.smul continuous_const).add continuous_const
  have he := Continuous.ext_on hd (hf.comp hc) (hg.comp hc) fun t ht => by
    have hdet : (t • (1 : Matrix (Fin N) (Fin N) ℂ) + A).det ≠ 0 := by
      intro h0
      apply ht
      show (Polynomial.eval t (-A).charpoly) = 0
      rw [Matrix.eval_charpoly, sub_neg_eq_add, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, h0]
    exact h (GeneralLinearGroup.mkOfDetNeZero _ hdet)
  have := congrFun he 0
  simpa using this

theorem pol_poly (hHi : PolHi) (hLo : PolLo) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (σ : K →+* ℂ) :
    ∃ R : Matrix (Fin (X.d σ)) (Fin (X.d σ)) (MvPolynomial (Fin N × Fin N) ℂ), ∀ A, P σ A = evalPolynomialMatrix R A := by
  obtain ⟨R, hR⟩ := pol_ex X hHi hLo σ
  exact ⟨R, ext_gl _ _ (hP σ).1 (continuous_evm R) fun x => by rw [(hP σ).2 x, hR x]⟩

end ArtinGaloisProofs.z6pull
