import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.ZariskiDensity
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.TensorSchur
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.LatticeSpanEmbeddingMatrix

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

open Classical in
theorem dense_comm {N : ℕ} {d : (K →+* ℂ) → ℕ} (ξ : ∀ σ, GL (Fin N) ℂ_[p] →* Matrix (Fin (d σ)) (Fin (d σ)) ℂ_[p])
    (hpoly : ∀ σ, ∃ (m : ℕ) (P : Fin (d σ) → Fin (d σ) → MvPolynomial (Fin N × Fin N) ℂ_[p]), ∀ g i j,
      ξ σ g i j * g.val.det ^ m = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j))
    (B : Matrix (∀ σ, Fin (d σ)) (∀ σ, Fin (d σ)) ℂ_[p])
    (hB : ∀ y : Matrix (Fin N) (Fin N) (𝓞 K), ∃ x : (K →+* ℂ) → GL (Fin N) ℂ_[p],
      (∀ σ i j, (x σ).val i j = ι (σ (hKm p y i j))) ∧
      B * kroneckerOfTransposes (fun σ => ξ σ (x σ)) = kroneckerOfTransposes (fun σ => ξ σ (x σ)) * B) :
    ∀ x : (K →+* ℂ) → GL (Fin N) ℂ_[p], B * kroneckerOfTransposes (fun σ => ξ σ (x σ)) = kroneckerOfTransposes (fun σ => ξ σ (x σ)) * B := by
  choose m P hP using hpoly
  intro x
  ext a b
  let Q : ∀ σ, Fin (d σ) → Fin (d σ) → MvPolynomial ((K →+* ℂ) × Fin N × Fin N) ℂ_[p] :=
    fun σ i j => rename (fun q : Fin N × Fin N => (σ, q.1, q.2)) (P σ i j)
  let F : MvPolynomial ((K →+* ℂ) × Fin N × Fin N) ℂ_[p] :=
    ∑ c, (C (B a c) * ∏ σ, Q σ (b σ) (c σ) - (∏ σ, Q σ (c σ) (a σ)) * C (B c b))
  have hQ : ∀ (x : (K →+* ℂ) → GL (Fin N) ℂ_[p]) σ i j,
      eval (fun v => (x v.1).val v.2.1 v.2.2) (Q σ i j) = ξ σ (x σ) i j * (x σ).val.det ^ m σ := by
    intro x σ i j
    simp only [Q, eval_rename]
    rw [hP]
    rfl
  have hF : ∀ x : (K →+* ℂ) → GL (Fin N) ℂ_[p], eval (fun v => (x v.1).val v.2.1 v.2.2) F =
      (∏ σ, (x σ).val.det ^ m σ) *
        ((B * kroneckerOfTransposes (fun σ => ξ σ (x σ))) a b - (kroneckerOfTransposes (fun σ => ξ σ (x σ)) * B) a b) := by
    intro x
    simp only [F, map_sum, map_sub, map_mul, map_prod, eval_C, hQ, Matrix.mul_apply, kroneckerOfTransposes, Matrix.of_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  have hz : ∀ X, eval X F = 0 := eval_eq_zero_of_zariski_dense ι F fun y => by
    obtain ⟨x, hx, hc⟩ := hB y
    have h1 := hF x
    rw [hc, sub_self, mul_zero] at h1
    have e : (fun v : (K →+* ℂ) × Fin N × Fin N => ι (v.1 (hKm p y v.2.1 v.2.2))) =
        fun v => (x v.1).val v.2.1 v.2.2 := funext fun v => (hx v.1 v.2.1 v.2.2).symm
    rw [e, h1]
  have h := hF x
  rw [hz] at h
  have hdet : (∏ σ, (x σ).val.det ^ m σ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun σ _ => pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 (x σ).isUnit).ne_zero
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hdet)

end ArtinGaloisProofs.LatticeSpanEmbeddingMatrix
