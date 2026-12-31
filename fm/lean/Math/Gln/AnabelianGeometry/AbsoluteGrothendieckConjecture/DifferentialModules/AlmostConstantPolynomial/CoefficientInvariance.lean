import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.ConstantDegree

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {r : ℕ}

theorem con_tau_id {Ψ : Type} [Field Ψ] [Algebra CC Ψ] (τ : Ψ →+* Ψ) (σ : CC ≃+* CC)
    (hτ : ∀ c, τ (algebraMap CC Ψ c) = algebraMap CC Ψ (σ c)) (p : ℕ → Ψ) (q c : ℕ → CC) (l : CC)
    (K d : ℕ) (hcK : c K = l ^ K) :
    τ (algebraMap CC Ψ (l ^ K) * (p (d - K) - algebraMap CC Ψ (q (d - K)))) -
      algebraMap CC Ψ (l ^ K) * (p (d - K) - algebraMap CC Ψ (q (d - K))) =
    ((σ l ^ K • τ (p (d - K)) - ∑ j ∈ Finset.range (K + 1), c j • p (d - j)) -
      algebraMap CC Ψ (σ l ^ K * σ (q (d - K)) - ∑ j ∈ Finset.range (K + 1), c j * q (d - j))) +
      ∑ j ∈ Finset.range K, c j • (p (d - j) - algebraMap CC Ψ (q (d - j))) := by
  simp only [Finset.sum_range_succ, hcK, map_mul, map_pow, map_sub, hτ, map_add, map_sum,
    Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  ring

theorem norm_next_coeff_almost_invariant {Ψ : Type} [NontriviallyNormedField Ψ] [IsUltrametricDist Ψ] [NormedAlgebra CC Ψ]
    (τ : Ψ →+* Ψ) (σ : CC ≃+* CC) (hτ : ∀ c, τ (algebraMap CC Ψ c) = algebraMap CC Ψ (σ c))
    (p : ℕ → Ψ) (q c : ℕ → CC) (l : CC) (K d : ℕ) (hcK : c K = l ^ K) (η B : ℝ) (hB : 0 ≤ B)
    (hη : 0 ≤ η)
    (h1 : ‖σ l ^ K • τ (p (d - K)) - ∑ j ∈ Finset.range (K + 1), c j • p (d - j)‖ ≤ η * B)
    (h2 : ‖σ l ^ K * σ (q (d - K)) - ∑ j ∈ Finset.range (K + 1), c j * q (d - j)‖ ≤ η * B)
    (h3 : ∀ j < K, ‖c j‖ * ‖p (d - j) - algebraMap CC Ψ (q (d - j))‖ ≤ η * B) :
    ‖τ (algebraMap CC Ψ (l ^ K) * (p (d - K) - algebraMap CC Ψ (q (d - K)))) -
      algebraMap CC Ψ (l ^ K) * (p (d - K) - algebraMap CC Ψ (q (d - K)))‖ ≤ η * B := by
  rw [con_tau_id τ σ hτ p q c l K d hcK]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((con_sub_le _ _).trans (max_le h1 ?_)) ?_)
  · rw [norm_algebraMap']; exact h2
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hη hB)
      (fun j hj => by rw [norm_smul]; exact h3 j (Finset.mem_range.1 hj))

variable {Γ : Finset CC} {x l : CC} {lam e : ℝ}

theorem con_tau (C : discScaleHypotheses μ0 r Γ x l lam e) (y : Point CC μ0 r) (σ : CC ≃+* CC) (v : CC)
    (g : Sym y σ v) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (hv : ‖v - 1‖ ≤ e) (hx : ‖σ x / v - x‖ ≤ lam)
    (P : Polynomial y.Ψ) (hP : y.IsGrowthSpaceCharPoly x lam l P) (P0 : Polynomial CC) (d K : ℕ) (hd : P.natDegree = d)
    (hK : K ≤ d) (η : ℝ) (heη : e ≤ η)
    (hc : ‖σ l ^ K * σ (P0.coeff (d - K)) - ∑ j ∈ Finset.range (K + 1),
      ((((d - j).choose (K - j) : ℕ) : CC) * (σ x / v - x) ^ (K - j) * l ^ j) * P0.coeff (d - j)‖
        ≤ e * ‖l‖ ^ K)
    (hb : ∀ j < K, ‖P.coeff (d - j) - algebraMap CC y.Ψ (P0.coeff (d - j))‖ ≤ η) :
    ‖g.τ (algebraMap CC y.Ψ (l ^ K) * (P.coeff (d - K) - algebraMap CC y.Ψ (P0.coeff (d - K)))) -
      algebraMap CC y.Ψ (l ^ K) * (P.coeff (d - K) - algebraMap CC y.Ψ (P0.coeff (d - K)))‖
        ≤ η * ‖l‖ ^ K := by
  have hS := (C.hSym y σ v g hσ (lt_of_le_of_lt hv C.e_lt)).2 x l lam e P C.lam_ge C.lam_lt C.le_e
    hv hx hP K (hd ▸ hK)
  rw [hd] at hS
  have hB : (0 : ℝ) ≤ ‖l‖ ^ K := pow_nonneg (norm_nonneg _) _
  have hη : 0 ≤ η := C.e_pos.le.trans heη
  have hcn : ∀ j, j ≤ K →
      ‖(((d - j).choose (K - j) : ℕ) : CC) * (σ x / v - x) ^ (K - j) * l ^ j‖ ≤ ‖l‖ ^ K := by
    intro j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := IsUltrametricDist.norm_natCast_le_one CC ((d - j).choose (K - j))
    have h2 : ‖σ x / v - x‖ ^ (K - j) ≤ ‖l‖ ^ (K - j) :=
      pow_le_pow_left₀ (norm_nonneg _) (hx.trans C.lam_lt.le) _
    calc _ ≤ 1 * ‖l‖ ^ (K - j) * ‖l‖ ^ j := by gcongr
      _ = ‖l‖ ^ K := by rw [one_mul, ← pow_add, Nat.sub_add_cancel hj]
  refine norm_next_coeff_almost_invariant g.τ σ g.tau_algebraMap P.coeff P0.coeff
    (fun j => (((d - j).choose (K - j) : ℕ) : CC) * (σ x / v - x) ^ (K - j) * l ^ j) l K d
    (by simp) η _ hB hη (hS.trans (by gcongr)) (hc.trans (by gcongr)) ?_
  intro j hj
  calc _ ≤ ‖l‖ ^ K * η := mul_le_mul (hcn j hj.le) (hb j hj) (norm_nonneg _) hB
    _ = η * ‖l‖ ^ K := mul_comm _ _

end
end AbsoluteGrothendieck.DifferentialModuleFamily
