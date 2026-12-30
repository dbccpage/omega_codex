import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.NumeratorHomogeneity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec ArtinSoluble.L.Vec.Val ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

def latticePolynomial (Q : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (w : Emb p K → ℕ) (κ : Mat K N) : ℂ_[p] :=
  ∏ σ, ((κ.map (embIn ℂ_[p] σ)).det ^ w σ * (Q σ).eval fun e => κ.map (embIn ℂ_[p] σ) e.1 e.2)

def IsSplit (Q : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) {n : ℕ} (C : Fin n → ℂ_[p])
    (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) : Prop :=
  ∀ A B : Emb p K → Matrix (Fin N) (Fin N) ℂ_[p],
    ∏ σ, (Q σ).eval (fun e => (B σ * A σ) e.1 e.2) =
      ∑ t, C t * ∏ σ, ((f t σ).eval (fun e => A σ e.1 e.2) * (f' t σ).eval (fun e => B σ e.1 e.2))

theorem sum_numerator_operator_of_split (Q : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (w : Emb p K → ℕ) (e : Emb p K → ℕ)
    (hQ : ∀ σ, (Q σ).IsHomogeneous (e σ)) {n : ℕ} (C : Fin n → ℂ_[p])
    (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (hS : IsSplit Q C f f') :
    (∀ x : Two N F → 𝔈.X, Δ F x ≠ 0 → ∀ κ : Mat K N,
        Δ F x * ∑ t, C t * mNum F (f t) (f' t) w x * (mixedDiffOpPoly F (f t) (f' t) w).eval (row F x κ) = latticePolynomial Q w κ) ∧
      ∀ (c : ℚ_[p]) (κ : Mat K N), latticePolynomial Q w (c • κ) = algebraMap ℚ_[p] ℂ_[p] c ^ (∑ σ, (N * w σ + e σ)) * latticePolynomial Q w κ := by
  refine ⟨fun x h κ => ?_, fun c κ => ?_⟩
  · rw [latticePolynomial, Finset.prod_mul_distrib]
    calc Δ F x * ∑ t, C t * mNum F (f t) (f' t) w x * (mixedDiffOpPoly F (f t) (f' t) w).eval (row F x κ)
        = ∑ t, C t * (Δ F x * (mNum F (f t) (f' t) w x * (mixedDiffOpPoly F (f t) (f' t) w).eval (row F x κ))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = (∑ t, C t * ∏ σ, (f t σ).eval (fun e => HomogeneousBlockScaling.rightMatrixFactor F x κ σ e.1 e.2) *
            (f' t σ).eval (fun e => HomogeneousBlockScaling.leftMatrixFactor F x κ σ e.1 e.2)) * ∏ σ, (HomogeneousBlockScaling.km κ σ).det ^ w σ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [HomogeneousBlockScaling.term F h κ, Finset.prod_mul_distrib, mul_assoc]
      _ = _ := by
          rw [← hS, mul_comm]
          simp only [HomogeneousBlockScaling.leftMatrixFactor_mul_rightMatrixFactor F h]
  · rw [latticePolynomial, latticePolynomial, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => HomogeneousBlockScaling.block_smul_poly (hQ σ) (w σ) c κ σ

end ArtinAllFieldsProofs.AnalyticPairing.Frame
