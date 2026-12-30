import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TensorDistribution.Polynomial
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
noncomputable section
namespace ArtinAllFields.EF.An.TensorDistribution
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFieldsProofs.AnalyticPairing (TensorOperatorValue stdFn pp)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]

def Splits (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) {n : ℕ} (C : Fin n → ℂ_[p])
    (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) : Prop :=
  ∀ A B : Emb p K → Matrix (Fin N) (Fin N) ℂ_[p], ∏ σ, MvPolynomial.eval (fun e => (B σ * A σ) e.1 e.2) (∏ i, ∏ j,
    (((b⁻¹ : GL (Fin N) K).1.map fun z => MvPolynomial.C (embIn ℂ_[p] σ z)) * Matrix.mvPolynomialX (Fin N) (Fin N) ℂ_[p] *
      ((a⁻¹ : GL (Fin N) K).1.map fun z => MvPolynomial.C (embIn ℂ_[p] σ z)) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ_[p])) i j ^ m σ i j) =
    ∑ t, C t * ∏ σ, ((f t σ).eval (fun e => A σ e.1 e.2) * (f' t σ).eval (fun e => B σ e.1 e.2))

theorem monom_split {a b : GL (Fin N) K} {m : Emb p K → Fin N → Fin N → ℕ} (D : Emb p K → ℤ) {n : ℕ} {C : Fin n → ℂ_[p]} {f f'}
    (hs : Splits a b m C f f') (k k' : GL (Fin N) K) : monom m D (a * (k * k') * b) = (algHom D (a * (k * k') * b).det : ℂ_[p]) *
      ∑ t, C t * ∏ σ, ((f t σ).eval (fun e => embIn ℂ_[p] σ (k⁻¹ e.1 e.2)) * (f' t σ).eval (fun e => embIn ℂ_[p] σ (k'⁻¹ e.1 e.2))) := by
  unfold monom
  congr 1
  have h := hs (fun σ => (k⁻¹ : GL (Fin N) K).1.map (embIn ℂ_[p] σ)) (fun σ => (k'⁻¹ : GL (Fin N) K).1.map (embIn ℂ_[p] σ))
  simp only [Matrix.map_apply] at h
  rw [← h]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have hx : ((a * (k * k') * b)⁻¹).1 = b⁻¹.1 * (k'⁻¹.1 * k⁻¹.1) * a⁻¹.1 := by simp only [mul_inv_rev, Units.val_mul, mul_assoc]
  simp only [map_prod, map_pow, hx, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mvPolynomialX_apply,
    MvPolynomial.eval_X, Matrix.map_apply]

theorem tensorDistribution_stdFn_eq [NeZero N] (F : Model 𝔈 K) (𝔉 : Vec.Frame N F) : ∃ B : Vec.Pt K → ℤ → ℂ_[p], (∀ x d, B x d ≠ 0) ∧
    (∀ᶠ x in Vec.far 𝔈 K, B x 0 * Vec.fac F (EF.Op.triv N) x =
      Vec.gauss F x ^ N * (p : ℂ_[p]) ^ ((((x.n / 2) * Fintype.card (Vec.Two N F) : ℕ) : ℤ) + (x.n : ℤ) * N * ∑ σ, integerWeights x.χ σ -
        (x.n : ℤ) * (N : ℤ) ^ 2 * Fintype.card (Emb p K))) ∧
    ∀ j : ℕ, ∀ᶠ x in Vec.far 𝔈 K, x.η = 1 → ∀ (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ), (∀ σ, (N : ℤ) + D σ ≤ integerWeights x.χ σ) →
    ∀ {n : ℕ} (C : Fin n → ℂ_[p]) (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]), Splits a b m C f f' →
    ∀ Ψ : Vec.Mat K N × Vec.Mat K N → ℂ_[p], IsCc Ψ → (∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) →
    ∀ c : ℂ_[p], (∀ k : GL (Fin N) K × GL (Fin N) K,
        Ψ (k.1.1, k.2.1) * (sm x.χ (Matrix.GeneralLinearGroup.det (k.1 * k.2)) : ℂ_[p]) = c * (𝔉.U j).indicator 1 k) →
    ∀ α β : Pole p (F.Idx N), c * TensorOperatorValue F true (stdFn 𝔉 j a b m D) x α β =
        B x (ArtinAllFieldsProofs.AnalyticPairing.deg m D) * (algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p]) *
          Vec.dil N F x.n (∑ t, C t • Vec.pol₂ F Ψ (f t) (f' t) fun σ => integerWeights x.χ σ - D σ) (ArtinAllFieldsProofs.AnalyticPairing.pp F α β) := by
  refine ⟨fun _ _ => 1, fun _ _ => one_ne_zero, (fac_triv (N := N) F).mono fun x h => (one_mul _).trans h, fun j => .of_forall ?_⟩
  intro x _ a b m D big n C f f' hs Ψ hΨ hu c e α β
  rw [one_mul]
  refine value F (Ω := stdFn 𝔉 j a b m D) big hΨ hu C f f' _ (fun k => ?_) (ArtinAllFieldsProofs.AnalyticPairing.pp F α β)
  have : c * stdFn 𝔉 j a b m D k = c * (𝔉.U j).indicator 1 k * monom m D (a * (k.1 * k.2) * b) := by
    by_cases h : k ∈ 𝔉.U j <;> simp [stdFn, h]
  rw [this, ← e, monom_split D hs]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, fn, map_mul, Units.val_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

end ArtinAllFields.EF.An.TensorDistribution
