import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Convergence.RealWeight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability (box_mul box_mono one_box realIdele_mem_box logNorm_inv_eq_neg logNorm_prod_eq_sum)
open GeneralLinearForms.Proofs₂.ReductionTorusIntegral (one_le_mul_decayWeight)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def ctr (b : G k n) (c : Fin n → (Ad k)ˣ) (p : Fin (n * n)) : Ad k :=
  if p.divNat < p.modNat then b.val p.divNat p.modNat * (c p.modNat).val else 0

def Lam (g : G k n) : ℝ := ∏ p, (1 + ‖pinf (MatrixZetaIntegrals.vec g.val p)‖)

theorem dm (i j : Fin n) : (finProdFinEquiv (i, j)).divNat = i ∧ (finProdFinEquiv (i, j)).modNat = j := by
  have := finProdFinEquiv.symm_apply_apply (i, j)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem ent {R : Type} (x : Matrix (Fin n) (Fin n) R) (i j : Fin n) : x i j = MatrixZetaIntegrals.vec x (finProdFinEquiv (i, j)) := by
  unfold MatrixZetaIntegrals.vec; rw [(dm i j).1, (dm i j).2]

theorem one_le_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ i ∈ s, 1 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem Lam_one (g : G k n) : 1 ≤ Lam g := one_le_prod _ _ fun p _ => by linarith [norm_nonneg (pinf (MatrixZetaIntegrals.vec g.val p))]

theorem Lam_ge (g : G k n) (p : Fin (n * n)) : ‖pinf (MatrixZetaIntegrals.vec g.val p)‖ ≤ Lam g := by
  unfold Lam
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  have h1 : 1 ≤ ∏ q ∈ Finset.univ.erase p, (1 + ‖pinf (MatrixZetaIntegrals.vec g.val q)‖) :=
    one_le_prod _ _ fun q _ => by linarith [norm_nonneg (pinf (MatrixZetaIntegrals.vec g.val q))]
  nlinarith [norm_nonneg (pinf (MatrixZetaIntegrals.vec g.val p))]

theorem gzMatrixProd_eq_inv_pow_of_integral (P : ℕ) (g : G k n) (hI : ∀ p, IsIntegralAdele₂ (MatrixZetaIntegrals.vec g.val p)) : gzMatrixProd P g = (Lam g ^ P)⁻¹ := by
  unfold gzMatrixProd Lam gz
  simp only [Units.val_one, one_mul, hI, if_true]
  rw [Finset.prod_inv_distrib, Finset.prod_pow]

theorem b_box (B : AdeleComponentProperties k) {C : ℝ} (b o : G k n) (hoo : o ∈ BoundedEntriesSet₂ C) (hI : ∀ p, IsIntegralAdele₂ (MatrixZetaIntegrals.vec (b * o).val p)) (i j : Fin n) :
    b.val i j ∈ box (n * (Lam (b * o) * C) + 1) := by
  have e : b = b * o * o⁻¹ := by simp
  rw [e, Units.val_mul, Matrix.mul_apply]
  have := GeneralLinearForms.Proofs₂.IwasawaCompactSets.box_sum B (Finset.univ : Finset (Fin n)) (fun l => (b * o).val i l * (o⁻¹).val l j)
    (c := Lam (b * o) * C) fun l _ => box_mul (C := Lam (b * o)) ⟨by rw [ent (b * o).val i l]; exact Lam_ge _ _, by rw [ent (b * o).val i l]; exact hI _⟩ (hoo l j).2
  simp only [Finset.card_univ, Fintype.card_fin] at this
  rw [mul_inv_cancel_right]
  exact box_mono (by linarith) this

theorem pw {Λ u R c₂ c₃ : ℝ} (a m n : ℕ) (hu0 : 0 ≤ u) (hR0 : 0 ≤ R) (hu : u ≤ c₂ * Λ) (hR : R ≤ c₃ * Λ ^ n) :
    u ^ a * R ^ m ≤ c₂ ^ a * c₃ ^ m * Λ ^ (a + n * m) := by
  calc u ^ a * R ^ m ≤ (c₂ * Λ) ^ a * (c₃ * Λ ^ n) ^ m :=
        mul_le_mul (pow_le_pow_left₀ hu0 hu a) (pow_le_pow_left₀ hR0 hR m) (pow_nonneg hR0 m) (pow_nonneg (hu0.trans hu) a)
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring

theorem realMajorantWeight_lower_bound [AdeleTopologyProperties k] (P₁ P₂ : ℕ) (τ D : ℝ) (ξ : X k n) (h1 : ∀ i, (ξ.1 i).val ∈ box D) (h2 : ∀ p, ξ.2 p ∈ box D) :
    Real.exp (τ * ∑ i, ln (ξ.1 i)) ≤ (1 + D) ^ (P₁ * (n * n) + P₂ * n) * AwR P₁ P₂ τ ξ := by
  have A1 : ∏ i, Real.exp (τ * ln (ξ.1 i)) ≤ ∏ i, ((1 + D) ^ P₂ * (gz P₂ 1 (ξ.1 i).val * Real.exp (τ * ln (ξ.1 i)))) :=
    Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_decayWeight P₂ _ D (h1 i).1 (h1 i).2)
  have A2 : 1 ≤ ∏ p, ((1 + D) ^ P₁ * gz P₁ 1 (ξ.2 p)) := one_le_prod _ _ fun p _ => one_le_mul_decayWeight P₁ _ D (h2 p).1 (h2 p).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at A1 A2
  rw [Finset.mul_sum, Real.exp_sum]
  have A0 : 0 ≤ ∏ i, Real.exp (τ * ln (ξ.1 i)) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  calc _ ≤ (((1 + D) ^ P₂) ^ n * ∏ i, gz P₂ 1 (ξ.1 i).val * Real.exp (τ * ln (ξ.1 i))) *
        (((1 + D) ^ P₁) ^ (n * n) * ∏ p, gz P₁ 1 (ξ.2 p)) := by
        calc _ ≤ _ := A1
          _ ≤ _ := le_mul_of_one_le_right (A0.trans A1) A2
    _ = _ := by unfold AwR; rw [pow_add, pow_mul, pow_mul]; ring

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
