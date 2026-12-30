import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MultiplicityOne.ElementarySymmetricFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalityRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem es0 (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

variable [AdeleTopologyProperties k]

theorem rel (hh : HeckeOperatorTranspose) (hn : 0 < n) {v : Pl k} {ϖ} (hϖ : Unif v ϖ) {χ ψ : G k n → ℂ} {c b : Multiset ℂ}
    (hχ : IsBoundedAutomorphicScalarFixed χ) (hψ : IsBoundedAutomorphicScalarFixed ψ) (sχ : Sat v χ c) (sψ : Sat v ψ b) (i : ℕ) (hi : i ≤ n) :
    (√(q v) ^ (i * (n - i)) * c.esymm i : ℂ) * ip χ ψ =
      conj (√(q v) ^ ((n - i) * (n - (n - i))) * b.esymm (n - i) : ℂ) *
        ∫ g, χ g * conj (ψ (g * finitePlaceEmbedding v (blockScalarDiagonal n ϖ⁻¹))) ∂mu0 k n := by
  obtain ⟨c1, ⟨B1, hB1⟩, q1, z1⟩ := hχ
  obtain ⟨c2, ⟨B2, hB2⟩, q2, z2⟩ := hψ
  obtain ⟨X, hX⟩ : ∃ X : AdelicBoundedContinuous k n, ⇑X = χ := ⟨BoundedContinuousFunction.ofNormedAddCommGroup χ c1 B1 hB1, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : AdelicBoundedContinuous k n, ⇑Y = fun g => conj (ψ g) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => conj (ψ g)) (continuous_conj.comp c2) B2
      (fun g => by simpa using hB2 g), rfl⟩
  have H := hh k n v ϖ i X Y hn hϖ hi (by rw [hX]; exact q1) (by rw [hX]; exact z1)
    (by rw [hY]; intro γ g hγ; simp only [q2 γ g hγ]) (by rw [hY]; intro x g; simp only [z2 x g])
    (fun x hx g => by rw [hX, hY]; exact ⟨sχ.2.1 x hx g, by simp only [sψ.2.1 x hx g]⟩)
  simp only [hX, hY] at H
  have L : ∀ g, hecke v (blockScalarDiagonal i ϖ) χ g * conj (ψ g) =
      (√(q v) ^ (i * (n - i)) * c.esymm i : ℂ) * (χ g * conj (ψ g)) := by
    intro g; rw [sχ.2.2 ϖ hϖ i hi g]; ring
  have R : ∀ g, χ g * hecke v (blockScalarDiagonal (n - i) ϖ) (fun x => conj (ψ x)) (g * finitePlaceEmbedding v (blockScalarDiagonal n ϖ⁻¹)) =
      conj (√(q v) ^ ((n - i) * (n - (n - i))) * b.esymm (n - i) : ℂ) *
        (χ g * conj (ψ (g * finitePlaceEmbedding v (blockScalarDiagonal n ϖ⁻¹)))) := by
    intro g; rw [hecke_conj₂, sψ.2.2 ϖ hϖ (n - i) (Nat.sub_le _ _), map_mul]; ring
  simp only [L, R, integral_const_mul] at H
  rw [ip]; exact H

theorem ip_eq_conj_esymm_mul_integral (hh : HeckeOperatorTranspose) (hn : 0 < n) {v : Pl k} {ϖ} (hϖ : Unif v ϖ) {χ ψ : G k n → ℂ} {c b : Multiset ℂ}
    (hχ : IsBoundedAutomorphicScalarFixed χ) (hψ : IsBoundedAutomorphicScalarFixed ψ) (sχ : Sat v χ c) (sψ : Sat v ψ b) :
    ip χ ψ = conj (b.esymm n) * ∫ g, χ g * conj (ψ (g * finitePlaceEmbedding v (blockScalarDiagonal n ϖ⁻¹))) ∂mu0 k n := by
  have h := rel hh hn hϖ hχ hψ sχ sψ 0 (Nat.zero_le _)
  simpa [es0] using h

theorem key (hh : HeckeOperatorTranspose) (hn : 0 < n) {v : Pl k} {ϖ} (hϖ : Unif v ϖ) {χ ψ : G k n → ℂ} {c b : Multiset ℂ}
    (hχ : IsBoundedAutomorphicScalarFixed χ) (hψ : IsBoundedAutomorphicScalarFixed ψ) (sχ : Sat v χ c) (sψ : Sat v ψ b) (i : ℕ) (hi : i ≤ n) :
    conj (b.esymm n) * (√(q v) ^ (i * (n - i)) * c.esymm i : ℂ) * ip χ ψ =
      conj (√(q v) ^ ((n - i) * (n - (n - i))) * b.esymm (n - i) : ℂ) * ip χ ψ := by
  have h0 := ip_eq_conj_esymm_mul_integral hh hn hϖ hχ hψ sχ sψ
  have h1 := rel hh hn hϖ hχ hψ sχ sψ i hi
  rw [mul_assoc, h1, h0]; ring

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → ConverseTheoremPreliminaries.HeckeOperatorTranspose → St_orth := by
  intro _ hs _ hh k _ _ _ n φ ψ v a b hn hφ hψ sφ sψ hab
  have := (hs k n hn).1
  obtain ⟨ϖ, hϖ⟩ := unif_exists v
  by_cases h0 : ip ψ ψ = 0
  · exact ip_eq_zero_of_ip_self_eq_zero φ hψ h0
  by_contra hne
  have hL : conj (b.esymm n) ≠ 0 := by
    intro hL0; apply h0; rw [ip_eq_conj_esymm_mul_integral hh hn hϖ hψ hψ sψ sψ, hL0, zero_mul]
  apply hab
  refine multiset_eq_of_esymm_eq₁₂ a b (sφ.1.trans sψ.1.symm) fun i hi => ?_
  rw [sφ.1] at hi
  have f1 := mul_right_cancel₀ hne (key hh hn hϖ hφ hψ sφ sψ i hi)
  have f2 := mul_right_cancel₀ h0 (key hh hn hϖ hψ hψ sψ sψ i hi)
  have f3 := mul_left_cancel₀ hL (f1.trans f2.symm)
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (q_pos v)))) f3

end GeneralLinearForms.GodementJacquet.OrthogonalityRelation
