import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.EulerFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaCoefficientSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.PoleOrderIdentity GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem coSum [AdeleTopologyProperties k] (hco1 : MirabolicExpansion.St_co1) (c : k) (p : ℕ) {ι : Type} (s : Finset ι) (a : ι → ℂ) (F : ι → G k n → ℂ) (hF : ∀ i, ∃ b : AdelicBoundedContinuous k n, ⇑b = F i) :
    co c p (∑ i ∈ s, a i • F i) = ∑ i ∈ s, a i • co c p (F i) := by
  choose b hb using hF
  obtain ⟨L, -, hL⟩ := (hco1 k n c).clm p
  have e1 : (∑ i ∈ s, a i • F i) = ⇑(∑ i ∈ s, a i • b i) := by
    funext g; simp [← hb, Finset.sum_apply]
  rw [e1, ← hL, map_sum]
  funext g
  simp only [map_smul, BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, Finset.sum_apply, Pi.smul_apply, hL, hb]

theorem bcSum (φ : G k n → ℂ) (hc : Continuous φ) (C : ℝ) (hC : ∀ g, ‖φ g‖ ≤ C) {α : Type} (s : Finset α) (a : α → ℂ) (y : α → G k n) : ∃ b : AdelicBoundedContinuous k n, ⇑b = ∑ x ∈ s, a x • fun g => φ (g * y x) := by
  let φB : AdelicBoundedContinuous k n := BoundedContinuousFunction.ofNormedAddCommGroup φ hc C hC
  refine ⟨∑ x ∈ s, a x • φB.compContinuous ⟨fun g => g * y x, continuous_mul_const _⟩, ?_⟩
  funext g
  simp [Finset.sum_apply, φB]

theorem exA (Q : ℂ[X]) (o : ℂ → ℤ) (h : ∀ z : ℂ, z ≠ 0 → 0 < o z → Q.IsRoot z⁻¹) (hQ : Q ≠ 0) : ∃ A : Multiset ℂ, (∀ z ≠ 0, o z ≤ A.count z) ∧ ∀ z, o z ≤ 0 → z ∉ A := by
  refine ⟨∑ x ∈ Q.roots.toFinset, Multiset.replicate (o x⁻¹).toNat x⁻¹, ?_, ?_⟩
  · intro z hz
    by_cases hp : 0 < o z
    · have hm : z⁻¹ ∈ Q.roots.toFinset := by simpa using (Polynomial.mem_roots hQ).2 (h z hz hp)
      rw [Multiset.count_sum']
      have : Multiset.count z (Multiset.replicate (o (z⁻¹)⁻¹).toNat (z⁻¹)⁻¹) ≤ ∑ x ∈ Q.roots.toFinset, Multiset.count z (Multiset.replicate (o x⁻¹).toNat x⁻¹) :=
        Finset.single_le_sum (f := fun x => Multiset.count z (Multiset.replicate (o x⁻¹).toNat x⁻¹)) (fun _ _ => Nat.zero_le _) hm
      rw [inv_inv, Multiset.count_replicate_self] at this
      have h2 := Int.self_le_toNat (o z)
      omega
    · have : (0 : ℤ) ≤ (Multiset.count z (∑ x ∈ Q.roots.toFinset, Multiset.replicate (o x⁻¹).toNat x⁻¹) : ℤ) := Int.natCast_nonneg _
      omega
  · intro z hz hmem
    rw [Multiset.mem_sum] at hmem
    obtain ⟨x, -, hx⟩ := hmem
    obtain ⟨h1, h2⟩ := Multiset.mem_replicate.1 hx
    rw [← h2] at h1
    exact h1 (by simpa using hz)

end GeneralLinearForms.Proofs₂.LocalZetaCoefficientSum
