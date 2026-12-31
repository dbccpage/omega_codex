import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.RootMultiset

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaCoefficientSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.PoleOrderIdentity GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor

theorem main : AdelicAnalysis.St_bas → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → TruncatedOperatorFiniteSum → LevelIffLocalLevel → St_o2s → RayWhittakerCoefficient → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → RayGivesPole := by
  intro _ hco1 _ hfsum hlevj ho2s hrayT _ _ hlcF _ _ _ _ _ k _ _ _ _ v f o α hg hray
  obtain ⟨μ, iμ⟩ := (hlcF k v).2.1
  obtain ⟨P, Q, hP, hQ, ho, -⟩ := hg μ
  have hα0 : α ≠ 0 := hray.1
  by_contra hneg
  push Not at hneg
  obtain ⟨A, hA, hA0⟩ := exA Q o (by
    intro z hz hp
    rw [ho z hz] at hp
    have : 0 < Q.rootMultiplicity z⁻¹ := by omega
    exact (Polynomial.rootMultiplicity_pos hQ).1 this) hQ
  have hαA : α ∉ A := hA0 α hneg
  obtain ⟨φ, hCl, Ψ, hΨ, y, w, hw, hco⟩ := hrayT k v μ f α hray
  obtain ⟨e₁, he₁⟩ := ho2s k v μ f o A hg hA φ hCl Ψ hΨ
  obtain ⟨hcf, -, M₁, -, hLev₁⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have hLv : Lev {v} M₁ φ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have hLj := (hlevj k v f.n M₁ φ).1 hLv
  have ht0 : pv v M₁.val ≠ 0 := (M₁.isUnit.map (pv v)).ne_zero
  have hBC : ∀ e' : ℤ, ∃ b : AdelicBoundedContinuous k f.n, ⇑b = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) φ := by
    intro e'
    obtain ⟨m, -, hm⟩ := hfsum k v f.n μ (pv v M₁.val) e' ht0 Ψ hΨ
    obtain ⟨b, hb⟩ := bcSum φ hcf.cont Cb hCb m.support (fun x => m x) (fun x => finitePlaceEmbedding v x)
    refine ⟨b, ?_⟩
    rw [hb]
    funext g; rw [hm (G k f.n) (finitePlaceEmbedding v) φ hLj g, Finsupp.sum, Finset.sum_apply]; rfl
  set e : ℤ := max (e₁ + 1) A.card with he
  have hee : e > e₁ := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hec : (A.card : ℤ) ≤ e := le_max_right _ _
  have h0 : co 1 0 (TA v μ A Ψ e φ) y = 0 := by
    rw [he₁ e hee]
    have := coSum hco1 (1 : k) 0 (∅ : Finset ℕ) (fun _ => (0 : ℂ)) (fun _ => (0 : G k f.n → ℂ)) (fun _ => ⟨0, rfl⟩)
    simp only [Finset.sum_empty] at this
    rw [this]; rfl
  unfold TA at h0
  rw [coSum hco1 (1 : k) 0 _ _ _ (fun i : ℕ => hBC (e - i)), Finset.sum_apply] at h0
  set κ := qe v f.n 0 (-1) with hκ
  have hκ0 : κ ≠ 0 := by rw [hκ]; unfold qe; exact Complex.exp_ne_zero _
  have hκi : ∀ i : ℕ, qe v f.n 0 (-(i : ℤ)) = κ ^ i := by
    intro i
    rw [hκ]; unfold qe; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : ∑ i ∈ Finset.range (A.card + 1), (((eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ))) • co 1 0 (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation (e - i) Ψ) φ)) y = w * (α * κ) ^ e * (eulerPolynomial₃ A).eval α⁻¹ := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerPolynomial_le A)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℤ) ≤ A.card := by have := Finset.mem_range.1 hi; omega
    rw [Pi.smul_apply, smul_eq_mul, hco (e - i) (by omega), hκi, zpow_sub₀ (mul_ne_zero hα0 hκ0), zpow_natCast, mul_pow, inv_pow]
    field_simp
  rw [h1] at h0
  have hev : (eulerPolynomial₃ A).eval α⁻¹ ≠ 0 := by
    rw [← eul_eval]
    unfold eulerFactorPolynomial
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h
    have : z = α := by
      have h2 : z * α⁻¹ = 1 := by linear_combination -hz0
      field_simp at h2; exact h2
    exact hαA (this ▸ hz)
  exact mul_ne_zero (mul_ne_zero hw (zpow_ne_zero _ (mul_ne_zero hα0 hκ0))) hev h0

end GeneralLinearForms.Proofs₂.LocalZetaCoefficientSum
