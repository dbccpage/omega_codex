import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.ChowSplitting
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.DiagonalSubstitution

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem supp_C_mul_iff {n : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) (P : BigradedPolynomial p n) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (y : Fin n → Ω) : Supp p (MvPolynomial.C c * P) y ↔ Supp p P y := by
  have hc' : algebraMap ℂ_[p] Ω c ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective]; exact hc
  refine forall₂_congr fun t w => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [map_mul, MvPolynomial.aeval_C, mul_eq_zero, or_iff_right hc']

theorem splitsOnHyperplanes_C_mul {n : ℕ} (c : ℂ_[p]) (hc : c ≠ 0) (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (δ : ℕ)
    (P : BigradedPolynomial p n) (h : SplitsOnHyperplanes p Ω δ P) : SplitsOnHyperplanes p Ω δ (MvPolynomial.C c * P) := by
  refine ⟨mul_ne_zero (by simpa using hc) h.1, fun d hd => h.2.1 ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul] at hd
    exact right_ne_zero_of_mul hd
  · obtain ⟨c0, hc0, hsw⟩ := h.2.2.1
    refine ⟨c0, hc0, ?_⟩
    rw [map_mul, hsw, MvPolynomial.rename_C]
    ring
  · intro t ht
    have e : polynomialInSecondVariables p (MvPolynomial.C c * P) t = MvPolynomial.C (algebraMap ℂ_[p] Ω c) * polynomialInSecondVariables p P t := by
      simp [polynomialInSecondVariables, MvPolynomial.algebraMap_apply]
    rw [e] at ht ⊢
    obtain ⟨c', y, heq, hy⟩ := h.2.2.2 t (right_ne_zero_of_mul ht)
    refine ⟨algebraMap ℂ_[p] Ω c * c', y, ?_, fun i => ⟨(hy i).1, (supp_C_mul_iff c hc P _).2 (hy i).2⟩⟩
    rw [heq, linProd, linProd, map_mul, mul_assoc]

theorem exists_normalised_chowForm_approximant (hI : In p) {X : Ctx p} {A : Arith X} (hG : G0 X) (Φ : Fam A) (l t : ℕ) :
    ∃ δ Ch, δ < (Φ.M l).R ∧ (∃ m, Ch.coeff m = 1) ∧ (∀ m, ‖Ch.coeff m‖ ≤ 1) ∧
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ Ch ∧
        ∀ y : Φ.J l → Ω, y ≠ 0 → (Supp p Ch y ↔ y ∈ UnscaledVisibleCurvePoints Φ t l Ω)) ∧
      ∀ (σ : padicAbsGaloisGroup p) (γ : Φ.C l ≃+* Φ.C l), (∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (σ • a)) →
        (∀ j, γ ((Φ.z l).G.θ j) = (Φ.z l).G.θ j) →
        (∀ y, (Φ.zt t l).IsVisible₂ y → (Φ.zt t l).IsVisible₂ fun j => γ (y j)) →
        (∀ y, (Φ.zt t l).IsVisible₂ y → (Φ.zt t l).IsVisible₂ fun j => γ.symm (y j)) → ∀ d, σ • Ch.coeff d = Ch.coeff d := by
  classical
  obtain ⟨δ, Ch0, hδ, hF, -, hσ⟩ := exists_chowForm_splitting_on_hyperplanes hI hG (Φ.M l) (Φ.zt t l) (Φ.full l) (Φ.lev t l)
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set u : Φ.J l → ℂ_[p] := fun j => ((p : ℂ_[p]) ^ Φ.e t l j)⁻¹ with hu_def
  have hu : ∀ j, u j ≠ 0 := fun j => inv_ne_zero (pow_ne_zero _ hp)
  have hF1 : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ (diagonalSubstitution u Ch0) :=
    fun Ω _ _ _ => splitsOnHyperplanes_diagonalSubstitution u hu Ω δ Ch0 (hF Ω).1
  have hne : diagonalSubstitution u Ch0 ≠ 0 := (hF1 ℂ_[p]).1
  obtain ⟨d0, hd0⟩ := CompatibilityTheory.MvPolynomial.ne_zero_iff.1 hne
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image (diagonalSubstitution u Ch0).support
    (fun m => ‖(diagonalSubstitution u Ch0).coeff m‖) ⟨d0, CompatibilityTheory.MvPolynomial.mem_support_iff.2 hd0⟩
  have hc0 : (diagonalSubstitution u Ch0).coeff m0 ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm0
  refine ⟨δ, MvPolynomial.C ((diagonalSubstitution u Ch0).coeff m0)⁻¹ * diagonalSubstitution u Ch0, hδ,
    ⟨m0, by rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0]⟩, fun m => ?_, fun Ω _ _ _ =>
    ⟨splitsOnHyperplanes_C_mul _ (inv_ne_zero hc0) Ω δ _ (hF1 Ω), fun y hy => ?_⟩, fun σ γ g1 g2 g3 g4 d => ?_⟩
  · rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, norm_mul, norm_inv]
    by_cases hm : m ∈ (diagonalSubstitution u Ch0).support
    · rw [inv_mul_le_iff₀ (norm_pos_iff.2 hc0), mul_one]
      exact hmax m hm
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, norm_zero, mul_zero]
      exact zero_le_one
  · rw [supp_C_mul_iff _ (inv_ne_zero hc0), supp_diagonalSubstitution_iff u hu]
    have e : (fun j => y j / algebraMap ℂ_[p] Ω (u j)) =
        fun j => algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j := by
      funext j
      simp only [hu_def, map_inv₀, div_inv_eq_mul, mul_comm]
    rw [e]
    have hy' : (fun j => algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j) ≠ 0 := by
      intro h0
      apply hy
      funext j
      have h1 : algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j = 0 := congrFun h0 j
      have h2 : algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective]; exact pow_ne_zero _ hp
      exact (mul_eq_zero.1 h1).resolve_left h2
    exact (hF Ω).2 _ hy'
  · obtain ⟨c, hc⟩ := hσ σ γ g1 g2 g3 g4
    have h1 : ∀ m, σ • (diagonalSubstitution u Ch0).coeff m = c * (diagonalSubstitution u Ch0).coeff m := fun m => by
      rw [yy_sub_coeff, FormDecomposition.galois_smul_mul₂, hc]
      have h2 : σ • (m.prod fun v k => u (Sum.elim id id v) ^ k) = m.prod fun v k => u (Sum.elim id id v) ^ k := by
        change galoisExtendCompletion σ _ = _
        rw [map_finsuppProd]
        simp only [hu_def, map_pow, map_inv₀, map_natCast]
      rw [h2]
      ring
    have hcn : c ≠ 0 := by
      intro h0
      have h2 := h1 m0
      rw [h0, zero_mul] at h2
      exact hc0 ((map_eq_zero (galoisExtendCompletion σ)).1 h2)
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, FormDecomposition.galois_smul_mul₂, FormDecomposition.galois_smul_inv, h1, h1]
    field_simp

end
end AbsoluteGrothendieck.W77.LimitChowForm
