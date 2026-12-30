import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FormDecomposition.GaloisAction

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem linProd_ne_zero {Ω : Type} [Field Ω] {n δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) (hc : c ≠ 0)
    (hy : ∀ i, y i ≠ 0) : linProd c y ≠ 0 := by
  classical
  refine mul_ne_zero (by simpa using hc) (Finset.prod_ne_zero_iff.2 fun i _ h => hy i (funext fun j => ?_))
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at h2
  simpa [Finsupp.single_eq_single_iff] using h2

theorem map_galoisExtendCompletion_map_of_mul_eq_one (σ τ : padicAbsGaloisGroup p) (h : σ * τ = 1) {ι : Type} (f : MvPolynomial ι ℂ_[p]) :
    MvPolynomial.map (galoisExtendCompletion σ) (MvPolynomial.map (galoisExtendCompletion τ) f) = f := by
  ext d
  rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_map]
  change σ • τ • f.coeff d = _
  rw [← FormDecomposition.galois_mul_smul, h, FormDecomposition.galois_one_smul₂]

theorem chAt_map {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] {n : ℕ}
    (s : ℂ_[p] →+* ℂ_[p]) (γ : Ω →+* Ω') (h : ∀ a, γ (algebraMap ℂ_[p] Ω a) = algebraMap ℂ_[p] Ω' (s a))
    (P : BigradedPolynomial p n) (t : Fin n → Ω) :
    polynomialInSecondVariables p (MvPolynomial.map s P) (fun j => γ (t j)) = MvPolynomial.map γ (polynomialInSecondVariables p P t) := by
  unfold polynomialInSecondVariables
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => rcases i with j | j <;> simp [hP]

theorem isChow_map_galoisExtendCompletion₃ {X : Ctx p} {M : L0.Mod X} (z : Pt M) (δ : ℕ) (Ch : BigradedPolynomial p (M.d + 1)) (hC : IsChow p z δ Ch)
    (σ : padicAbsGaloisGroup p) (γ : z.G.CC ≃+* z.G.CC) (h1 : ∀ a, γ (z.G.io a) = z.G.io (σ • a)) (h2 : ∀ j, γ (z.G.θ j) = z.G.θ j)
    (h3 : ∀ y, z.IsVisible₂ y → z.IsVisible₂ fun j => γ (y j)) (h4 : ∀ y, z.IsVisible₂ y → z.IsVisible₂ fun j => γ.symm (y j)) :
    IsChow p z δ (MvPolynomial.map (galoisExtendCompletion σ) Ch) := by
  obtain ⟨hB, hN, c, y, hc, hv, hu, heq⟩ := hC
  refine ⟨fun d hd => hB ?_, fun f hf => ?_, γ c, fun i j => γ (y i j), by simpa using hc, fun i => h3 _ (hv i),
    fun y' hy' => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  · have h := map_dvd (MvPolynomial.map (galoisExtendCompletion σ⁻¹)) hf
    rw [map_galoisExtendCompletion_map_of_mul_eq_one _ _ (inv_mul_cancel σ), MvPolynomial.map_rename] at h
    have h5 := (hN _ h).map (MvPolynomial.map (galoisExtendCompletion σ))
    rwa [map_galoisExtendCompletion_map_of_mul_eq_one _ _ (mul_inv_cancel σ)] at h5
  · refine (existsUnique_congr fun i => ⟨?_, ?_⟩).1 (hu _ (h4 _ hy'))
    · rintro ⟨la, h⟩
      refine ⟨γ la, funext fun j => ?_⟩
      have h5 : γ.symm (y' j) = la * y i j := congrFun h j
      change y' j = γ la * γ (y i j)
      rw [← map_mul, ← h5, RingEquiv.apply_symm_apply]
    · rintro ⟨la, h⟩
      refine ⟨γ.symm la, funext fun j => ?_⟩
      have h5 : y' j = la * γ (y i j) := congrFun h j
      change γ.symm (y' j) = γ.symm la * y i j
      rw [h5, map_mul, RingEquiv.symm_apply_apply]
  · have h := chAt_map (galoisExtendCompletion σ) (γ : z.G.CC →+* z.G.CC) h1 Ch z.G.θ
    simp only [RingEquiv.coe_toRingHom, h2] at h
    rw [show polynomialInSecondVariables p (MvPolynomial.map (galoisExtendCompletion σ) Ch) z.G.θ = _ from h, heq]
    simp [linProd, map_prod, map_sum]

theorem exists_chowForm_splitting_on_hyperplanes (hI : In p) {X : Ctx p} (hG : G0 X) (M : L0.Mod X) (z : Pt M) (hM : M.IsFull) (hz : z.Level) :
    ∃ δ Ch, δ < M.R ∧ (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ Ch ∧
      ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 → (Supp p Ch y' ↔ ∃ y0, z.IsVisible₂ y0 ∧ Spec p y0 y')) ∧
      (∀ y, z.IsVisible₂ y → ∑ j, z.G.θ j * y j = 0) ∧
      ∀ (σ : padicAbsGaloisGroup p) (γ : z.G.CC ≃+* z.G.CC), (∀ a, γ (z.G.io a) = z.G.io (σ • a)) → (∀ j, γ (z.G.θ j) = z.G.θ j) →
        (∀ y, z.IsVisible₂ y → z.IsVisible₂ fun j => γ (y j)) → (∀ y, z.IsVisible₂ y → z.IsVisible₂ fun j => γ.symm (y j)) →
        ∃ c : ℂ_[p], ∀ d, σ • Ch.coeff d = c * Ch.coeff d := by
  obtain ⟨δ, Ch, hδ, hC, hsw, hU, hΩ⟩ := hI.chow X hG.1 hG.2.1 hG.2.2 M z hM hz
  obtain ⟨c, y, hc, hvis, hun, heq⟩ := hC.2.2
  have hne' : polynomialInSecondVariables p Ch z.G.θ ≠ 0 := by rw [heq]; exact linProd_ne_zero c y hc fun i => (hvis i).1
  have hne : Ch ≠ 0 := by
    intro h0
    rw [h0] at hne'
    exact hne' (by simp [polynomialInSecondVariables])
  have hF : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ Ch ∧
      ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 → (Supp p Ch y' ↔ ∃ y0, z.IsVisible₂ y0 ∧ Spec p y0 y') :=
    fun Ω _ _ _ => hI.link Ω (M.d + 1) δ Ch {y' | ∃ y0, z.IsVisible₂ y0 ∧ Spec p y0 y'} hne hC.1 hsw
      fun t ht => (hΩ Ω t).2 ht
  refine ⟨δ, Ch, hδ, hF, fun y' hy' => ?_, fun σ γ h1 h2 h3 h4 => ?_⟩
  · exact (((hI.pts z.G.CC _ δ Ch (hF _).1).2.1 _ c y hne' heq y' hy'.1).1 (hun y' hy').exists).1
  · obtain ⟨-, c', h⟩ := hU δ _ (isChow_map_galoisExtendCompletion₃ z δ Ch hC σ γ h1 h2 h3 h4)
    refine ⟨c', fun d => ?_⟩
    have h5 := congrArg (MvPolynomial.coeff d) h
    rwa [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_C_mul] at h5

end
end AbsoluteGrothendieck.W77.LimitChowForm
