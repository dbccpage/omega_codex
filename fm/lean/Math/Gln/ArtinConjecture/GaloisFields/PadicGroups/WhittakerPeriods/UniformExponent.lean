import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.UniformPeriodBound
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.InvariantInnerProduct
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.SupportAndSize
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.PeriodBound
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.UniformSizeExponent
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5e_db3
open ArtinGaloisProofs.WhittakerVectorSizeBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula
open ArtinGaloisProofs.WhittakerPeriodBounds (WhittakerFunctionOfVector₂ Wf_mem periodBilinForm periodBilinForm_invariant phi_zero phi_eq per_eq per_smul_right ell_of_isCInd_of_irreducible_charpoly conj_unit)

theorem main (hW : CompactInductionWhittakerVector) (hDu : DualCompactInductionWhittakerVector) (hP : PairCIndSt) (hU : WhittakerFunctionalUnique) (hS : SupercuspidalWhittakerMirabolicSupport) (hE : EllipticLevelIsSupercuspidal) :
    DeepMatrixCoefficientUniformSize := by
  intro m
  refine ⟨(Kx m : ℝ) + 1, by positivity, ?_⟩
  intro F k _ _ _ _ _ G Q hun _ _
  obtain ⟨C, hC0, hC⟩ := per_bound3 Q m
  refine ⟨C, hC0, ?_⟩
  intro e ϖ ψ₀ β L σ₁ σ₂ he hu hψ hβ hL hc hg hD
  have hs : σ₁.SC := hE _ _ e σ₁ (by omega) (ell_of_isCInd_of_irreducible_charpoly he hu hψ hβ hL hc)
  have hu0 : PsiUnr Q.D.ψ := hun.1
  obtain ⟨T, hT, hr, hp⟩ := hc
  obtain ⟨t, -, v₁, a, P₀, ⟨d, hd, hrat⟩, -, -, hsupp, hval, hPa₀, hψu, hfix⟩ :=
    hW _ Q.D (m + 1) e ϖ ψ₀ β L σ₁ T (by omega) he hu hψ hβ hL hu0 hT hr hp
  have ha : a ≠ 0 := fun h => by rw [h, map_zero] at hPa₀; exact zero_ne_one hPa₀
  have hev : ∀ u : Q.x.G (m + 1), IsUpperUnitriangularLocal u → (∀ i j, ‖(t⁻¹ * u * t).val i j‖ ≤ 1) →
      L.ρ (t⁻¹ * u * t) a = superdiagonalCharacter Q.D.ψ u • a := fun u h1 h2 => (hψu u h1 h2).1
  obtain ⟨P, hPa, hPeq, hbd⟩ := exists_P2 L hu he hL Q.D.ψ t ha
    (fun u hu' => hev u.1 u.2 (norm_entry_le_one_of_mem_maximalCompact hu'))
  obtain ⟨Λ₁, hΛ₁, hone, hw1⟩ := whittakerFunctional_cInd_support_norm_le L (by omega) σ₁ T hr hp Q.D.ψ t a P hPa hPeq hbd v₁ hsupp hval
  have hdi : (t⁻¹).val = Matrix.diagonal (fun i => ((d i)⁻¹ : Q.x.K)) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hd, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    exact mul_inv_cancel₀ (d i).ne_zero
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by rw [← Q.hDm.1]; exact Q.Dm.cont
  have hne' : (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) ≠ 1 := by rw [← Q.hDm.1]; exact Q.Dm.ne
  obtain ⟨W0, ⟨Λ₀, b₀, hΛ₀, rfl⟩, hW0⟩ := hg _ hc' hne'
  have h0 : Λ₀ ≠ 0 := fun h => hW0 (funext fun g => by simp [h])
  let B := periodBilinForm Q hS hs hΛ₁ (show IsWhittakerFunctional Q.D.ψ⁻¹ σ₂ Λ₀ from hΛ₀)
  have hinv : ∀ g a b, B (σ₁.π g a) (σ₂.π g b) = B a b := fun g a b => periodBilinForm_invariant Q hS hs hD hΛ₁ hΛ₀ g a b
  have key : ∀ (Λ : σ₂.V →ₗ[ℂ] ℂ) (c : ℂ), Λ = c • Λ₀ → ∀ (b : σ₂.V) (g : Q.x.G (m + 1)),
      Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁) (WhittakerFunctionOfVector₂ σ₂ Λ b) g.val = c * B v₁ (σ₂.π g b) := by
    intro Λ c hc b g
    rw [phi_eq, hc]
    show _ = c * Q.per _ _
    rw [← per_smul_right]
    rfl
  have hW1 : WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁ 1 = 1 := by simp [WhittakerFunctionOfVector₂, hone]
  by_cases hB : B = 0
  · obtain ⟨g, hg0⟩ : ∃ g, Λ₀ (σ₂.π g b₀) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hW0 (funext fun g => by simpa using hn g)
    let b := (Λ₀ (σ₂.π g b₀))⁻¹ • σ₂.π g b₀
    have hz : ∀ s, Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁) (WhittakerFunctionOfVector₂ σ₂ Λ₀ b) s = 0 := fun s => by
      by_cases hs0 : s.det = 0
      · exact phi_zero Q _ _ hs0
      · have := key Λ₀ 1 (one_smul ℂ Λ₀).symm b (GeneralLinearGroup.mkOfDetNeZero s hs0)
        rw [hB] at this
        simpa using this
    refine ⟨_, Wf_mem hΛ₁ v₁, _, Wf_mem hΛ₀ b, hW1, by simp [WhittakerFunctionOfVector₂, b, hg0], d, hrat, fun s h => absurd (hz s) h,
      fun s X _ => ?_, fun s _ _ => ?_⟩
    · simp only [hz, and_self]
    · rw [hz, norm_zero]; positivity
  · obtain ⟨T₂, hT₂, hr₂, hp₂, hpair⟩ :=
      hP _ (m + 1) e ϖ ψ₀ β L σ₁ σ₂ T B (by omega) he hu hψ hβ hL hT hr hp hB hinv
    have hψu' : ∀ u : Q.x.G (m + 1), IsUpperUnitriangularLocal u → (∀ i j, ‖(t⁻¹ * u * t).val i j‖ ≤ 1) →
        L.ρ (t⁻¹ * u * t) a = superdiagonalCharacter Q.D.ψ u • a ∧ ∀ v, P₀ (L.ρ (t⁻¹ * u * t) v) = superdiagonalCharacter Q.D.ψ u * P₀ v := hψu
    have hPu : ∀ u : Q.x.G (m + 1), IsUpperUnitriangularLocal u → (∀ i j, ‖(t⁻¹ * u * t).val i j‖ ≤ 1) →
        L.ρ (t⁻¹ * u * t) a = superdiagonalCharacter Q.D.ψ u • a ∧ ∀ v, P (L.ρ (t⁻¹ * u * t) v) = superdiagonalCharacter Q.D.ψ u * P v := by
      intro u h1 h2
      refine ⟨hev u h1 h2, fun v => ?_⟩
      exact hPeq ⟨u, h1⟩ (ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.mem_maximalCompact_of_integral_of_det_eq_one h2 (by
        show (t⁻¹ * u * t).val.det = 1
        rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.uni_det h1, mul_one,
          ← Matrix.det_mul, Units.inv_mul, Matrix.det_one])) v
    obtain ⟨Λ', v₂', c₂, hc₂, -, -, hsupp₂', hval₂', hfix₂'⟩ :=
      hDu _ Q.D (m + 1) e ϖ ψ₀ β L σ₂ T₂ t a P (by omega) he hu hψ hβ hL hu0 hT₂ hr₂ hp₂ hPa hPu
    set v₂ := c₂⁻¹ • v₂' with hv₂
    have hsupp₂ : ∀ y, T₂ v₂ y ≠ 0 → ∃ k ∈ CenterMulIntegralPoints Q.x (m + 1), y = k * t⁻¹ := fun y hy =>
      hsupp₂' y fun h => hy (by simp [hv₂, h])
    have hval₂ : T₂ v₂ t⁻¹ = P := by rw [hv₂, map_smul, Pi.smul_apply, hval₂', inv_smul_smul₀ hc₂]
    obtain ⟨Λ₂, hΛ₂, hone₂, hw2⟩ := whittakerFunctional_cIndDual_support_norm_le L (by omega) σ₂ T₂ hr₂ hp₂ Q.D.ψ t a P hPa hev hbd v₂ hsupp₂ hval₂
    obtain ⟨c, hc⟩ := hU _ _ hc' hne' _ σ₂ Λ₀ Λ₂ hΛ₀ hΛ₂ h0
    have hphi : ∀ g : Q.x.G (m + 1),
        Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁) (WhittakerFunctionOfVector₂ σ₂ Λ₂ v₂) g.val = c * T₂ v₂ (t⁻¹ * g) a := fun g => by
      rw [key Λ₂ c hc, hpair v₁ _ {t⁻¹} (by simp) (fun y h => ⟨t⁻¹, Finset.mem_singleton_self _, hsupp y h⟩),
        Finset.sum_singleton, hp₂, hval]
    have hcC : ‖c‖ ≤ C * (Q.x.q : ℝ) ^ (((Kx m : ℝ) + 1) * (e : ℝ)) := by
      have h1 := phi_eq Q σ₂ (WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁) Λ₂ v₂ 1
      rw [hphi, mul_one, hval₂, hPa, mul_one, map_one, Module.End.one_apply, per_eq] at h1
      rw [h1]
      exact (hC e d t _ _ (by omega) hd hrat hw1 hw2).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q.le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hC0.le)
    refine ⟨_, Wf_mem hΛ₁ v₁, _, Wf_mem hΛ₂ v₂, hW1, by simp [WhittakerFunctionOfVector₂, hone₂], d, hrat, fun s hne => ?_,
      fun s X hX => ?_, fun s hs1 hs2 => ?_⟩
    · have hs0 : s.det ≠ 0 := fun h => hne (phi_zero Q _ _ h)
      obtain ⟨gs, rfl⟩ : ∃ gs : Q.x.G (m + 1), gs.val = s := ⟨GeneralLinearGroup.mkOfDetNeZero s hs0, rfl⟩
      rw [hphi] at hne
      have hne2 : T₂ v₂ (t⁻¹ * gs) ≠ 0 := fun h => hne (by simp [h])
      obtain ⟨k, ⟨z, k₀, hk₀, rfl⟩, hk⟩ := hsupp₂ _ hne2
      refine ⟨z, k₀.val, hk₀.1, ?_⟩
      have : gs = t * (RamanujanSelberg.blockScalarDiagonal (m + 1) z * k₀ * t⁻¹) := by rw [← hk]; group
      rw [this, Units.val_mul, Units.val_mul, Units.val_mul, ArtinGaloisProofs.a5_e1b.scalarMatrix_val_eq_smul, hdi, hd, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    · obtain ⟨g, hgv⟩ := conj_unit hu (by omega : 1 ≤ e) t X hX
      rw [← hdi, ← hd, ← hgv]
      have hfix₂ : σ₂.π g v₂ = v₂ := by rw [hv₂, map_smul, hfix₂' X g hX hgv]
      by_cases hs0 : s.det = 0
      · simp [phi_zero Q _ _ hs0, phi_zero Q, Matrix.det_mul, hs0]
      · obtain ⟨gs, rfl⟩ : ∃ gs : Q.x.G (m + 1), gs.val = s := ⟨GeneralLinearGroup.mkOfDetNeZero s hs0, rfl⟩
        dsimp only
        rw [← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul, key Λ₂ c hc, key Λ₂ c hc, key Λ₂ c hc]
        refine ⟨?_, ?_⟩
        · congr 1
          conv_rhs => rw [← hinv g⁻¹]
          rw [show σ₁.π g⁻¹ v₁ = v₁ from ?_, map_mul]
          · rfl
          · conv_lhs => rw [← hfix X g hX hgv]
            rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        · rw [map_mul, Module.End.mul_apply, hfix₂]
    · by_cases h0' : Q.SplitTestFunctionOfWhittaker (WhittakerFunctionOfVector₂ σ₁ Λ₁ v₁) (WhittakerFunctionOfVector₂ σ₂ Λ₂ v₂) s = 0
      · rw [h0', norm_zero]; positivity
      have hs0 : s.det ≠ 0 := fun h => h0' (phi_zero Q _ _ h)
      obtain ⟨gs, rfl⟩ : ∃ gs : Q.x.G (m + 1), gs.val = s := ⟨GeneralLinearGroup.mkOfDetNeZero s hs0, rfl⟩
      rw [hphi]
      obtain ⟨κ, hκ, hke⟩ := hsupp₂ _ (fun h => h0' (by rw [hphi, h, LinearMap.zero_apply, mul_zero]))
      have hdet : κ.val.det = gs.val.det := by
        have h2 : κ = t⁻¹ * gs * t := by rw [hke, inv_mul_cancel_right]
        rw [h2, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
          Units.inv_mul, Matrix.det_one, one_mul]
      have hko := mem_maximalCompact_of_norm_det_bounds hκ (by omega) hu (by rw [hdet]; exact hs1) (by rw [hdet]; exact hs2)
      have hmem : T₂ v₂ ∈ cIndDSet L := hr₂ ▸ Set.mem_range_self v₂
      rw [norm_mul, hke, hmem.1 _ hκ, hval₂, LinearMap.comp_apply]
      exact (mul_le_mul hcC (hbd _ (inv_mem hko)) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

end ArtinGaloisProofs.a5e_db3

theorem ArtinGalois.EllipticWhittakerLocal.deepUniformSizeOfPairing_holds : ArtinGalois.EllipticWhittakerLocal.DeepUniformSizeOfPairing := by
  unfold ArtinGalois.EllipticWhittakerLocal.DeepUniformSizeOfPairing
  intro hW hDu hP _ hU hS hE
  exact ArtinGaloisProofs.a5e_db3.main hW hDu hP hU hS hE
