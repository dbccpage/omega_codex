import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.FunctionalEquationPairs
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.FourierTransformGL1
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetCases
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem case_one (D : Ms x) (σ : Irr x 1) (τ : Irr x 1) (hτ : ∀ g a, τ.π g a = (((1 : x.Kˣ →* ℂˣ) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • a)
    (ρ' : Irr x 1) (μ : Measure (x.G 1)) [μ.IsHaarMeasure] (B : σ.V →ₗ[ℂ] ρ'.V →ₗ[ℂ] ℂ) (hB : B ≠ 0) {P Pd ε : ℂ → ℂ}
    (h : HasLocalFactors x {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹, ∃ φ : (Fin 1 → x.K) → ℂ, IsLocallyConstant φ ∧
      HasCompactSupport φ ∧ Ψ = (RankinSelbergIntegralEqualRank D W W' φ, RankinSelbergIntegralEqualRank D (tilde W) (tilde W') (hat D φ))} P Pd ε) :
    HasLocalFactors x (ArtinGalois.Z.godementJacquetPairs D μ B) P Pd ε := by
  obtain ⟨ω, hωc, hω⟩ := cc1 σ
  obtain ⟨κ, κ0, hκ⟩ := exists_zetaIntegral_eq_mul_intN D μ
  let e : (Fin 1 → x.K) ≃ₜ Matrix (Fin 1) (Fin 1) x.K :=
    { toFun := fun b => Matrix.of fun _ => b
      invFun := fun u => u 0
      left_inv := fun b => rfl
      right_inv := fun u => by ext i j; obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
      continuous_toFun := continuous_pi fun _ => continuous_id
      continuous_invFun := continuous_apply 0 }
  let I : (x.Kˣ →* ℂˣ) → (Matrix (Fin 1) (Fin 1) x.K → ℂ) → ℂ → ℂ := fun χ F s =>
    iwasawaIntegral₂ D fun g : x.G 1 => F g.val * (χ (GeneralLinearGroup.det g) : ℂ) * (‖g.val.det‖ : ℂ) ^ s
  have gj : ∀ (χ : x.Kˣ →* ℂˣ), Continuous χ → ∀ (F : Matrix (Fin 1) (Fin 1) x.K → ℂ), Nice F → ∀ (d : ℂ)
      (f : x.G 1 → ℂ), (∀ g, f g = d * (χ (GeneralLinearGroup.det g) : ℂ)) →
      ArtinGalois.Z.Far (godementJacquetZeta₂ μ F f) fun s => d * κ * I χ F s := by
    intro χ hχ F hF d f hf
    obtain ⟨c, hc⟩ := hκ χ hχ F hF
    refine ⟨c, fun s hs => ?_⟩
    show _ = d * κ * I χ F s
    rw [mul_assoc d κ, ← hc s hs, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp [hf g]
    ring
  have psi : ∀ (φ : (Fin 1 → x.K) → ℂ) (F : Matrix (Fin 1) (Fin 1) x.K → ℂ), (∀ l, F l = φ (l 0)) →
      ∀ (χ : x.Kˣ →* ℂˣ) (W W' : x.G 1 → ℂ) (r : ℂ), (∀ g, W g * W' g = r * (χ (GeneralLinearGroup.det g) : ℂ)) →
      ∀ s, RankinSelbergIntegralEqualRank D W W' φ s = r * I χ F s := by
    intro φ F hF χ W W' r hW s
    show iwasawaIntegral₂ D _ = r * iwasawaIntegral₂ D _
    rw [← intN_const_mul₄]
    congr 1
    funext g
    rw [hW g, hF]
    simp [Fin.last]
    ring
  refine functionalEquation_transfer_of_span h ?_ ?_
  · rintro Ψ ⟨a, b, φ, ⟨hφ, -⟩, rfl⟩
    obtain ⟨f1, f2⟩ : IsLocallyConstant φ ∧ HasCompactSupport φ := hφ
    have l1 : IsLocallyConstant (φ ∘ e) := f1.comp_continuous e.continuous
    have l2 : HasCompactSupport (φ ∘ e) := f2.comp_homeomorph e
    refine ⟨(B a b * κ) • (RankinSelbergIntegralEqualRank D (fun g => 1 * (ω (GeneralLinearGroup.det g) : ℂ))
      (fun g => 1 * ((1 : x.Kˣ →* ℂˣ) (GeneralLinearGroup.det g) : ℂ)) (φ ∘ e),
      RankinSelbergIntegralEqualRank D (tilde fun g => 1 * (ω (GeneralLinearGroup.det g) : ℂ))
      (tilde fun g => 1 * ((1 : x.Kˣ →* ℂˣ) (GeneralLinearGroup.det g) : ℂ)) (hat D (φ ∘ e))),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, const_mul_character_mem_whittaker σ ω hω _ 1, _, const_mul_character_mem_whittaker τ 1 hτ _ 1, φ ∘ e, l1, l2, rfl⟩),
      ?_, ?_⟩
    · obtain ⟨c, hc⟩ := gj ω hωc φ (nice_of_isLocallyConstant_of_hasCompactSupport φ f1 f2) (B a b) (fun g => B (σ.π g a) b) (fun g => by simp [hω, mul_comm])
      refine ⟨c, fun s hs => (hc s hs).trans ?_⟩
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      rw [psi (φ ∘ e) φ (fun l => congrArg φ (e.apply_symm_apply l).symm) ω _ _ 1 (fun g => by simp)]
      ring
    · have hn : godementJacquetFourier D φ = fun l => hat D (φ ∘ e) (l 0) := funext fun l => godementJacquetFourier_eq D φ l
      obtain ⟨c, hc⟩ := gj ω⁻¹ hωc.inv (godementJacquetFourier D φ) (hn ▸ nice_hat D _ l1 l2) (B a b) (fun g => B (σ.π g⁻¹ a) b)
        (fun g => by simp [hω, map_inv, mul_comm])
      refine ⟨c, fun s hs => (hc s hs).trans ?_⟩
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [psi (hat D (φ ∘ e)) (godementJacquetFourier D φ) (fun l => congrFun hn l) ω⁻¹ _ _ 1 (fun g => by simp [tilde1, map_inv])]
      ring
  · rintro _ ⟨W, hW, W', hW', φ, l1, l2, rfl⟩
    obtain ⟨c, rfl⟩ := exists_eq_const_mul_of_mem_whittaker σ ω hω _ hW
    obtain ⟨c', rfl⟩ := exists_eq_const_mul_of_mem_whittaker τ 1 hτ _ hW'
    obtain ⟨a, b, hab⟩ : ∃ a b, B a b ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hB (LinearMap.ext fun a => LinearMap.ext fun b => hh a b)
    have f1 : IsLocallyConstant (φ ∘ e.symm) := l1.comp_continuous e.symm.continuous
    have f2 : HasCompactSupport (φ ∘ e.symm) := l2.comp_homeomorph e.symm
    refine ⟨(c * c' / (B a b * κ)) • (godementJacquetZeta₂ μ (φ ∘ e.symm) (fun g => B (σ.π g a) b),
      godementJacquetZeta₂ μ (godementJacquetFourier D (φ ∘ e.symm)) fun g => B (σ.π g⁻¹ a) b),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, φ ∘ e.symm, ⟨⟨f1, f2⟩, by simp⟩, rfl⟩), ?_⟩
    obtain ⟨r, hr⟩ := gj ω hωc (φ ∘ e.symm) (nice_of_isLocallyConstant_of_hasCompactSupport _ f1 f2) (B a b) (fun g => B (σ.π g a) b) (fun g => by simp [hω, mul_comm])
    refine ⟨r, fun s hs => ?_⟩
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [psi φ (φ ∘ e.symm) (fun l => rfl) ω _ _ (c * c') (fun g => by simp; ring)]
    refine (congrArg (c * c' / (B a b * κ) * ·) (hr s hs)).trans ?_
    field_simp

theorem case_many (D : Ms x) (σ : Irr x n) (τ : Irr x 1) (hτ : ∀ g a, τ.π g a = (((1 : x.Kˣ →* ℂˣ) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • a)
    (μ : Measure (x.G n)) (ρ' : Irr x n) (B : σ.V →ₗ[ℂ] ρ'.V →ₗ[ℂ] ℂ) {P Pd ε : ℂ → ℂ}
    (hA : ∀ Ψ ∈ ArtinGalois.Z.godementJacquetPairs D μ B, ∃ (r : ℕ) (W : Fin r → x.G n → ℂ), (∀ i, W i ∈ σ.Wh D.ψ) ∧
      ArtinGalois.Z.Far Ψ.1 (fun s => ∑ i, RankinSelbergIntegralLowerRank D 0 (W i) (fun _ : x.G 1 => 1) s) ∧
      ArtinGalois.Z.Far Ψ.2 fun s => ∑ i, RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (W i))) (fun _ : x.G 1 => 1) s)
    (hB : ∀ W ∈ σ.Wh D.ψ, ∃ Z ∈ Submodule.span ℂ (Prod.fst '' ArtinGalois.Z.godementJacquetPairs D μ B),
      ArtinGalois.Z.Far Z (RankinSelbergIntegralLowerRank D 0 W fun _ : x.G 1 => 1))
    (h : HasLocalFactors x {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹,
      Ψ = (RankinSelbergIntegralLowerRank D 0 W W', RankinSelbergIntegralLowerRank D (n - 1 - 1) (partialLongWeylTranslate 1 (tilde W)) (tilde W'))} P Pd ε) :
    HasLocalFactors x (ArtinGalois.Z.godementJacquetPairs D μ B) P Pd ε := by
  have one : (fun _ : x.G 1 => (1 : ℂ)) ∈ τ.Wh D.ψ⁻¹ := by simpa using const_mul_character_mem_whittaker τ 1 hτ D.ψ⁻¹ 1
  have t1 : tilde (fun _ : x.G 1 => (1 : ℂ)) = fun _ => 1 := funext fun g => by rw [tilde1]
  refine functionalEquation_transfer_of_span h ?_ ?_
  · intro Ψ hΨ
    obtain ⟨r, W, hW, a, b⟩ := hA Ψ hΨ
    refine ⟨∑ i, (RankinSelbergIntegralLowerRank D 0 (W i) (fun _ : x.G 1 => (1 : ℂ)),
        RankinSelbergIntegralLowerRank D (n - 1 - 1) (partialLongWeylTranslate 1 (tilde (W i))) (tilde fun _ : x.G 1 => (1 : ℂ))),
      Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, hW i, _, one, rfl⟩, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := a
      exact ⟨c, fun s hs => by rw [hc s hs, Prod.fst_sum, Finset.sum_apply]⟩
    · obtain ⟨c, hc⟩ := b
      exact ⟨c, fun s hs => by rw [hc s hs, Prod.snd_sum, Finset.sum_apply, t1, Nat.sub_sub]⟩
  · rintro _ ⟨W, hW, W', hW', rfl⟩
    obtain ⟨r, rfl⟩ := exists_eq_const_mul_of_mem_whittaker τ 1 hτ _ hW'
    obtain ⟨Z, hZ, c, hc⟩ := hB W hW
    obtain ⟨Ψ, hΨ, rfl⟩ := lift_fst hZ
    refine ⟨r • Ψ, Submodule.smul_mem _ _ hΨ, c, fun s hs => ?_⟩
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hc s hs]
    unfold RankinSelbergIntegralLowerRank
    rw [← intN_const_mul₄]
    congr 1
    funext g
    simp
    ring

end ArtinGaloisProofs.GodementJacquetCases

theorem ArtinGalois.Z.godementJacquetGenericOfJPSS_holds : ArtinGalois.Z.GodementJacquetGenericOfJPSS := by
  unfold ArtinGalois.Z.GodementJacquetGenericOfJPSS
  intro _ hA hB L x n σ ρ' B μ Φ hn hσ hμ hB0 hinv hdeg D V' hd
  obtain ⟨-, -, hL⟩ := L.h
  have hτ := ArtinGaloisProofs.GodementJacquetCases.trivIrr_π (x := x)
  have hT := ArtinGaloisProofs.GodementJacquetCases.weilDeligne_one_trivial_of_det_eq_one (L.r x 1 (ArtinGaloisProofs.GodementJacquetCases.trivIrr x)) (fun w => by
    rw [hL.cc x 1 (ArtinGaloisProofs.GodementJacquetCases.trivIrr x) 1 ArtinGaloisProofs.GodementJacquetCases.trivIrr_cc w]; simp)
  obtain ⟨U, U', hU, hUd, hE⟩ := ArtinGaloisProofs.GodementJacquetCases.local_factors_tensor_trivial_parameter (L.r x n σ) V' _ hT.1 hT.2 hd (n * 1) (Nat.mul_one n)
  obtain ⟨e1, e2, e3⟩ := hE L.ε Φ D.ψ
  have hLE := hL.pair x D n 1 σ (ArtinGaloisProofs.GodementJacquetCases.trivIrr x) U U' Φ one_pos hσ (ArtinGaloisProofs.GodementJacquetCases.generic1 _) hU hUd hdeg
    1 ArtinGaloisProofs.GodementJacquetCases.trivIrr_cc
  rw [e1, e2] at hLE
  simp only [MonoidHom.one_apply, Units.val_one, one_pow, one_mul, e3] at hLE
  by_cases h2 : 2 ≤ n
  · exact ArtinGaloisProofs.GodementJacquetCases.case_many D σ _ hτ μ ρ' B (hA L x n σ ρ' B μ Φ hn hσ hμ hB0 hinv hdeg h2 D)
      (hB L x n σ ρ' B μ Φ hn hσ hμ hB0 hinv hdeg h2 D) (hLE.1 h2)
  · obtain rfl : n = 1 := by omega
    exact ArtinGaloisProofs.GodementJacquetCases.case_one D σ _ hτ ρ' μ B hB0 (hLE.2 0 rfl rfl)
