import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Automorphy.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseAutomorphy₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WhittakerSeriesGluing (modulus_mul₄ modulus_one₃ modulus_pow₄ cong_mono unramified_insert_insert uw_eq_tsum)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem awt_aT_mul_inv_zero (hpsi : St_psi) (a₁ : G k m → ℂ) (ω : G k (m + 1) → ℂ) (m₀ : G k m →₀ ℂ) (d₀ h₀ : G k m) :
    mirabolicTwistedWeight (aT a₁ ω m₀ (d₀ * h₀)) d₀⁻¹ 0 = aT a₁ ω m₀ h₀ := by
  funext h
  have e : h * d₀⁻¹ * (d₀ * h₀) = h * h₀ := by group
  have e0 : lastEntry (h.val *ᵥ (0 : Fin m → Ad k)) = 0 := by simp [lastEntry]
  unfold mirabolicTwistedWeight aT
  rw [e, e0, GeneralLinearForms.Proofs₂.LocalWhittakerTest.psi_zero hpsi, one_mul]

theorem modulus_prod₃ {S : Set (Pl k)} {ι : Type} (s : Finset ι) (M : ι → (Ad k)ˣ) (h : ∀ j ∈ s, IsModulus₂ S (M j)) : IsModulus₂ S (∏ j ∈ s, M j) :=
  Finset.prod_induction M (IsModulus₂ S) (fun _ _ => modulus_mul₄) (modulus_one₃ S) h

theorem prod_le {S : Set (Pl k)} {ι : Type} (s : Finset ι) (M : ι → (Ad k)ˣ) (h : ∀ j ∈ s, IsModulus₂ S (M j)) (j : ι) (hj : j ∈ s) (v : Pl k) :
    ‖pv v (∏ i ∈ s, M i).val‖ ≤ ‖pv v (M j).val‖ := by
  rw [← Finset.mul_prod_erase s M hj, Units.val_mul, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((modulus_prod₃ (s.erase j) M fun i hi => h i (Finset.mem_of_mem_erase hi)).2.1 v)

theorem uw_eq_sum_mul_uw {N : ℕ} (c : Fin N → ℂ) (α : Fin N → G k m → ℂ) (af : G k m → ℂ) (haf : ∀ h, af h = ∑ j, c j * α j h) (W : G k (m + 1) → ℂ) (g : G k (m + 1))
    (hs : ∀ j, Summable fun γ : RationalUnipotentCosets k m => W (uh (rat γ.out) * g) * α j (rat γ.out)) : uw af W g = ∑ j, c j * uw (α j) W g := by
  simp only [uw_eq_tsum, haf, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun j _ => by
    have := (hs j).mul_left (c j)
    refine this.congr fun γ => ?_
    ring)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun γ => by ring

theorem inv_lin {T : Finset (Pl k)} {N : ℕ} (c : Fin N → ℂ) (α : Fin N → G k m → ℂ) (af : G k m → ℂ) (haf : ∀ h, af h = ∑ j, c j * α j h) (𝒲 : Set (G k (m + 1) → ℂ))
    (hs : ∀ W ∈ 𝒲, ∀ g j, Summable fun γ : RationalUnipotentCosets k m => W (uh (rat γ.out) * g) * α j (rat γ.out))
    (M : Fin N → (Ad k)ˣ) (hM : ∀ j, IsModulus₂ T (M j)) (hI : ∀ j, Inv T (M j) (α j) 𝒲) : IsModulus₂ T (∏ j, M j) ∧ Inv T (∏ j, M j) af 𝒲 := by
  refine ⟨modulus_prod₃ _ _ fun j _ => hM j, fun W hW γ y hγ => ?_⟩
  rw [uw_eq_sum_mul_uw c α af haf W _ (hs W hW _), uw_eq_sum_mul_uw c α af haf W _ (hs W hW _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hI j W hW γ y (cong_mono (Finset.Subset.refl _) (fun v _ => prod_le _ _ (fun j _ => hM j) j (Finset.mem_univ _) v) hγ)]

theorem aut_of [IsTotallyReal k] {T : Finset (Pl k)} {M : (Ad k)ˣ} {af : G k m → ℂ} {R : (k →+* ℂ) → List (ℤ × ℂ)} {shT : G k (m + 1) → ℂ} (hM : IsModulus₂ T M) (hI : Inv T M af (WW R shT)) :
    Aut T af (FaT R shT) := by
  refine ⟨M, hM, ?_⟩
  rintro W ⟨f₀, y, hf₀, _, hW⟩ γ hγ
  have h := hI _ ⟨_, ⟨f₀, hf₀, rfl⟩, rfl⟩ γ y hγ
  have e1 : (fun g => W (g * rat γ)) = fun x => ArchimedeanConverse.WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) shT (x * (rat γ * y)) := by
    funext g; rw [hW, mul_assoc]
  have e2 : W = fun x => ArchimedeanConverse.WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) shT (x * y) := funext hW
  rw [e1]
  conv_rhs => rw [e2]
  exact h

end GeneralLinearForms.Proofs₂.ConverseAutomorphy₂
