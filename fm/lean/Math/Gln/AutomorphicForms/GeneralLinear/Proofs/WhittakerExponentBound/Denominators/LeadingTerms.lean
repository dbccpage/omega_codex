import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IntertwiningMaps.Invariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.SuperdiagonalDifference
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.OnePlace.AwayFromPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaximalCompactMembership
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.GodementJacquet.ConvolutionCommutation GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem localCongruence_conj (hc : AdelicGLComponentProperties k n) {v : Pl k} {M : (Ad k)ˣ} {x κ : GL (Fin n) (v.adicCompletion k)} (hx : InPrincipalCongruenceSubgroup₂ v M x) (hκ : κ ∈ KO v n) : InPrincipalCongruenceSubgroup₂ v M (κ⁻¹ * x * κ) := by
  refine ⟨mul_mem (mul_mem (inv_mem hκ) hx.1) hκ, fun a b => ?_⟩
  have e : (κ⁻¹ * x * κ).val - 1 = (κ⁻¹).val * (x.val - 1) * κ.val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, ← Units.val_mul κ⁻¹ κ, inv_mul_cancel, Units.val_one]
  rw [e, mul_apply]
  refine norm_sum_le_ultrametric₂ _ _ _ (norm_nonneg _) fun c _ => ?_
  rw [norm_mul, mul_apply]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((hc.ko v κ).1 hκ c b).1).trans ?_
  refine norm_sum_le_ultrametric₂ _ _ _ (norm_nonneg _) fun d _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((hc.ko v κ).1 hκ a d).2).trans (hx.2 d c)

theorem inK_ofv (hc : AdelicGLComponentProperties k n) (v : Pl k) {κ : G k n} (h : InAdelicMaximalCompact κ) : InAdelicMaximalCompact (awayFromPlace v κ) := by
  refine ⟨by rw [archComponent_ofv hc]; exact h.1, fun u => ?_⟩
  by_cases hu : u = v
  · subst hu; rw [localComponent_ofv_eq_one hc]; exact one_mem _
  · rw [localComponent_awayFromPlace_of_ne hc v u hu]; exact h.2 u

theorem inK_jFin (hc : AdelicGLComponentProperties k n) (v : Pl k) {x : GL (Fin n) (v.adicCompletion k)} (h : x ∈ KO v n) : InAdelicMaximalCompact (finitePlaceEmbedding v x : G k n) := by
  refine ⟨by rw [(hc.jF v x).1]; apply Units.ext; simp [transposeInverse₃], fun u => ?_⟩
  by_cases hu : u = v
  · subst hu; rw [(hc.jF u x).2.1]; exact h
  · rw [(hc.jF v x).2.2 u hu]; exact one_mem _

theorem main : ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → SymmetricFunctions.St_cos → GodementJacquet.St_ht → GodementJacquet.AdelicIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → GodementJacquet.St_lcF2 → GodementJacquet.St_rel → ForcedZeros.ExistsRepresentativeFamily → WhittakerExponentBound.St_eFm := by
  intro hhcm hcos hht hkk _ hC _ hlc2 hrel hkr k _ _ _ _ v _ μ hμ n a α S Φ r M σ s₀ Ψ hΨ hΦ0 hMG hInv hLev hSat hZ hs₀
  have hc := hC k n
  have H := hht k n
  have KK := hkk k n
  set gen : Set (G k n → ℂ) := {F | ∃ κ, InAdelicMaximalCompact κ ∧ F = fun g => Φ (g * κ)} with hgen
  set 𝒜 : Submodule ℂ (G k n → ℂ) := Submodule.span ℂ gen with h𝒜
  have hΦ𝒜 : Φ ∈ 𝒜 := Submodule.subset_span ⟨1, KK.1, by funext g; rw [mul_one]⟩
  have ind : ∀ (P : (G k n → ℂ) → Prop), (∀ κ, InAdelicMaximalCompact κ → P fun g => Φ (g * κ)) → P 0 → (∀ F F', P F → P F' → P (F + F')) → (∀ (c : ℂ) F, P F → P (c • F)) → ∀ F ∈ 𝒜, P F := by
    intro P h1 h2 h3 h4 F hF
    refine Submodule.span_induction (p := fun F _ => P F) (fun F hF => ?_) h2 (fun F F' _ _ a1 a2 => h3 F F' a1 a2) (fun c F _ a1 => h4 c F a1) hF
    obtain ⟨κ, hκ, rfl⟩ := hF
    exact h1 κ hκ
  have hkkA : ∀ F ∈ 𝒜, ∀ κ, InAdelicMaximalCompact κ → (fun g => F (g * κ)) ∈ 𝒜 := fun F hF κ hκ =>
    ind (fun F => (fun g => F (g * κ)) ∈ 𝒜) (fun κ₁ hκ₁ => Submodule.subset_span ⟨κ * κ₁, (KK.2.1 κ hκ).2.2.1 κ₁ hκ₁, by funext g; show Φ (g * κ * κ₁) = _; rw [mul_assoc]⟩)
      𝒜.zero_mem (fun F F' a1 a2 => 𝒜.add_mem a1 a2) (fun c F a1 => 𝒜.smul_mem c a1) F hF
  have hlevA : ∀ F ∈ 𝒜, ∀ x, InPrincipalCongruenceSubgroup₂ v M x → ∀ g, F (g * finitePlaceEmbedding v x) = F g := fun F hF x hx =>
    ind (fun F => ∀ g, F (g * finitePlaceEmbedding v x) = F g) (fun κ₁ hκ₁ g => by
        have e0 : ∀ (y : G k n) (x₁ : GL (Fin n) (v.adicCompletion k)), finitePlaceEmbedding v x * y = y * finitePlaceEmbedding v x →
            g * finitePlaceEmbedding v x * (y * finitePlaceEmbedding v x₁) = g * (y * finitePlaceEmbedding v x₁) * finitePlaceEmbedding v (x₁⁻¹ * x * x₁) := by
          intro y x₁ hcm
          simp only [map_mul, map_inv]
          calc g * finitePlaceEmbedding v x * (y * finitePlaceEmbedding v x₁) = g * (finitePlaceEmbedding v x * y) * finitePlaceEmbedding v x₁ := by group
            _ = g * (y * finitePlaceEmbedding v x) * finitePlaceEmbedding v x₁ := by rw [hcm]
            _ = _ := by group
        have e := e0 (awayFromPlace v κ₁) (gv v κ₁) (GlobalIntegralFactorization.comm_v hC v x (awayFromPlace v κ₁) (localComponent_ofv_eq_one hc v κ₁))
        rw [awayFromPlace_mul_localEmbedding] at e
        show Φ (g * finitePlaceEmbedding v x * κ₁) = Φ (g * κ₁)
        rw [e]; exact hLev _ _ ((KM_iff_near_jFin hc v M _).1 (localCongruence_conj hc hx (hκ₁.2 v))))
      (fun g => rfl) (fun F F' a1 a2 g => by show F _ + F' _ = F _ + F' _; rw [a1, a2]) (fun c F a1 g => by show c • F _ = c • F _; rw [a1]) F hF
  obtain ⟨J, iJ, κJ, hJne, hκJ, hperm⟩ := hkr k v n M
  have hq0 : (q v : ℂ) ≠ 0 := by
    have : 1 < q v := by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast (by linarith : q v ≠ 0)
  have hfd : Differentiable ℂ fun s => 1 - α * qs v s := by
    have hqsd : Differentiable ℂ (qs v) := by unfold qs; exact (differentiable_id.neg).const_cpow (Or.inl hq0)
    exact (differentiable_const _).sub ((differentiable_const _).mul hqsd)
  have hAd : Differentiable ℂ (dslope (fun s => 1 - α * qs v s) s₀) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem, differentiableOn_univ]; exact hfd
  have hAe : ∀ s, (s - s₀) * dslope (fun s => 1 - α * qs v s) s₀ s = 1 - α * qs v s := fun s => by
    have := sub_smul_dslope (fun s => 1 - α * qs v s) s₀ s
    simp only [smul_eq_mul] at this
    rw [this, hs₀, sub_self, sub_zero]
  have hRelΦ : Rel μ (TsF _) (finitePlaceEmbedding v) 𝒜 s₀ 1 (fun _ => 1) Φ := by
    refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => dslope (fun s => 1 - α * qs v s) s₀, fun _ => Ψ, fun _ => Φ, fun _ _ => 1, fun _ => Φ, σ,
      fun _ => ⟨hAd, hΨ, hΦ𝒜⟩, fun _ => ⟨differentiable_const _, hΦ𝒜⟩, by simp, fun s hs g => ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, pow_one, one_mul]
    rw [← mul_assoc, hAe, hZ s hs g]
  have R := hrel (v.adicCompletion k) μ (KO v) (TsF _) (hlc2 k v μ hμ) n (G k n) (finitePlaceEmbedding v) 𝒜 s₀ 1 (fun _ => 1)
  have hRelA : ∀ F ∈ 𝒜, Rel μ (TsF _) (finitePlaceEmbedding v) 𝒜 s₀ 1 (fun _ => 1) F := fun F hF => by
    refine R.1 F (Submodule.span_mono (fun F' hF' => ?_) hF)
    obtain ⟨κ, hκ, rfl⟩ := hF'
    have := (R.2 Φ hRelΦ).2 (gv v κ) (hκ.2 v) (awayFromPlace v κ) (fun x => (GlobalIntegralFactorization.comm_v hC v x _ (localComponent_ofv_eq_one hc v κ)).symm)
      (fun F'' hF'' => ⟨hkkA F'' hF'' _ (inK_ofv hc v hκ), hkkA F'' hF'' _ (inK_jFin hc v (hκ.2 v))⟩)
    have e : finitePlaceEmbedding v (gv v κ) * awayFromPlace v κ = κ := by
      rw [GlobalIntegralFactorization.comm_v hC v _ _ (localComponent_ofv_eq_one hc v κ), awayFromPlace_mul_localEmbedding]
    rwa [e] at this
  refine ⟨𝒜, ⟨fun h => hΦ0 (by rw [h] at hΦ𝒜; exact (Submodule.mem_bot ℂ).1 hΦ𝒜), fun F hF => ⟨r, ?_⟩, fun F hF u hu => ?_, hkkA, fun F hF => ?_, hRelA⟩, fun F hF => ?_⟩
  · exact ind (HasModerateGrowthOfOrder r) (fun κ _ => moderateGrowthOfOrder_right_translate H r Φ hMG κ) (moderateGrowthOfOrder_mono H (Nat.zero_le r) 0 moderateGrowthOfOrder_zero) (fun F F' => moderateGrowthOfOrder_add r F F') (fun c F => moderateGrowthOfOrder_smul r c F) F hF
  · have huS : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
    exact ind (fun F => Sat u F (a u)) (fun κ hκ => satake_right_translate hc hhcm u (a u) Φ (hSat u huS) κ (hκ.2 u)) (sat_zero hcos u (a u) (hSat u huS).1)
      (fun F F' => sat_add hcos u (a u) F F') (fun c F => sat_smul hcos u (a u) c F) F hF
  · obtain ⟨j₀⟩ := hJne
    obtain ⟨σ₀, hσ₀⟩ := hperm (κJ j₀)⁻¹ (inv_mem (hκJ j₀))
    have h1 := hσ₀ j₀
    rw [inv_mul_cancel, mul_one] at h1
    set js := σ₀ j₀
    have hsub : {F' | ∃ κ ∈ KO v n, F' = fun g => F (g * finitePlaceEmbedding v κ)} ⊆ Set.range fun j : J => fun g => F (g * finitePlaceEmbedding v (κJ j)) := by
      rintro F' ⟨κ, hκ, rfl⟩
      obtain ⟨τ, hτ⟩ := hperm κ hκ
      refine ⟨τ js, funext fun g => ?_⟩
      have e : κ = κJ (τ js) * (((κJ (τ js))⁻¹ * (κ * κJ js)) * (κJ js)⁻¹) := by group
      conv_rhs => rw [e, map_mul, ← mul_assoc]
      exact (hlevA F hF _ (KM_mul_of_KM hc (hτ js) h1) _).symm
    exact FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).subset hsub)
  · exact ind (IsInvariantRationalUnipotentFromRow n) (fun κ _ => invQ_right_translate n Φ hInv κ) (rationalInvariant_zero n) (fun F F' => rationalInvariant_add n F F') (fun c F => rationalInvariant_smul n c F) F hF

end GeneralLinearForms.Proofs₂.MaximalCompactMembership
