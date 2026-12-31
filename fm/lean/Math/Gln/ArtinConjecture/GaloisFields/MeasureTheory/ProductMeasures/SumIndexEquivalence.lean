import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.Minors.MatrixMultiplicationMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.AdelicQuotientIntegral
open ArtinGaloisProofs.AdelicIntegralLinearInvariance (μ measurableSet_box₂ vol_ne_top vol_ne_zero)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

theorem exists_compact : ∃ C : Set (ι → RamanujanSelberg.Ad K), IsCompact C ∧ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι ⊆ C := by
  obtain ⟨C, hC, hs⟩ := GT.San.D0_compact (K := K)
  exact ⟨_, isCompact_univ_pi fun _ => hC, Set.pi_mono fun _ _ => hs⟩

theorem integrableOn_fundamentalBox {f : (ι → RamanujanSelberg.Ad K) → ℂ} (hf : Continuous f) : IntegrableOn f (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) (μ K ι) := by
  obtain ⟨C, hC, hs⟩ := exists_compact (K := K) (ι := ι)
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  exact IntegrableOn.of_bound vol_ne_top.lt_top hf.aestronglyMeasurable b
    ((ae_restrict_mem measurableSet_box₂).mono fun x hx => hb x (hs hx))

theorem adelicQuotientIntegral_add {f g : (ι → RamanujanSelberg.Ad K) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => f x + g x) = ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K f + ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K g :=
  integral_add (integrableOn_fundamentalBox hf) (integrableOn_fundamentalBox hg)

theorem continuous_adelicQuotientIntegral {X : Type} [TopologicalSpace X] {F : (ι → RamanujanSelberg.Ad K) → X → ℂ}
    (hF : Continuous (Function.uncurry F)) : Continuous fun g => ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K fun x => F x g := by
  obtain ⟨C, hC, hs⟩ := exists_compact (K := K) (ι := ι)
  have hFg : ∀ g, Continuous fun x => F x g := fun g => hF.comp (continuous_id.prodMk continuous_const)
  refine continuous_iff_continuousAt.2 fun g0 => Metric.tendsto_nhds.2 fun ε hε => ?_
  set v : ℝ := (μ K ι).real (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hδ : 0 < ε / (v + 1) := div_pos hε (by linarith)
  have h : ∀ᶠ g in 𝓝 g0, ∀ x ∈ C, dist (F x g) (F x g0) < ε / (v + 1) := by
    refine hC.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun z : X × (ι → RamanujanSelberg.Ad K) => dist (F z.2 z.1) (F z.2 g0) :=
      (hF.comp (continuous_snd.prodMk continuous_fst)).dist ((hFg g0).comp continuous_snd)
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [h] with g hg
  rw [dist_eq_norm]
  have e : ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => F x g) - ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x => F x g0)
      = ∫ x in ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι, (F x g - F x g0) ∂(μ K ι) :=
    (integral_sub (integrableOn_fundamentalBox (hFg g)) (integrableOn_fundamentalBox (hFg g0))).symm
  rw [e]
  calc _ ≤ ε / (v + 1) * v :=
        norm_setIntegral_le_of_norm_le_const vol_ne_top.lt_top fun x hx => by
          rw [← dist_eq_norm]; exact (hg x (hs hx)).le
    _ < ε / (v + 1) * (v + 1) := by nlinarith
    _ = ε := div_mul_cancel₀ _ (by linarith : v + 1 ≠ 0)

variable {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]

def J (e : ι ≃ κ₁ ⊕ κ₂) : (κ₁ → RamanujanSelberg.Ad K) × (κ₂ → RamanujanSelberg.Ad K) ≃ᵐ (ι → RamanujanSelberg.Ad K) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : κ₁ ⊕ κ₂ => RamanujanSelberg.Ad K).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ι => RamanujanSelberg.Ad K) e.symm)

theorem J_apply (e : ι ≃ κ₁ ⊕ κ₂) (p : (κ₁ → RamanujanSelberg.Ad K) × (κ₂ → RamanujanSelberg.Ad K)) (i : ι) :
    J e p i = Sum.elim p.1 p.2 (e i) := by
  obtain ⟨b, rfl⟩ := e.symm.surjective i
  simp [J, MeasurableEquiv.piCongrLeft_apply_apply]
  cases b <;> rfl

theorem J_mp (e : ι ≃ κ₁ ⊕ κ₂) : MeasurePreserving (J (K := K) e) ((μ K κ₁).prod (μ K κ₂)) (μ K ι) :=
  (measurePreserving_sumPiEquivProdPi_symm fun _ : κ₁ ⊕ κ₂ => ArtinGalois.GlobalWhittakerIntegral.mA K).trans
    (measurePreserving_piCongrLeft (fun _ : ι => ArtinGalois.GlobalWhittakerIntegral.mA K) e.symm)

theorem J_pre (e : ι ≃ κ₁ ⊕ κ₂) :
    J (K := K) e ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι = ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K κ₁ ×ˢ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K κ₂ := by
  ext p
  simp only [ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox, Set.mem_preimage, Set.mem_univ_pi, J_apply, Set.mem_prod]
  rw [e.forall_congr_left]
  simp

theorem adelicQuotientIntegral_fubini (e : ι ≃ κ₁ ⊕ κ₂) {f : (ι → RamanujanSelberg.Ad K) → ℂ} (hf : Continuous f) :
    ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K f = ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun x : κ₁ → RamanujanSelberg.Ad K =>
      ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun y : κ₂ → RamanujanSelberg.Ad K => f fun i => Sum.elim x y (e i))) := by
  have hi : IntegrableOn (fun p => f (J e p)) (ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K κ₁ ×ˢ ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K κ₂)
      ((μ K κ₁).prod (μ K κ₂)) := by
    rw [← J_pre e]
    exact ((J_mp e).integrableOn_comp_preimage (J e).measurableEmbedding).2 (integrableOn_fundamentalBox hf)
  calc ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K f
      = ∫ p in J e ⁻¹' ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι, f (J e p) ∂((μ K κ₁).prod (μ K κ₂)) :=
        ((J_mp e).setIntegral_preimage_emb (J e).measurableEmbedding f _).symm
    _ = ∫ x in ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K κ₁, ∫ y in ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K κ₂, f (J e (x, y)) ∂(μ K κ₂) ∂(μ K κ₁) := by
        rw [J_pre e]; exact setIntegral_prod _ hi
    _ = _ := by
        simp only [ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂]
        congr 1; funext x; congr 1; funext y; congr 1; funext i
        exact J_apply e (x, y) i

theorem adelicQuotientIntegral_one_ne_zero : ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegral₂ K (fun _ : ι → RamanujanSelberg.Ad K => (1 : ℂ)) ≠ 0 := by
  classical
  show ∫ _ in ArtinGalois.GlobalWhittakerIntegral.AdelicFundamentalBox K ι, (1 : ℂ) ∂(μ K ι) ≠ 0
  rw [setIntegral_const, smul_ne_zero_iff]
  exact ⟨ENNReal.toReal_ne_zero.2 ⟨vol_ne_zero, vol_ne_top⟩, one_ne_zero⟩

end ArtinGaloisProofs.AdelicQuotientIntegral

theorem ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds : ArtinGalois.GlobalWhittakerIntegral.AdelicQuotientIntegralBasics := by
  intro K _ _
  exact ⟨fun ι X _ _ F hF => ArtinGaloisProofs.AdelicQuotientIntegral.continuous_adelicQuotientIntegral hF, fun ι _ f g hf hg => ArtinGaloisProofs.AdelicQuotientIntegral.adelicQuotientIntegral_add hf hg,
    fun ι κ₁ κ₂ _ _ _ e f hf => ArtinGaloisProofs.AdelicQuotientIntegral.adelicQuotientIntegral_fubini e hf, fun ι _ => ArtinGaloisProofs.AdelicQuotientIntegral.adelicQuotientIntegral_one_ne_zero⟩
