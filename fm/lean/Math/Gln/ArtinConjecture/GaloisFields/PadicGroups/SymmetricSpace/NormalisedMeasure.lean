import Gln.ArtinConjecture.GaloisFields.PadicGroups.SymmetricSpace.PushforwardMeasure
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NormalisedInvariantMeasureExistence
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {N : ℕ}

theorem pushforwardMeasure_lt_top_of_isCompact {C : Set (Q.BorelMatrixSpace N)} (hC : IsCompact C) : mu0 Q N C < ⊤ := by
  obtain ⟨C', hC', hlift⟩ := lift Q C hC
  rw [pushforwardMeasure_apply Q hC.isClosed.measurableSet]
  set Fn := (Ψ Q N ⁻¹' C).indicator (1 : Q.x.G N → ℝ≥0∞) with hFn
  rcases C'.eq_empty_or_nonempty with hemp | hne
  · have h0 : ∀ g, Fn g = 0 := fun g => Set.indicator_of_notMem (fun hg => by
      obtain ⟨x, hx⟩ := hlift g hg
      rw [hemp] at hx; exact hx) _
    simp [h0]
  obtain ⟨c0, hc0, hmin⟩ := hC'.exists_isMinOn hne (continuous_cutoffVolume Q).continuousOn
  set U : Set (Q.x.G N) := C' * (IntegralGLSubgroup₂ Q N : Set (Q.x.G N)) with hUdef
  have hU : IsCompact U := hC'.mul (isCompact_integralGLSubgroup Q)
  set χ := U.indicator (1 : Q.x.G N → ℝ≥0∞) with hχdef
  have hχ : Measurable χ := measurable_const.indicator hU.isClosed.measurableSet
  have hlow : ∀ g, Fn g * phi Q N g * cv Q c0 ≤ Fn g * phi Q N g * ∫⁻ x, χ (ι Q N x * g) ∂nu Q N := by
    intro g
    by_cases hg : Ψ Q N g ∈ C
    · refine mul_le_mul' le_rfl ?_
      obtain ⟨x0, hx0⟩ := hlift g hg
      have hT : MeasurableSet ((fun x => x * x0⁻¹) ⁻¹' T Q (ι Q N x0 * g)) :=
        (T_open Q _).measurableSet.preimage (measurable_mul_const _)
      calc cv Q c0 ≤ cv Q (ι Q N x0 * g) := hmin hx0
        _ = nu Q N ((fun x => x * x0⁻¹) ⁻¹' T Q (ι Q N x0 * g)) := by rw [measure_preimage_mul_right, cv]
        _ = ∫⁻ x, ((fun x => x * x0⁻¹) ⁻¹' T Q (ι Q N x0 * g)).indicator 1 x ∂nu Q N :=
          (lintegral_indicator_one hT).symm
        _ ≤ ∫⁻ x, χ (ι Q N x * g) ∂nu Q N := lintegral_mono fun x => by
          by_cases hx : x * x0⁻¹ ∈ T Q (ι Q N x0 * g)
          · have hmem : ι Q N x * g ∈ U := by
              refine Set.mem_mul.2 ⟨ι Q N x0 * g, hx0,
                (ι Q N x0 * g)⁻¹ * ι Q N (x * x0⁻¹) * (ι Q N x0 * g), hx, ?_⟩
              rw [map_mul, map_inv]; group
            rw [Set.indicator_of_mem (Set.mem_preimage.2 hx : x ∈ (fun x => x * x0⁻¹) ⁻¹' T Q (ι Q N x0 * g)),
              hχdef, Set.indicator_of_mem hmem]; exact le_rfl
          · rw [Set.indicator_of_notMem (fun h => hx (Set.mem_preimage.1 h) :
              x ∉ (fun x => x * x0⁻¹) ⁻¹' T Q (ι Q N x0 * g))]; exact zero_le
    · rw [hFn, Set.indicator_of_notMem (Set.mem_preimage.not.2 hg), zero_mul, zero_mul, zero_mul]
  have hFm : Measurable Fn := Fn_meas Q hC.isClosed.measurableSet
  have hkey := key Q Fn χ hFm hχ (Fn_inv Q C)
  have hb : (∫⁻ g, Fn g * phi Q N g ∂lam Q N) * cv Q c0 ≤ lam Q N U :=
    calc (∫⁻ g, Fn g * phi Q N g ∂lam Q N) * cv Q c0 = ∫⁻ g, Fn g * phi Q N g * cv Q c0 ∂lam Q N :=
          (lintegral_mul_const _ (hFm.mul (phi_meas Q))).symm
      _ ≤ ∫⁻ g, Fn g * phi Q N g * ∫⁻ x, χ (ι Q N x * g) ∂nu Q N ∂lam Q N := lintegral_mono hlow
      _ = ∫⁻ g, Fn g * χ g ∂lam Q N := hkey.symm
      _ ≤ ∫⁻ g, χ g ∂lam Q N := lintegral_mono fun g => by
          have h1 : Fn g ≤ 1 := by
            rw [hFn]; by_cases hg : g ∈ Ψ Q N ⁻¹' C
            · rw [Set.indicator_of_mem hg]; rfl
            · rw [Set.indicator_of_notMem hg]; exact zero_le
          calc Fn g * χ g ≤ 1 * χ g := mul_le_mul' h1 le_rfl
            _ = χ g := one_mul _
      _ = lam Q N U := lintegral_indicator_one hU.isClosed.measurableSet
  have hUf : lam Q N U < ⊤ := hU.measure_lt_top
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.top_mul (cutoffVolume_ne_zero Q c0)] at hb
  exact absurd (lt_of_le_of_lt hb hUf) (lt_irrefl _)

def S0 (N : ℕ) : Set (Q.BorelMatrixSpace N) := {s | Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1}

theorem isOpen_integralEntries_symmetricSpace : IsOpen {s : Q.BorelMatrixSpace N | ∀ i j, ‖s i j‖ ≤ 1} :=
  (SymplecticTransfer.isOpen_integralMatrices (v := Q.x.v) (ι := Fin N) (κ := Fin N) :
    IsOpen {g : Matrix (Fin N) (Fin N) Q.x.K | SymplecticTransfer.IsIntegralMatrix₃ Q.x.v g})

theorem S0_compact : IsCompact (S0 Q N) := by
  have hc : IsClosed {s : Q.BorelMatrixSpace N | Q.InLocalSymmetricSpace s} :=
    isClosed_eq (continuous_id.matrix_mul (continuous_conjMatrix₃ Q)) continuous_const
  have hK : IsCompact {s : Q.BorelMatrixSpace N | ∀ i j, ‖s i j‖ ≤ 1} :=
    (SymplecticTransfer.isCompact_integralMatrices (v := Q.x.v) (ι := Fin N) (κ := Fin N) :
      IsCompact {g : Matrix (Fin N) (Fin N) Q.x.K | SymplecticTransfer.IsIntegralMatrix₃ Q.x.v g})
  exact hK.of_isClosed_subset (hc.inter hK.isClosed) fun s hs => hs.2

theorem pushforwardMeasure_integralPart_ne_zero : mu0 Q N (S0 Q N) ≠ 0 := by
  have hS : MeasurableSet (S0 Q N) := (S0_compact Q).isClosed.measurableSet
  rw [pushforwardMeasure_apply Q hS]
  set Fn := (Ψ Q N ⁻¹' S0 Q N).indicator (1 : Q.x.G N → ℝ≥0∞) with hFn
  set V := Ψ Q N ⁻¹' {s : Q.BorelMatrixSpace N | ∀ i j, ‖s i j‖ ≤ 1} with hV
  have hVo : IsOpen V := (isOpen_integralEntries_symmetricSpace Q).preimage (Ψ_cont Q)
  have h1V : (1 : Q.x.G N) ∈ V := by
    intro i j
    have e : Ψ Q N 1 = 1 := by rw [Ψ_val, inv_one, Units.val_one, conjSquareMatrix_one, Matrix.one_mul]
    rw [e, Matrix.one_apply]
    split_ifs <;> simp
  have hVpos : lam Q N V ≠ 0 := (hVo.measure_pos _ ⟨1, h1V⟩).ne'
  set χ := V.indicator (1 : Q.x.G N → ℝ≥0∞) with hχdef
  have hχ : Measurable χ := measurable_const.indicator hVo.measurableSet
  have hFm : Measurable Fn := Fn_meas Q hS
  have hkey := key Q Fn χ hFm hχ (Fn_inv Q _)
  have hL : ∫⁻ g, Fn g * χ g ∂lam Q N = lam Q N V := by
    rw [← lintegral_indicator_one hVo.measurableSet]
    congr 1; funext g
    by_cases hg : g ∈ V
    · have hg' : g ∈ Ψ Q N ⁻¹' S0 Q N := ⟨orbitMap_mem_symmetricSpace Q g, hg⟩
      rw [hχdef, hFn, Set.indicator_of_mem hg, Set.indicator_of_mem hg', Pi.one_apply, one_mul]
    · rw [hχdef, Set.indicator_of_notMem hg, mul_zero]
  intro h0
  have hae : (fun g => Fn g * phi Q N g) =ᵐ[lam Q N] 0 :=
    (lintegral_eq_zero_iff (hFm.mul (phi_meas Q))).1 h0
  have hz : ∫⁻ g, Fn g * phi Q N g * ∫⁻ x, χ (ι Q N x * g) ∂nu Q N ∂lam Q N = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) (hae.mono fun g hg => by simp only [hg, Pi.zero_apply, zero_mul])]
    exact lintegral_zero
  rw [← hkey, hL] at hz
  exact hVpos hz

theorem exists_mu : ∃ μ : Measure (Q.BorelMatrixSpace N), Q.SMeas μ ∧ μ {s | Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1} = 1 := by
  have hc0 := pushforwardMeasure_integralPart_ne_zero Q (N := N)
  have hct : mu0 Q N (S0 Q N) ≠ ⊤ := (pushforwardMeasure_lt_top_of_isCompact Q (S0_compact Q)).ne
  refine ⟨(mu0 Q N (S0 Q N))⁻¹ • mu0 Q N, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg (fun m : Measure (Q.BorelMatrixSpace N) => m (S0 Q N)) h
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hct, Measure.coe_zero,
      Pi.zero_apply] at this
    exact one_ne_zero this
  · exact ⟨fun C hC => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc0)) (pushforwardMeasure_lt_top_of_isCompact Q hC)⟩
  · rw [Measure.smul_apply, pushforwardMeasure_compl_symmetricSpace, smul_zero]
  · intro g
    have aux : ∀ (μ : Measure (Q.BorelMatrixSpace N)) (S : Set (Q.BorelMatrixSpace N)) (f : Q.BorelMatrixSpace N → Q.BorelMatrixSpace N), μ S ≠ 0 → μ.map f = μ →
        ((μ S)⁻¹ • μ).map f = (μ S)⁻¹ • μ := by
      intro μ S f hS h
      by_cases hf : AEMeasurable f μ
      · rw [Measure.map_smul _ hf, h]
      · have hμ : μ ≠ 0 := fun h0 => hS (by rw [h0]; rfl)
        have hd := h.symm.trans (Measure.map_of_not_aemeasurable_of_ne_zero hf hμ)
        have h1 : μ S = 1 := by
          rw [hd] at hS ⊢
          exact Measure.dirac_apply_eq_zero_or_one.resolve_left hS
        rw [h1, inv_one, one_smul, h]
    refine aux _ _ _ hc0 ?_
    rw [pushforwardMeasure_map_act]
  · change ((mu0 Q N (S0 Q N))⁻¹ • mu0 Q N) (S0 Q N) = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hct]

end ArtinGaloisProofs.NormalisedInvariantMeasureExistence
