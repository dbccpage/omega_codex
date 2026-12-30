import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.RightTranslation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.ProductInvariance
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Set IsDedekindDomain MeasureTheory
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.SmoothL2Approximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGaloisProofs.EigenfunctionModule₂

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem countable_rationalPoints_GL : Countable (RationalGeneralLinear k r) := by
  have hk : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  have hM : Countable (Fin r → Fin r → k) := inferInstance
  have hG : Countable (GL (Fin r) k) :=
    Function.Injective.countable (α := GL (Fin r) k) (β := Fin r → Fin r → k) (f := fun g => g.val)
      fun a b h => Units.ext h
  exact (Set.countable_range (Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype

theorem lin_of_memLp {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} (h : MemLp f 2 ν) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≠ ∞ := by
  have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    h.aestronglyMeasurable).1 (memLp_iff.1 h)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at this
  exact this.ne

theorem memLp_of_lin {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f ν)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≠ ∞) : MemLp f 2 ν := by
  refine memLp_iff.2 ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hf).2 ?_)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact h.lt_top

theorem eLp_le {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (e ^ 2)) (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal e := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  calc (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (e ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal e := by rw [ENNReal.ofReal_pow he, sq_half]

theorem R_cont (μ : Measure (RamanujanSelberg.G k r)) [IsLocallyFiniteMeasure μ] {β w : RamanujanSelberg.G k r → ℂ} (hβ : Continuous β)
    (hβc : HasCompactSupport β) (hw : Continuous w) : Continuous fun g => ∫ h, β h * w (g * h) ∂μ := by
  have h2 : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  have h1 : FirstCountableTopology (RamanujanSelberg.G k r) :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  have h3 : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  have e : ∀ g, ∫ h, β h * w (g * h) ∂μ = ∫ h in tsupport β, β h * w (g * h) ∂μ := fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => by
      rw [image_eq_zero_of_notMem_tsupport hh, zero_mul]).symm
  simp_rw [e]
  exact continuous_parametric_integral_of_continuous (f := fun g h => β h * w (g * h))
    ((hβ.comp continuous_snd).mul (hw.comp (continuous_fst.mul continuous_snd))) hβc

theorem eq_zero_of_le_inv {a : ℝ} (h0 : 0 ≤ a) (h : ∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) : a = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne h0 (Ne.symm hne))
  linarith [h n]

variable [IsTotallyComplex k]

theorem fst_of_Ac (x : RamanujanSelberg.G k r) (h : ArchimedeanCoordinates x = archTupleOne k r) (i j : Fin r) : (x.val i j).1 = if i = j then 1 else 0 := by
  refine funext fun w => (eC w).injective ?_
  have := congrFun (congrFun (congrFun h w) i) j
  simp only [ArchimedeanCoordinates, archTupleOne] at this
  rw [this]
  split_ifs <;> simp [inf_one, inf_zero]

set_option maxHeartbeats 800000 in
theorem main (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w) :
    (∀ β, IsAdelicTestFunction₂ Sg β → Z.L2 Sg (Z.R β w)) ∧
    ∀ e > (0 : ℝ), ∃ α, IsAdelicTestFunction₂ Sg α ∧ eLpNorm (Z.R α w - w) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal e := by
  have := Z.h
  have : Z.μ.IsMulRightInvariant := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have : Countable (RationalGeneralLinear k r) := countable_rationalPoints_GL
  have : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  have : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  obtain ⟨hc, hinv, hK, hL⟩ := hw
  have hW := lin_of_memLp hL
  refine ⟨fun β hβ => ?_, fun e he => ?_⟩
  · have hβ0 : Continuous β := (hβ.1 []).1
    have hRc : Continuous (Z.R β w) := R_cont Z.μ hβ0 hβ.2.2.1 hc
    refine ⟨hRc, fun a g => ?_, fun v hv x hx g => ?_,
      memLp_of_lin hRc.aestronglyMeasurable (smoothing_lintegral_sq_ne_top Z.μ Z.fd hc hinv hW hβ0 hβ.2.2.1)⟩
    · unfold Fix.R
      simp only [mul_assoc, hinv]
    · unfold Fix.R
      set c : RamanujanSelberg.G k r := RamanujanSelberg.finitePlaceEmbedding v x
      calc ∫ h, β h * w (g * c * h) ∂Z.μ = ∫ h, β (c⁻¹ * (c * h)) * w (g * (c * h)) ∂Z.μ := by
            simp only [inv_mul_cancel_left, mul_assoc]
        _ = ∫ h, β (c⁻¹ * h) * w (g * h) ∂Z.μ := integral_mul_left_eq_self (fun h => β (c⁻¹ * h) * w (g * h)) c
        _ = ∫ h, β h * w (g * h) ∂Z.μ := by
            congr 1; funext h
            rw [show c⁻¹ = RamanujanSelberg.finitePlaceEmbedding v x⁻¹ by rw [map_inv],
              beta_left Sg β hβ v hv x⁻¹ ((RamanujanSelberg.KO v r).inv_mem hx) h]
  · have hsc := sc Z.μ Z.fd hc hinv hW (ε := e ^ 2) (by positivity)
    obtain ⟨V, hVsub, hVo, h1V⟩ := mem_nhds_iff.1 hsc
    let H : Set (RamanujanSelberg.G k r) := {c | ∀ g, w (g * c) = w g}
    have hO : IsOpen (V * H) := hVo.mul_right
    have hOT : ∀ h ∈ V * H, ∫⁻ g in Z.D, ‖w (g * h) - w g‖ₑ ^ 2 ∂Z.μ ≤ ENNReal.ofReal (e ^ 2) := by
      rintro _ ⟨u, hu, c, hcH, rfl⟩
      have : ∀ g, w (g * (u * c)) = w (g * u) := fun g => by rw [← mul_assoc, hcH]
      simp only [this]
      exact hVsub hu
    obtain ⟨N0, hN0, hvN0⟩ := exists_N0 Sg
    let C : ℕ → Set (RamanujanSelberg.G k r) := fun j => Bd Sg (N0 ^ (j + 1)) (1 / ((j : ℝ) + 1))
    have hCa : ∀ i j, i ≤ j → C j ⊆ C i := by
      intro i j hij g hg
      obtain ⟨hn, hU⟩ := hg
      have hρ : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      refine ⟨fun w' a b => ⟨(hn w' a b).1.trans hρ, (hn w' a b).2.trans hρ⟩, fun v => ⟨(hU v).1, fun hv a b => ?_⟩⟩
      refine ((hU v).2 hv a b).trans ?_
      rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow]
      exact pow_le_pow_right_of_le_one' (valued_natCast_le_one₃ v N0) (Nat.succ_le_succ hij)
    have hInt : ∀ x ∈ ⋂ j, C j, V * H ∈ 𝓝 x := by
      intro x hx
      have hx' : ∀ j, x ∈ C j := mem_iInter.1 hx
      refine hO.mem_nhds ⟨1, h1V, x, ?_, one_mul x⟩
      have hA : ArchimedeanCoordinates x = archTupleOne k r := by
        funext w' a b
        have hle : ∀ n : ℕ, ‖ArchimedeanCoordinates x w' a b - archTupleOne k r w' a b‖ ≤ 1 / ((n : ℝ) + 1) := fun n => ((hx' n).1 w' a b).1
        exact sub_eq_zero.1 (norm_eq_zero.1 (eq_zero_of_le_inv (norm_nonneg _) hle))
      have h3 : ∀ v ∈ Sg, cpt v x = 1 := by
        intro v hv
        refine Units.ext (Matrix.ext fun a b => ?_)
        have hle : ∀ n : ℕ, Valued.v ((cpt v x).val a b - (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) a b) ≤
            Valued.v (N0 : v.adicCompletion k) ^ (n + 1) := fun n => by
          have := ((hx' n).2 v).2 hv a b
          rwa [Nat.cast_pow, map_pow] at this
        have := val_zero_of (v := v) (hvN0 v hv) hle
        rw [Valuation.zero_iff, sub_eq_zero] at this
        rw [this, Units.val_one]
      exact stab hc hK x (fst_of_Ac x hA) (fst_of_Ac x⁻¹ (Ac_inv_of hA)) (fun v => ((hx' 0).2 v).1) h3
    obtain ⟨j, hj⟩ := _root_.exists_subset_nhds_of_isCompact' (V := C)
      (fun i j => ⟨max i j, hCa _ _ (le_max_left _ _), hCa _ _ (le_max_right _ _)⟩)
      (fun j => Bd_cpt Sg _ (pow_pos hN0 _) _) (fun j => Bd_closed Sg _ (pow_pos hN0 _) _)
      (mem_nhdsSet_iff_forall.2 hInt)
    obtain ⟨α, hαT, hαc, hαcs, hα1, hα2, hαs⟩ :=
      exists_alpha Z.μ Sg (N0 ^ (j + 1)) (pow_pos hN0 _) (1 / ((j : ℝ) + 1)) (by positivity)
    have hRc : Continuous (Z.R α w) := R_cont Z.μ hαc hαcs hc
    have hRw : Continuous (Z.R α w - w) := hRc.sub hc
    refine ⟨α, hαT, eLp_le he.le ?_ hRw.aestronglyMeasurable⟩
    have hap := approximateIdentity_lintegral_sub_le Z.μ Z.fd hc hαc hαcs hα1 hα2 (ε := e ^ 2) fun h hh => hOT h (hj (hαs h hh))
    simp only [Pi.sub_apply, Fix.R]
    exact hap

end ArtinGaloisProofs.SmoothL2Approximation
