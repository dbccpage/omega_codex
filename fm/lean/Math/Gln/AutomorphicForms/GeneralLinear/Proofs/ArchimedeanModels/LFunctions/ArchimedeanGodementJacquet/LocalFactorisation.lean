import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.MatrixCoefficientIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCentralCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral GeneralLinearForms.Proofs₂.GodementJacquetLeftSide

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem body (hbas : AdelicAnalysis.St_bas) (hln : AdelicAnalysis.AllIdeleLogNormProperties) (hmc : MatrixZetaIntegrals.St_mc) (hunim : ReductionTheory.ReductionTheoryDef5) (hsbE : ZetaIntegralEulerProduct) (hmcc : MatrixCoefficientConjugate) (hunit : LocalZetaFunction.St_unit) (hcmp : AdelicAnalysis.St_cmp) (hmodv : ModulusWithGivenComponent)
    (heM : ClassAdmissibility.St_eM) (hsbI : SchwartzBruhatProductIntegrable) (hP : CharacterTrivialOnUnitIdeles) (hik : CongruenceIndicatorIsTestFunction) (hbit : St_bit) (hfvT : TransformOfTestFunctionIsTest)
    (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) (ω : (Ad k)ˣ → ℂ)
    (d : (Ad k)ˣ) (r : Pl k → ℂ) (hn : 0 < n) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (tw : UnitaryTwistSeveralPlaces V T M N μ n χ e ζ)
    (hMS : ∀ u ∈ V, ‖pv u M.val‖ < 1) (hd1 : pinf d.val = 1) :
    ∃ (c : ℂ) (b₁ : ℝ), ∀ (g : Sys k) (φ : G k n → ℂ) (b' : (Fin (n * n) → EE k) → ℂ), Vec (V ∪ T) M g φ → (∀ z y, φ (blockScalarDiagonal n z * y) = ω z * φ y) → Continuous b' →
      (∀ N' : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ N' ≤ C) → ∀ s w L' : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      ∫ y : G k n, AdelicProductTestFunction (V ∪ T) (DualLocalTestFunction V T M N χ μ r) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
        = c * exp (b₁ * s) * LocalZetaFunction.B0 ∅ M μ b' φ w * L' := by
  have Bs := hbas k
  have C := hcmp k n
  have hl := hln k
  have hd := tw.dj.1
  have h0 : ∀ l : Pl k, ∃ a : (l.adicCompletion k)ˣ, (l ∉ T → a = 1) ∧ (l ∈ T → ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = a.val * κ.val i j) := fun l => by
    by_cases hlT : l ∈ T
    · obtain ⟨a, ha⟩ := tw.sup l hlT
      exact ⟨a, fun h => absurd hlT h, fun _ => ha⟩
    · exact ⟨1, fun _ => rfl, fun h => absurd h hlT⟩
  choose al hal hs using h0
  obtain ⟨aT, ha1, ha2⟩ := exA hcmp T al hal
  have hPsT : ∀ l ∈ T, (PsT N χ μ l : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n := fun l hlT => by
    have := hμ l
    exact hfvT k l n (μ l) _ (tw.ts l hlT)
  obtain ⟨c₁, h4⟩ := step4 hbit hmodv heM hunim hP hcmp Bs hl V T hd M N hMS χ e ζ tw.ch tw.tr tw.atv tw.un μ al
    (fun u hu => hal u (Finset.disjoint_left.1 hd hu)) (fun l hlT => (tw.lv l hlT).1.trans (tw.lv l hlT).2) hPsT tw.ts hs r
  refine ⟨conj (ω (d * aT) * χ (d * aT) ^ n) * exp (((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln (d * aT) : ℂ))) * c₁, (n : ℝ) * ln (d * aT), fun g φ b' vec hω hb1 hb2 s w L' hs' hw hL => ?_⟩
  have mc := hmc k n (V ∪ T) M g φ hn vec
  obtain ⟨cz, hczd⟩ : ∃ cz, cz = ω (d * aT) := ⟨_, rfl⟩
  rw [← hczd]
  have hcz : ∀ y, TranslatedInnerProduct φ φ (blockScalarDiagonal n (d * aT) * y) = cz * TranslatedInnerProduct φ φ y := fun y => by rw [hczd]; exact pi0_cen φ ω hω _ y
  let Φ : G k n → ℂ := fun y => AdelicProductTestFunction (V ∪ T) (DualLocalTestFunction V T M N χ μ r) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
  let X : G k n → ℂ := fun y => GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conjCharacter χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
  let Xif : G k n → ℂ := fun y => if ∀ u ∉ V ∪ T, MatrixZetaIntegrals.Inv (gv u y) then X y else 0
  let Kw : ℂ := conj (cz * χ (d * aT) ^ n) * exp (w * ((n : ℂ) * (ln (d * aT) : ℂ)))
  have hΦ : ∀ y, Φ (blockScalarDiagonal n (d * aT) * y) = Kw * Xif y := fun y => by
    have hχd : χ (GeneralLinearGroup.det (blockScalarDiagonal n (d * aT) * y)) = χ (d * aT) ^ n * χ (GeneralLinearGroup.det y) := by rw [map_mul, det_scalarMatrix₄, map_mul, map_pow]
    simp only [Φ, Xif, X, Kw]
    rw [productFunction_scalar_substitution (V ∪ T) T Finset.subset_union_right _ b' al hal d aT ha1 ha2 y, hcz, hχd, logNormDet_scalar_mul hl, conjCharacter_apply]
    split_ifs
    · push_cast
      rw [mul_add, Complex.exp_add]
      simp only [map_mul, map_pow]
      ring
    · simp
  have hcz0 : cz ≠ 0 := fun h => by
    have := hcz (blockScalarDiagonal n (d * aT))⁻¹
    rw [mul_inv_cancel, h, zero_mul] at this
    exact mc.one this
  have hχ0 : χ (d * aT) ≠ 0 := fun h => by have := tw.ch.abs (d * aT); rw [h] at this; simp at this
  have hKw : Kw ≠ 0 := mul_ne_zero ((map_ne_zero _).2 (mul_ne_zero hcz0 (pow_ne_zero _ hχ0))) (Complex.exp_ne_zero _)
  have hdinv : pinf (d⁻¹).val = 1 := by
    have := congrArg pinf d.mul_inv
    rwa [map_mul, hd1, one_mul, map_one] at this
  have hBc : Bc fun y : G k n => conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) := by
    obtain ⟨h1, C₀, h2⟩ := mc.bc
    refine ⟨continuous_conj.comp (h1.mul (GeneralLinearForms.Proofs₂.L_c69.chi_cont tw.ch)), C₀, fun y => ?_⟩
    rw [RCLike.norm_conj, norm_mul, tw.ch.abs, mul_one]; exact h2 y
  have hnn : (0 : ℝ) ≤ (n : ℝ) * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwre : (n : ℝ) * n + 1 < w.re := by
    have e1 : ((n : ℂ) - 1) / 2 = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hw, e1, Complex.add_re, Complex.ofReal_re]; linarith
  have hiΦ : Integrable Φ Measure.haar :=
    (hsbI k n (V ∪ T) (DualLocalTestFunction V T M N χ μ r) b' d⁻¹ (fun y => conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y))) w (dualLocalTestFunction_mem_TsF hik hfvT V T M N hMS χ μ hμ tw.ts r) hb1 hb2 hdinv hBc hwre).2
  have hiX : Integrable Xif Measure.haar := by
    have : Xif = fun y => Kw⁻¹ * Φ (blockScalarDiagonal n (d * aT) * y) := funext fun y => by rw [hΦ, inv_mul_cancel_left₀ hKw]
    rw [this]; exact (hiΦ.comp_mul_left _).const_mul _
  have hloc : ∀ u ∉ V ∪ T, IsUnramifiedWithValueAt (conjCharacter χ) u (conj (e u)) ∧ ((g u).map conj).card = n ∧ ((g u).map conj).prod ≠ 0 ∧ ∀ z ∈ (g u).map conj, ‖z‖ ≤ q u := fun u hu => by
    obtain ⟨l1, l2, l3⟩ := vec.loc u hu
    refine ⟨conjCharacter_value_at_place (tw.un u hu), by rw [Multiset.card_map]; exact l1.1, ?_, fun z hz => ?_⟩
    · rw [← map_multiset_prod]; exact (map_ne_zero _).2 l2
    · obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
      rw [RCLike.norm_conj]; exact l3 z' hz'
  have hL2 : HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map conj) (conj (e u) * qs u.1 s))⁻¹) L' := by
    have : (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map conj) (conj (e u) * qs u.1 s))⁻¹) = fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹ :=
      funext fun u => by rw [hunit k n (V ∪ T) M g φ hn vec u u.2, e_conj tw.ch (tw.un u u.2)]
    rw [this]; exact hL
  have hE := hsbE k n (V ∪ T) M (fun u => (g u).map conj) (fun y => conj (TranslatedInnerProduct φ φ y)) (conjCharacter χ) (fun u => conj (e u)) (GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b') s w L'
    (hmcc k n (V ∪ T) M g _ mc) (isChar_conjCharacter tw.ch) hloc (fun u hu x y => H0_left C _ _ al b' u hu x y) (by linarith) hw hiX hL2
  have hKS : IntegrableOn X (IntegralAwayFrom (V ∪ T)) Measure.haar :=
    hiX.integrableOn.congr_fun (fun y hy => if_pos fun u hu a b => ((C.ko u _).1 (hy u hu) a b).1) (measurableSet_integrationDomain Bs C _)
  have h5 := h4 b' φ mc.lev (fun u hu => vec.lev.1.2.2 u (by simpa using hu)) w hKS
  have hK : Kw = conj (cz * χ (d * aT) ^ n) * exp (((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln (d * aT) : ℂ))) * exp ((n : ℂ) * (ln (d * aT) : ℂ) * s) := by
    have : w * ((n : ℂ) * (ln (d * aT) : ℂ)) = ((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln (d * aT) : ℂ)) + (n : ℂ) * (ln (d * aT) : ℂ) * s := by rw [hw]; ring
    simp only [Kw]; rw [this, Complex.exp_add]; ring
  calc ∫ y, Φ y ∂Measure.haar = ∫ y, Φ (blockScalarDiagonal n (d * aT) * y) ∂Measure.haar := (integral_mul_left_eq_self Φ _).symm
    _ = Kw * ∫ y, Xif y ∂Measure.haar := by simp only [hΦ]; exact integral_const_mul _ _
    _ = Kw * (L' * (c₁ * LocalZetaFunction.B0 ∅ M μ b' φ w)) := by rw [← h5]; congr 1
    _ = _ := by rw [hK]; push_cast; ring

theorem dualLocalTestFunction_eq (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : Pl k → ℂ) :
    (DualLocalTestFunction (n := n) ∅ T M N χ μ r) = fun u => LocalZetaFunction.LocalMatrixFourierTransform₂ u (μ u) (GammaMultiplicativity.SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u) := by
  funext u
  simp [DualLocalTestFunction, SeveralPlaceTestFunctions]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → MatrixZetaIntegrals.St_mc → ReductionTheory.ReductionTheoryDef5 → LocalZetaFunction.SchwartzBruhatProductMajorant → LocalZetaFunction.AuxiliaryIntegralProperty → LocalZetaFunction.ZetaIntegralEulerProduct → LocalZetaFunction.MatrixCoefficientConjugate → LocalZetaFunction.St_unit → LocalZetaFunction.LocalTransformsPreserveTestFunctions → LocalZetaFunction.St_chr → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → ClassAdmissibility.St_eM → LocalZetaFunction.SchwartzBruhatProductIntegrable → LocalZetaFunction.CharacterTrivialOnUnitIdeles →
  LocalZetaFunction.CongruenceIndicatorIsTestFunction → LocalZetaFunction.St_bit → LocalZetaFunction.TransformOfTestFunctionIsTest → ArchimedeanModels.DualZetaIntegralFactorisation := by
  intro hbas hln hmc hunim _ _ hsbE hmcc hunit _ _ hcmp _ _ _ _ _ _ hmodv _ heM hsbI hP hik hbit hfvT k _ _ _ n μ T M N χ e ζ ω d hn hμ tw hd1 _
  have h := body hbas hln hmc hunim hsbE hmcc hunit hcmp hmodv heM hsbI hP hik hbit hfvT k n μ ∅ T M N χ e ζ ω d (fun _ => 0) hn hμ tw (fun u hu => absurd hu (Finset.notMem_empty u)) hd1
  rw [dualLocalTestFunction_eq, Finset.empty_union] at h
  exact h

end GeneralLinearForms.Proofs₂.GodementJacquetCentralCharacter
