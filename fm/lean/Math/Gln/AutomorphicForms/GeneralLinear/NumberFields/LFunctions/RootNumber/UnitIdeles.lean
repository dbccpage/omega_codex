import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.GaussIntegralPower

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral GeneralLinearForms.Proofs₂.GodementJacquetLeftSide
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

structure Cos (n : ℕ) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (aT : (Ad k)ˣ) (c : ℂ) : Prop where
  off : ∀ u ∉ T, al u = 1
  inf : pinf aT.val = 1
  fin : ∀ u, pv u aT.val = (al u).val
  sup : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j
  mean : ∀ R : G k n → ℂ, Lev T M R → Integrable (fun y => fT T al (PsT N χ μ) χ y * R y) Measure.haar → ∫ y, fT T al (PsT N χ μ) χ y * R y ∂Measure.haar = c * ∫ y in CongruenceSetAtPlaces n T M, R y ∂Measure.haar

theorem step4X {V T : Finset (Pl k)} {M N : (Ad k)ˣ} {μ χ e ζ al aT c} (tw : UnitaryTwistSeveralPlaces V T M N μ n χ e ζ) (co : Cos n T M N χ μ al aT c) (hMv : ∀ u ∈ V, ‖pv u M.val‖ < 1) (hMP : ∀ u ∉ V ∪ T, ‖pv u M.val‖ = 1)
    (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (hφ : Lev Set.univ M (TranslatedInnerProduct φ φ)) (r : Pl k → ℂ) :
    ∀ w : ℂ, IntegrableOn (fun y => H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y)) (IntegralAwayFrom (V ∪ T)) Measure.haar →
      ∫ y in IntegralAwayFrom (V ∪ T), H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y) ∂Measure.haar = c * (∏ u ∈ V, r u) * LocalZetaFunction.B0 ∅ M μ b' φ w := by
  intro w hi
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k n
  have hd := tw.dj.1
  have hal : ∀ u ∈ V, al u = 1 := fun u hu => co.off u (Finset.disjoint_left.1 hd hu)
  have pw : (IntegralAwayFrom (V ∪ T)).indicator (fun y => H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y)) =
      fun y => fT T al (PsT N χ μ) χ y * RwV V T M μ b' φ (∏ u ∈ V, r u) w y := by
    funext y
    by_cases hK : y ∈ IntegralAwayFrom (V ∪ T)
    · rw [Set.indicator_of_mem hK, H0_eqV Bs C V T hd M N hMv χ μ r al hal b' y]
      by_cases hA : y ∈ AvV V n M
      · rw [RwV, Set.indicator_of_mem (show y ∈ IntegralAwayFrom (V ∪ T) ∩ AvV V n M from ⟨hK, hA⟩), ← keyV Bs adelicAnalysis_aux_three_holds s_LocalZetaFunction_St_chP V T M N χ e ζ tw.ch tw.tr tw.atv tw.un μ al co.sup y hK hA,
          Finset.prod_congr rfl (fun u hu => by rw [if_pos (hA u hu), mul_one] : ∀ u ∈ V, (r u * if gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0) = r u), DualZetaIntegrand₂, Finset.prod_empty]
        ring
      · rw [RwV, Set.indicator_of_notMem (fun h => hA h.2)]
        obtain ⟨u, hu, hu'⟩ : ∃ u ∈ V, gv u y ∉ PrincipalCongruenceSubgroup₉ u n (pv u M.val) := by
          by_contra hh; push Not at hh; exact hA hh
        rw [Finset.prod_eq_zero hu (by rw [if_neg hu', mul_zero])]
        ring
    · rw [Set.indicator_of_notMem hK, RwV, Set.indicator_of_notMem (fun h => hK h.1), mul_zero]
  rw [← integral_indicator (measurableSet_integrationDomain Bs C _), pw, co.mean _ (level_dual_godementJacquet_integral Bs (adelic_analysis_logarithm_statement k) V T hd M μ b' φ hφ _ w) (by rw [← pw]; exact (integrable_indicator_iff (measurableSet_integrationDomain Bs C _)).2 hi)]
  rw [RwV, setIntegral_indicator ((measurableSet_integrationDomain Bs C _).inter (AvV_meas Bs C V M)), set_eqV Bs V T M hMP, integral_const_mul, mul_assoc]
  rfl

theorem dual_integral_eq_constant_mul {V T : Finset (Pl k)} {M N : (Ad k)ˣ} {μ χ e ζ al aT c} {g : Sys k} {φ : G k n → ℂ} {b' : (Fin (n * n) → EE k) → ℂ} (d : (Ad k)ˣ) (r : Pl k → ℂ) (hn : 0 < n) (hμ : ∀ u, (μ u).IsAddHaarMeasure)
    (tw : UnitaryTwistSeveralPlaces V T M N μ n χ e ζ) (co : Cos n T M N χ μ al aT c) {cz : ℂ} (hcz : ∀ y, TranslatedInnerProduct φ φ (blockScalarDiagonal n (d * aT) * y) = cz * TranslatedInnerProduct φ φ y)
    (vec : MatrixZetaIntegrals.Vec (V ∪ T) M g φ) (hMS : ∀ u ∈ V, ‖pv u M.val‖ < 1) (hb1 : Continuous b') (hb2 : ∀ N' : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ N' ≤ C) (hd1 : pinf d.val = 1) :
    ∀ s w L' : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      ∫ y : G k n, AdelicProductTestFunction (V ∪ T) (DualLocalTestFunction V T M N χ μ r) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
        = conj (cz * χ (d * aT) ^ n) * exp (((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln (d * aT) : ℂ))) * (c * ∏ u ∈ V, r u) * exp ((n : ℂ) * (ln (d * aT) : ℂ) * s) * LocalZetaFunction.B0 ∅ M μ b' φ w * L' := by
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k n
  have hl := adelic_analysis_logarithm_statement k
  have mc := s_MatrixZetaIntegrals_St_mc k n (V ∪ T) M g φ hn vec
  have h4 := step4X tw co hMS (fun u hu => vec.lev.1.2.2 u (by simpa using hu)) b' φ mc.lev r
  intro s w L' hs' hw hL
  let Φ : G k n → ℂ := fun y => AdelicProductTestFunction (V ∪ T) (DualLocalTestFunction V T M N χ μ r) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
  let X : G k n → ℂ := fun y => H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conjCharacter χ (GeneralLinearGroup.det y)) * exp (w * lnd y)
  let Xif : G k n → ℂ := fun y => if ∀ u ∉ V ∪ T, MatrixZetaIntegrals.Inv (gv u y) then X y else 0
  let Kw : ℂ := conj (cz * χ (d * aT) ^ n) * exp (w * ((n : ℂ) * (ln (d * aT) : ℂ)))
  have hΦ : ∀ y, Φ (blockScalarDiagonal n (d * aT) * y) = Kw * Xif y := fun y => by
    have hχd : χ (GeneralLinearGroup.det (blockScalarDiagonal n (d * aT) * y)) = χ (d * aT) ^ n * χ (GeneralLinearGroup.det y) := by rw [map_mul, det_scalarMatrix₄, map_mul, map_pow]
    simp only [Φ, Xif, X, Kw]
    rw [productFunction_scalar_substitution (V ∪ T) T Finset.subset_union_right _ b' al co.off d aT co.inf co.fin y, hcz, hχd, logNormDet_scalar_mul hl, conjCharacter_apply]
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
    (s_LocalZetaFunction_St_sbI k n (V ∪ T) (DualLocalTestFunction V T M N χ μ r) b' d⁻¹ (fun y => conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y))) w (dualLocalTestFunction_mem_TsF congruence_indicator_is_test_function s_LocalZetaFunction_St_fvT V T M N hMS χ μ hμ tw.ts r) hb1 hb2 hdinv hBc hwre).2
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
      funext fun u => by rw [s_LocalZetaFunction_St_unit k n (V ∪ T) M g φ hn vec u u.2, e_conj tw.ch (tw.un u u.2)]
    rw [this]; exact hL
  have hE := s_LocalZetaFunction_St_sbE k n (V ∪ T) M (fun u => (g u).map conj) (fun y => conj (TranslatedInnerProduct φ φ y)) (conjCharacter χ) (fun u => conj (e u)) (H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b') s w L'
    (s_LocalZetaFunction_matrixCoefficientConjugate k n (V ∪ T) M g _ mc) (isChar_conjCharacter tw.ch) hloc (fun u hu x y => H0_left C _ _ al b' u hu x y) (by linarith) hw hiX hL2
  have hKS : IntegrableOn X (IntegralAwayFrom (V ∪ T)) Measure.haar :=
    hiX.integrableOn.congr_fun (fun y hy => if_pos fun u hu a b => ((C.ko u _).1 (hy u hu) a b).1) (measurableSet_integrationDomain Bs C _)
  have h5 := h4 w hKS
  have hK : Kw = conj (cz * χ (d * aT) ^ n) * exp (((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln (d * aT) : ℂ))) * exp ((n : ℂ) * (ln (d * aT) : ℂ) * s) := by
    have : w * ((n : ℂ) * (ln (d * aT) : ℂ)) = ((n : ℂ) - 1) / 2 * ((n : ℂ) * (ln (d * aT) : ℂ)) + (n : ℂ) * (ln (d * aT) : ℂ) * s := by rw [hw]; ring
    simp only [Kw]; rw [this, Complex.exp_add]; ring
  calc ∫ y, Φ y ∂Measure.haar = ∫ y, Φ (blockScalarDiagonal n (d * aT) * y) ∂Measure.haar := (integral_mul_left_eq_self Φ _).symm
    _ = Kw * ∫ y, Xif y ∂Measure.haar := by simp only [hΦ]; exact integral_const_mul _ _
    _ = Kw * (L' * (c * (∏ u ∈ V, r u) * LocalZetaFunction.B0 ∅ M μ b' φ w)) := by rw [← h5]; congr 1
    _ = _ := by rw [hK]; ring

theorem schwartzBruhat_unit_idele (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (d : (Ad k)ˣ) (h1 : pinf d.val = 1) (h2 : ∀ u ∈ P, pv u d.val = 1)
    (h3 : ∀ u ∉ P, ‖pv u d.val‖ = 1) (x : Fin (n * n) → Ad k) : AdelicProductTestFunction P Ψ b (fun i => (d⁻¹).val * x i) = AdelicProductTestFunction P Ψ b fun i => ((1 : (Ad k)ˣ)⁻¹).val * x i := by
  obtain ⟨y, rfl⟩ : ∃ y : Fin (n * n) → Ad k, x = fun i => d.val * y i := ⟨fun i => (d⁻¹).val * x i, by simp⟩
  simp only [AdelicProductTestFunction, Units.inv_mul_cancel_left, inv_one, Units.val_one, one_mul, map_mul, norm_mul, Function.comp_def, h1]
  refine if_congr (forall₂_congr fun u hu => by simp only [h3 u hu, one_mul]) (congrArg _ (Finset.prod_congr rfl fun u hu => congrArg _ ?_)) rfl
  funext a b; simp only [mv, map_mul, h2 u hu, one_mul]

end GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
