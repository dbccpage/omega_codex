import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.UnequalRankTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.PairIntegralUnequalRank (AA RestrictedProductIntegrand half_coefficients_cusp_upperBlock rel th_meas th_inv th_bd hasAllGauges_mul_of_norm_le co_le co_cont)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm mul_comm_of_components_eq_one)

open GeneralLinearForms.Proofs₂.PairIntegralUnequalRank (placesOver_self_unequalRankBounds)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

theorem setup (hkf : SmoothVectors₃.St_kf) (hfit : RankinSelbergIntegrals.RankinSelbergAuxiliaryStatement) (hdat : TrivialExtensionDatumExists) (hdif : St_dif) (h : m < n) (h0 : 0 < m) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) :
    ∃ (X : Dat k k) (D M' : (Ad k)ˣ) (e : ℕ) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n), IsDif D ∧ RamifiedCutoffData X h.le S M M' e m T (fun _ => True) := by
  obtain ⟨X, hι, hc, -⟩ := hdat k
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨e, he, hk⟩ := hkf m
  obtain ⟨C, hC⟩ := hfit k k X D M 1 S one_pos hM
  obtain ⟨M', hF, -⟩ := hC S subset_rfl
  have lt' : ∀ v ∈ S, ‖pv v M'.val‖ < 1 := fun v hv => by simpa using hF.lt v hv
  obtain ⟨T, hT1, hT2⟩ := hk k k m n X h.le S M' D le_rfl h hD hF.md lt' hF.th
  exact ⟨X, D, M', e, T, hD, ⟨h0, hι, hc, hM, hF.md, hF.le, lt', he, ⟨hT1, hT2⟩, Or.inr ⟨h, rfl, rfl⟩⟩⟩

section
variable {X : Dat k k} {h : m < n} {S : Finset (Pl k)} {M M' : (Ad k)ˣ} {e : ℕ} {T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n}

theorem inT (hfmT : TranslateMeanProperties) (st : RamifiedCutoffData X h.le S M M' e m T (fun _ => True)) {η : (Ad k)ˣ →* ℂ} {a : Sys k} {v : AdelicBoundedContinuous k n} (hv : In η S a v) : In η S a (T v) := by
  obtain ⟨-, -, -, -, f5, -⟩ := hfmT k k n X.toExt S (M' ^ e) T st.kf.1
  have := f5 η a v (by rw [placesOver_self_unequalRankBounds]; exact fun u hu => (hv.2.2 u hu).1) (by rw [placesOver_self_unequalRankBounds]; exact hv)
  rwa [placesOver_self_unequalRankBounds] at this

theorem tau_one : tau m (1 : Fin n → (Ad k)ˣ) = 1 := Units.ext (by simp [tau, dg])

theorem exists_continuation_unequal_rank (hfmT : TranslateMeanProperties) (hfd : St_fDec) (hcon : St_con3) (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (h3 : CoefficientColumnMeanZero) (h4 : CoefficientFourierRelation) (hP : ProductOfCoefficientTowers) (hh : MirabolicExpansion.St_half)
    (hrt : AllRightTranslationProperties) (st : RamifiedCutoffData X h.le S M M' e m T (fun _ => True)) {η η' : (Ad k)ˣ →* ℂ} {a b : Sys k} {v : AdelicBoundedContinuous k n} {v' : AdelicBoundedContinuous k m} (hη : IsChar η)
    (hv : In η S a v) (hv' : In η' S b v') (hs : IsSmoothVector₃ v) (hL : Lev Set.univ M v) (hG : HasAllGauges (cutoffCoefficient h.le (T v) (fun _ => 1) (fun _ => True))) :
    ∃ K', Cont (fun g => cutoffCoefficient h.le (T v) (fun _ => 1) (fun _ => True) 0 g * co (-1) 0 v' g) (((n : ℝ) - m) / 2) 1 0 K' := by
  have hw : IsCuspidalFunction₂ (T v) := (inT (h := h) hfmT st hv).1
  obtain ⟨C, hC⟩ := hfd k m n h X η v M 1 e st.pos st.id hη hv.1 hv.2.1 hs hL
  have hwb := hC S M' T st.md st.kf.1 (fun i => by simp)
  rw [tau_one, (hrt k n).mul.1, st.c1] at hwb
  obtain ⟨hCB, hbd⟩ := th_bd h.le (T v) v' 1 isChar_one C (ln M') hwb
  obtain ⟨C3, hC3⟩ := hcon k m st.pos
  have hGw : HasAllGauges fun p (g : G k m) => co 1 p (T v) (up h.le g) := by
    have e : (fun p (g : G k m) => co 1 p (T v) (up h.le g)) = cutoffCoefficient h.le (T v) (fun _ => 1) (fun _ => True) := by
      funext p g; rw [aW_one_eq_coeff_upper_left]
    rw [e]; exact hG
  have := hC3 (AA h.le (T v) v' 1) (RestrictedProductIntegrand h.le (T v) v' 1) _ _ 1 (tower_of_cuspidal hm h3 hP hh h.le (T v) v' hw hv'.1)
    (hasAllGauges_mul_of_norm_le (Kb := ‖v'‖) hGw fun p g => by rw [norm_mul, isChar_one.abs, mul_one]; exact co_le h1 _ _ _ _)
    (rel hm h1 h4 h st.pos (T v) v' 1 hw hv'.1 isChar_one) (th_meas h1 h.le (T v) v' 1 isChar_one)
    (th_inv hm h2 h.le (T v) v' 1 hw hv'.1 isChar_one) (by positivity) hbd
  rw [AA_one_eq_mul_coeff] at this
  exact ⟨_, this⟩

theorem map_right_translate_arch_embedding (hfmT : TranslateMeanProperties) (st : RamifiedCutoffData X h.le S M M' e m T (fun _ => True)) (y : GL (Fin n) (EE k)) (v : AdelicBoundedContinuous k n) : T (RightTranslationOperator₂ (jE y) v) = RightTranslationOperator₂ (jE y) (T v) := by
  obtain ⟨-, f2, -⟩ := hfmT k k n X.toExt S (M' ^ e) T st.kf.1
  exact congrArg (fun L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => L v) (f2 y)

theorem local_euler_factor_tensor_unequal_rank (hfmT : TranslateMeanProperties) (hloc : PairIntegrandLocalFactors) (hwhi : CutOffWhittakerFormula) (hsp : LevelEigenspaceClosed) (hm : St_mat) (hc : St_cmp) (h1 : St_co1) (h2 : St_co2) (hrt : AllRightTranslationProperties)
    (st : RamifiedCutoffData X h.le S M M' e m T (fun _ => True)) {D : (Ad k)ˣ} (hD : IsDif D) (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) {η η' : (Ad k)ˣ →* ℂ} {a b : Sys k} {v : AdelicBoundedContinuous k n} {v' : AdelicBoundedContinuous k m}
    (hv : In η S a v) (hv' : In η' S b v') (hL : Lev Set.univ M v) (hab : ∀ u ∉ S, (a u).prod ≠ 0 ∧ (b u).prod ≠ 0)
    (x₀ : GL (Fin m) (EE k)) (hx : co 1 0 v (up h.le (jE x₀)) ≠ 0) (hx' : co (-1) 0 v' (jE x₀) ≠ 0) :
    Loc S 1 (((n : ℝ) - m) / 2) (fun g => cutoffCoefficient h.le (T v) (fun _ => 1) (fun _ => True) 0 g * co (-1) 0 v' g) (fun w Y => eulerFactorPolynomial (ten (a w) (b w)) Y) := by
  have C := hc k m
  have C' := hc k n
  have hat : ∀ {r : ℕ} (C : AdelicGLComponentProperties k r) (y : GL (Fin r) (EE k)), IsTrivialOff (S : Set (Pl k)) (jE y : G k r) := fun C y u _ => (C.jE y).2 u
  have hI1 : In η S a (RightTranslationOperator₂ (jE (up h.le x₀)) v) := ((hsp k n η S Set.univ a M fun u hu => (hv.2.2 u hu).1).2 v).1 _ (hat C' _) hv
  have hL1 : Lev Set.univ M (RightTranslationOperator₂ (jE (up h.le x₀)) v) := ((hsp k n η S Set.univ a M fun u hu => (hv.2.2 u hu).1).2 v).2 _ hL
  have hI1' : In η' S b (RightTranslationOperator₂ (jE x₀) v') := ((hsp k m η' S Set.univ b M fun u hu => (hv'.2.2 u hu).1).2 v').1 _ (hat C _) hv'
  have hW := hwhi k m n h.le X S M M' e m T _ η a _ (fun _ => 1) st hI1 hL1
  have hb1 : ∀ u ∉ (S : Set (Pl k)), ‖pv u (algebraMap k _ (1 : k))‖ = ‖pv u D.val‖ := hU.2 D hD
  have key : ∀ g : G k m, cutoffCoefficient h.le (T (RightTranslationOperator₂ (jE (up h.le x₀)) v)) (fun _ => 1) (fun _ => True) 0 g = cutoffCoefficient h.le (T v) (fun _ => 1) (fun _ => True) 0 (g * jE x₀) := fun g => by
    rw [aW_one_eq_coeff_upper_left, aW_one_eq_coeff_upper_left, map_right_translate_arch_embedding (h := h) hfmT st, coeff_right_translate_apply h1, map_mul, upper_left_embedding_arch_embedding hm C C']
  have hbase := GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart.base hfmT h2 C' hm (hrt k n) st v hv.1.1 hL
  have := hloc k m n h.le X η η' 1 S a b 1 1 D (fun _ => 1) _ (RightTranslationOperator₂ (jE x₀) v') st.pos st.id hD hW hI1'
    (by rw [st.c1]; exact base_one _ _ _ hb1) (base_one _ _ _ fun u hu => by rw [map_neg, map_neg, norm_neg]; exact hb1 u hu)
    (fun u hu => ⟨characterAt_one₂ u, hab u hu⟩)
    (by
      rw [diagonal_unit_one_of_commRing, key, one_mul, aW_one_eq_coeff_upper_left, hbase.2.2.1 _ fun u _ => by rw [upper_left_embedding_arch_embedding hm C C']; exact (C'.jE _).2 u]
      exact hx)
    (by rw [diagonal_unit_one_of_commRing, coeff_right_translate_apply h1, one_mul]; exact hx')
  refine loc_tr C S 1 _ _ _ x₀ ?_
  simp only [MonoidHom.one_apply, mul_one, one_mul, key, coeff_right_translate_apply h1] at this
  exact this
end

end GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue
