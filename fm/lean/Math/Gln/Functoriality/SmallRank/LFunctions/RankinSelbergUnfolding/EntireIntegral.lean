import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row row_le row_surj row_eq row_ne row_one)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {n m : ℕ} {F : Type} [Field F] [NumberField F]
theorem rpow_mul_le_min_self_inv {a d d' s M y : ℝ} {r t : ℕ} (a0 : 0 < a) (d0 : 0 < d) (d0' : 0 < d')
    (hs : s = min (min 1 (min d d')) (min a a⁻¹)) (hM : M = max (max 1 (max d⁻¹ d'⁻¹)) (max a a⁻¹)) (hy : |y| ≤ t) :
    s ^ (r + t + 1) * M ^ r * a ^ y ≤ min a a⁻¹ := by
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have s1 : s ≤ 1 := hs ▸ (min_le_left _ _).trans (min_le_left _ _)
  have s2 : s ≤ d := hs ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : s ≤ d' := hs ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have s6 : s ≤ min a a⁻¹ := hs ▸ min_le_right _ _
  have s4 : s * a ≤ 1 := (mul_le_mul_of_nonneg_right (s6.trans (min_le_right _ _)) a0.le).trans_eq (inv_mul_cancel₀ a0.ne')
  have s5 : s * a⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀' a0, mul_one]; exact s6.trans (min_le_left _ _)
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have h1 : s * M ≤ 1 := by
    simp only [hM, mul_max_of_nonneg _ _ s0, max_le_iff, mul_inv_le_iff₀' d0, mul_inv_le_iff₀' d0', mul_one]
    exact ⟨⟨s1, s2, s3⟩, s4, s5⟩
  have h2 : s ^ t * a ^ y ≤ 1 := by
    rcases le_total a 1 with l | l
    · calc _ ≤ s ^ t * a ^ (-(t : ℝ)) := by
            gcongr ?_ * ?_; exact Real.rpow_le_rpow_of_exponent_ge a0 l (abs_le.1 hy).1
        _ = (s * a⁻¹) ^ t := by rw [Real.rpow_neg a0.le, Real.rpow_natCast, mul_pow, inv_pow]
        _ ≤ 1 := pow_le_one₀ (by positivity) s5
    · calc _ ≤ s ^ t * a ^ (t : ℝ) := by
            gcongr ?_ * ?_; exact Real.rpow_le_rpow_of_exponent_le l (abs_le.1 hy).2
        _ = (s * a) ^ t := by rw [Real.rpow_natCast, mul_pow]
        _ ≤ 1 := pow_le_one₀ (by positivity) s4
  calc _ = (s * M) ^ r * (s ^ t * a ^ y) * s := by ring
    _ ≤ 1 ^ r * 1 * min a a⁻¹ := by gcongr
    _ = _ := by simp
theorem globalIntegralEntire_of_majorant (hM : FourierCoefficientMajorant) : GlobalIntegralEntire := by
  intro F _ _ n m l b U μ D r x y hn hU hμ hD
  have : NeZero n := ⟨hn.ne'⟩
  have h := ps_b (F := F) b
  obtain ⟨L, -, H⟩ := hM F n m l b U hn hU
  have V : IntegrableOn (fun g : G F n => min (ad g) (ad g)⁻¹) D μ :=
    ⟨(ad_cont.measurable.min ad_cont.measurable.inv).aestronglyMeasurable, by
      refine lt_of_le_of_lt (lintegral_mono fun g => ?_) (vol hn hD).lt_top
      rw [Real.enorm_eq_ofReal (le_min (ad_pos g).le (inv_pos.2 (ad_pos g)).le)]⟩
  have key : ∀ t : ℕ, ∃ (k : ℕ) (C : ℝ), ∀ φ B φ' B', IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → HasModerateGrowth₃ r B' φ' → ∀ z : ℂ, |z.re| ≤ t → ∀ g,
      ‖PartialWhittakerCoefficient (χb F b) (n + 1) φ (em l.le g) * φ' g * (ad g : ℂ) ^ z‖ ≤ C * B * B' * min (ad g) (ad g)⁻¹ := fun t => by
    obtain ⟨k, C, H⟩ := H (r + t + 1)
    refine ⟨k, |C|, fun φ B φ' B' a1 a2 a3 a4 z hz g => ?_⟩
    have B0 := A1.RightDerivativesBounded.nn a3
    have := ad_pos g; have := normalizedMinimalVector_pos g; have := dd'_pos g
    have M0 : 0 < MM g := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
    have B1 : 0 ≤ B' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (a4 g)) (pow_pos M0 r)
    have s0 : 0 ≤ small g := by unfold small; positivity
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g)]
    calc _ ≤ |C| * B * small g ^ (r + t + 1) * (B' * MM g ^ r) * ad g ^ z.re := by
          gcongr
          · exact (H φ B a1 a2 a3 g).1.trans (by gcongr; exact le_abs_self _)
          · exact a4 g
      _ = |C| * B * B' * (small g ^ (r + t + 1) * MM g ^ r * ad g ^ z.re) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_le_min_self_inv (ad_pos g) (normalizedMinimalVector_pos g) (dd'_pos g) rfl rfl hz) (by positivity)
  obtain ⟨t, ht⟩ := exists_nat_ge (|x| + |y| + |((m : ℝ) - n) / 2|)
  obtain ⟨k, C, hk⟩ := key t
  refine ⟨k, C * ∫ g in D, min (ad g) (ad g)⁻¹ ∂μ, fun φ B φ' B' a1 a2 a3 a4 a5 => ?_⟩
  have me : ∀ z : ℂ, AEStronglyMeasurable (fun g => PartialWhittakerCoefficient (χb F b) (n + 1) φ (em l.le g) * φ' g * (ad g : ℂ) ^ z) (μ.restrict D) :=
    fun z => ((((W_cont h a1.cont _).comp (em_cont _)).mul a4.cont).measurable.mul (cpow_meas z)).aestronglyMeasurable
  have re : ∀ s : ℂ, (s - ((m : ℂ) - n) / 2).re = s.re - ((m : ℝ) - n) / 2 := fun s => by simp
  refine ⟨differentiableOn_univ.1 (holo_int isOpen_univ (fun g => Differentiable.differentiableOn ?_) (fun s _ => me _)
    fun s₀ _ => ?_), fun s h1 h2 => ?_⟩
  · exact ((differentiable_id.sub_const _).const_cpow (.inl (Complex.ofReal_ne_zero.2 (ad_pos g).ne'))).const_mul _
  · obtain ⟨t, ht⟩ := exists_nat_ge (‖s₀‖ + 1 + |((m : ℝ) - n) / 2|)
    obtain ⟨k, C, hk⟩ := key t
    obtain ⟨B, hB⟩ := a1.bd k
    refine ⟨_, V.const_mul (C * B * B'), _, Metric.ball_mem_nhds s₀ one_pos, .of_forall fun g s hs =>
      hk φ B φ' B' a1 a2 hB a5 _ ?_ g⟩
    have := Complex.abs_re_le_norm s
    have := norm_le_insert' s s₀
    have := mem_ball_iff_norm.1 hs
    rw [re]; exact (abs_sub _ _).trans (by linarith)
  · have b := hk φ B φ' B' a1 a2 a3 a5 (s - ((m : ℂ) - n) / 2) (by
      have : |s.re| ≤ |x| + |y| := abs_le.2 ⟨by linarith [neg_abs_le x, abs_nonneg y], by linarith [le_abs_self y, abs_nonneg x]⟩
      rw [re]; exact (abs_sub _ _).trans (by linarith))
    refine ⟨(norm_integral_le_of_norm_le (V.const_mul _) (.of_forall b)).trans_eq ?_, (V.const_mul _).mono' (me _) (.of_forall b)⟩
    rw [integral_const_mul]; ring
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
def cj (x : ArchimedeanCompletionProduct F) : ArchimedeanCompletionProduct F := (x.1, fun w => conj (x.2 w))
theorem archimedeanTrace_smul₂ (τ : ℝ) (x : ArchimedeanCompletionProduct F) : trI (τ • x) = τ * trI x := by
  simp [trI, Finset.mul_sum]; ring_nf; simp [Finset.mul_sum, mul_comm, mul_left_comm]
theorem archimedeanTrace_zero : trI (0 : ArchimedeanCompletionProduct F) = 0 := by simp [trI]
theorem archimedeanTrace_sum {ι : Type} (s : Finset ι) (f : ι → ArchimedeanCompletionProduct F) : trI (∑ i ∈ s, f i) = ∑ i ∈ s, trI (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [archimedeanTrace_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LocalHarmonicAnalysis.StrongMultiplicityOne₂.archimedeanTrace_add, ih]
theorem norm_archimedeanConj (x : ArchimedeanCompletionProduct F) : ‖cj x‖ = ‖x‖ := by
  simp only [cj, Prod.norm_def]
  congr 1
  simp only [Pi.norm_def, RCLike.nnnorm_conj]
theorem archimedeanTrace_mul_conj (x : ArchimedeanCompletionProduct F) : trI (x * cj x) = ∑ w, x.1 w ^ 2 + ∑ w, 2 * ‖x.2 w‖ ^ 2 := by
  simp only [trI, cj, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow, Complex.ofReal_re, sq]
theorem norm_sq_le_archimedeanTrace (x : ArchimedeanCompletionProduct F) : ‖x‖ ^ 2 ≤ trI (x * cj x) := by
  rw [archimedeanTrace_mul_conj]
  have a1 : 0 ≤ ∑ w, x.1 w ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a2 : 0 ≤ ∑ w, 2 * ‖x.2 w‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  set T := ∑ w, x.1 w ^ 2 + ∑ w, 2 * ‖x.2 w‖ ^ 2
  have k : ‖x‖ ≤ Real.sqrt T := by
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => Real.le_sqrt_of_sq_le ?_)
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => Real.le_sqrt_of_sq_le ?_)
    · rw [Real.norm_eq_abs, sq_abs]
      exact (Finset.single_le_sum (f := fun w => x.1 w ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ w)).trans
        (le_add_of_nonneg_right a2)
    · exact (le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans ((Finset.single_le_sum (f := fun w => 2 * ‖x.2 w‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ w)).trans (le_add_of_nonneg_left a1))
  calc ‖x‖ ^ 2 ≤ Real.sqrt T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k 2
    _ = T := Real.sq_sqrt (add_nonneg a1 a2)
theorem norm_sq_le_archimedeanTrace_sum (X : Fin n → ArchimedeanCompletionProduct F) : ‖X‖ ^ 2 ≤ trI (∑ i, X i * cj (X i)) := by
  rw [archimedeanTrace_sum]
  have a : 0 ≤ ∑ i, trI (X i * cj (X i)) := Finset.sum_nonneg fun i _ => (sq_nonneg _).trans (norm_sq_le_archimedeanTrace _)
  have k : ‖X‖ ≤ Real.sqrt (∑ i, trI (X i * cj (X i))) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ((norm_sq_le_archimedeanTrace _).trans
      (Finset.single_le_sum (f := fun i => trI (X i * cj (X i))) (fun i _ => (sq_nonneg _).trans (norm_sq_le_archimedeanTrace _))
        (Finset.mem_univ i)))
  calc ‖X‖ ^ 2 ≤ _ := pow_le_pow_left₀ (norm_nonneg _) k 2
    _ = _ := Real.sq_sqrt a
theorem iteratedDeriv_const_mul_cexp (c A : ℂ) (k : ℕ) : iteratedDeriv k (fun τ : ℝ => A * Complex.exp (c * τ)) =
    fun τ : ℝ => c ^ k * (A * Complex.exp (c * τ)) := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun τ : ℝ => A * Complex.exp (c * τ)) = fun τ : ℝ => (c * A) * Complex.exp (c * τ) from
      funext fun τ => (((((hasDerivAt_id τ).ofReal_comp).const_mul c).cexp).const_mul A).deriv.trans (by simp; ring), ih]
    funext τ; ring
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI χK)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (xk xM xk_val_eq_xM xM_apply_eq_dite LeadingInclusionMatrix xk_map_zero)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem xM_smul_eq_one_add {A : Type} [CommRing A] [Algebra ℝ A] (l : n < m) (τ : ℝ) (v : Fin n → A) :
    xM l (τ • v) = 1 + τ • vecMulVec (LeadingInclusionMatrix A m n *ᵥ v) (Pi.single ⟨n, l⟩ 1) := by
  rw [xM, mulVec_smul, smul_vecMulVec]
def Λl (l : n < m) : (Fin n → ArchimedeanCompletionProduct F) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ F m where
  toFun y := (fun w => vecMulVec (LeadingInclusionMatrix ℝ m n *ᵥ fun i => (y i).1 w) (Pi.single ⟨n, l⟩ 1),
    fun w => vecMulVec (LeadingInclusionMatrix ℂ m n *ᵥ fun i => (y i).2 w) (Pi.single ⟨n, l⟩ 1))
  map_add' y z := Prod.ext (funext fun w => by
      simp only [Pi.add_apply, Prod.fst_add]; rw [show (fun i => (y i).1 w + (z i).1 w) = (fun i => (y i).1 w) + fun i => (z i).1 w
        from rfl, mulVec_add, add_vecMulVec])
    (funext fun w => by
      simp only [Pi.add_apply, Prod.snd_add]; rw [show (fun i => (y i).2 w + (z i).2 w) = (fun i => (y i).2 w) + fun i => (z i).2 w
        from rfl, mulVec_add, add_vecMulVec])
  map_smul' τ y := Prod.ext (funext fun w => by
      simp only [Pi.smul_apply, Prod.smul_fst, RingHom.id_apply, Prod.smul_mk]
      rw [show (fun i => τ • (y i).1 w) = τ • fun i => (y i).1 w from rfl, mulVec_smul, smul_vecMulVec])
    (funext fun w => by
      simp only [Pi.smul_apply, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]
      rw [show (fun i => τ • (y i).2 w) = τ • fun i => (y i).2 w from rfl, mulVec_smul, smul_vecMulVec])
theorem rI_yk_smul (l : n < m) (y : Fin n → ArchimedeanCompletionProduct F) (τ : ℝ) :
    rI (yk l fun i => ((τ • y i : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F))).1.1 = τ • Λl l y + 1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR w) (xk l _)).val = _
    rw [map_xk, xk_val_eq_xM, show (fun i => LocalHarmonicAnalysis.FlathNumberField.eR w ((τ • y i : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F))) = τ • fun i => (y i).1 w from rfl,
      xM_smul_eq_one_add, add_comm]; rfl
  · show (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (xk l _)).val = _
    rw [map_xk, xk_val_eq_xM, show (fun i => LocalHarmonicAnalysis.FlathNumberField.eC w ((τ • y i : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F))) = τ • fun i => (y i).2 w from rfl,
      xM_smul_eq_one_add, add_comm]; rfl
theorem yk_archimedean_part (l : n < m) (x : Fin n → ArchimedeanCompletionProduct F) :
    (yk l fun i => (x i, (0 : FiniteAdeles₄ F))).1 = ((yk l fun i => (x i, (0 : FiniteAdeles₄ F))).1.1, 1) := by
  refine Prod.ext rfl ?_
  show GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct F) (FiniteAdeles₄ F)) (xk l _) = 1
  rw [map_xk]; exact xk_map_zero l
theorem chi_inf (b : Bool) (a : ArchimedeanCompletionProduct F) : (χb F b (a, (0 : FiniteAdeles₄ F)) : ℂ) =
    Complex.exp (((if b then 1 else -1 : ℝ) * (2 * Real.pi * trI a) : ℝ) * Complex.I) := by
  have e : ∀ a : ArchimedeanCompletionProduct F, χK F (a, 0) = Complex.exp ((2 * Real.pi * trI a : ℝ) * Complex.I) := fun a => by
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap]; simp [Circle.coe_exp]
  cases b
  · simp only [χb, Bool.false_eq_true, ↓reduceIte, AddChar.inv_apply]
    rw [show -((a, 0) : AdeleRingProduct F) = (-a, 0) by simp, e, show -a = (-1 : ℝ) • a by simp, archimedeanTrace_smul₂]
    congr 2; push_cast; ring
  · simp only [χb, ↓reduceIte, e]; congr 2; push_cast; ring
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI χK)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem exists_linearMap_norm_bound {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] (f : E →ₗ[ℝ] A) : ∃ C ≥ (0 : ℝ), ∀ x, ‖f x‖ ≤ C * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap f‖, norm_nonneg _, (LinearMap.toContinuousLinearMap f).le_opNorm⟩
theorem norm_one_smulRight_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (v : A) : ‖(1 : ℝ →L[ℝ] ℝ).smulRight v‖ ≤ ‖v‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le
theorem dec_W (l : n < m) (b : Bool) : ∃ κ ≥ (0 : ℝ), ∀ φ : G F m → ℂ, IsSmoothBoundedCuspidal φ → ∀ (j : ℕ) (B : ℝ), RightDerivativesBounded₂ j B φ → ∀ h : G F n,
    ‖PartialWhittakerCoefficient (χb F b) n φ (em l.le h)‖ * ‖inf (lr h)‖ ^ j ≤ B * κ ^ j := by
  obtain ⟨K0, K00, hK0⟩ := exists_linearMap_norm_bound (Λl (F := F) l)
  refine ⟨K0 / (2 * Real.pi), by positivity, fun φ hφ j B hB h => ?_⟩
  have hχ := ps_b (F := F) b
  obtain ⟨smψ, semψ⟩ := A1.sm_WK_and_sem_WK hχ hφ.cont hφ.sm hφ.bd n
  set ψ := PartialWhittakerCoefficient (χb F b) n φ
  have hBψ := semψ j B hB
  set X := inf (lr h)
  set y : Fin n → ArchimedeanCompletionProduct F := fun i => cj (X i)
  set A := ψ (em l.le h)
  set θ := trI (∑ i, X i * y i)
  have hθ : ‖X‖ ^ 2 ≤ θ := norm_sq_le_archimedeanTrace_sum X
  have θ0 : 0 ≤ θ := (sq_nonneg _).trans hθ
  set σ : ℝ := if b then 1 else -1
  set c : ℂ := ((σ * (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I
  have key : ∀ τ : ℝ, lc ψ (em l.le h) (τ • Λl l y + 1) = A * Complex.exp (c * τ) := fun τ => by
    rw [← rI_yk_smul, A1.localChart_matrixRealisation, ← yk_archimedean_part, show ψ = PartialWhittakerCoefficient (χb F b) n φ from rfl, partialWhittakerCoefficient_mul_columnUnipotent hχ (pa_of_au hφ.toAu) l h, mul_comm]
    congr 1
    have e : lr h ⬝ᵥ (fun i => ((τ • y i : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F))) = (τ • ∑ i, X i * y i, 0) := by
      refine Prod.ext ?_ ?_
      · rw [dotProduct, Prod.fst_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [X, inf, mul_smul_comm]
      · rw [dotProduct, Prod.snd_sum]; simp
    rw [e, chi_inf, archimedeanTrace_smul₂]
    congr 1; simp only [c]; push_cast; ring
  have hy : ‖y‖ ≤ ‖X‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_archimedeanConj _).le.trans (norm_le_pi_norm X i)
  have d := A1.norm_aff A1.isOpen_range_rI (smψ (em l.le h)) ((1 : ℝ →L[ℝ] ℝ).smulRight (Λl l y)) 1 (x := 0)
    (by simpa using A1.one_mem_range_matrixRealisation) j
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, zero_smul, zero_add, key] at d
  replace d := d.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_one_smulRight_le _) j) (norm_nonneg _))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_cexp] at d
  have nc : ‖c‖ = 2 * Real.pi * θ := by
    simp only [c, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have s1 : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
    rw [s1, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_nonneg θ0, one_mul]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul, norm_pow, nc] at d
  have d2 : (2 * Real.pi * θ) ^ j * ‖A‖ ≤ B * (K0 * ‖X‖) ^ j :=
    d.trans (mul_le_mul (hBψ j le_rfl (em l.le h)) (pow_le_pow_left₀ (norm_nonneg _) ((hK0 y).trans (mul_le_mul_of_nonneg_left hy K00)) j) (by positivity)
      ((norm_nonneg _).trans (hBψ j le_rfl (em l.le h))))
  have B0 : 0 ≤ B := A1.RightDerivativesBounded.nn hBψ
  rcases eq_or_lt_of_le (norm_nonneg X) with hX | hX
  · rw [← hX]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using A1.RightDerivativesBounded.norm hBψ (em l.le h)
    · rw [zero_pow hj.ne', mul_zero]; positivity
  · have p0 : 0 < (2 * Real.pi) ^ j * ‖X‖ ^ j := by positivity
    rw [← mul_le_mul_iff_of_pos_left p0]
    calc (2 * Real.pi) ^ j * ‖X‖ ^ j * (‖A‖ * ‖X‖ ^ j) = (2 * Real.pi * ‖X‖ ^ 2) ^ j * ‖A‖ := by ring
      _ ≤ (2 * Real.pi * θ) ^ j * ‖A‖ := by gcongr
      _ ≤ B * (K0 * ‖X‖) ^ j := d2
      _ = (2 * Real.pi) ^ j * ‖X‖ ^ j * (B * (K0 / (2 * Real.pi)) ^ j) := by
          rw [div_pow, mul_pow]; field_simp
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem norm_partialWhittakerCoefficient_le {χ : AddChar (AdeleRingProduct F) ℂ} (hχ : IsNondegenerateAdeleCharacter χ) {φ : G F m → ℂ} {k : ℕ} {g : G F m} {C : ℝ}
    (h : ∀ u : AdelicColumnRadical m F k, ‖φ (u.1.1 * g)‖ ≤ C) : ‖PartialWhittakerCoefficient χ k φ g‖ ≤ C :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le (qV k) (.of_forall fun u => by
    rw [norm_mul, Complex.norm_conj, hχ.nrm, mul_one]; exact h u)
theorem fourierCoefficientMajorant_of_decay (hD : Decay) : FourierCoefficientMajorant := by
  intro F _ _ n m l b U hn hU
  have hχ := ps_b (F := F) b
  obtain ⟨L, L0, hL⟩ := lev_W (F := F) l b hU
  obtain ⟨κ, κ0, hκ⟩ := dec_W (F := F) l b
  refine ⟨L, L0, fun N => ?_⟩
  obtain ⟨NA, KA, KA0, hA⟩ := normalizedMinimalVector_unipotent_succ_le_small_pow (F := F) hn l N
  obtain ⟨NB, KB, KB0, hB⟩ := normalizedMinimalVector_unipotent_le_small_pow (F := F) hn l (2 * N)
  obtain ⟨kA, CA, hCA⟩ := hD F m U NA (by omega) hU
  obtain ⟨kB, CB, hCB⟩ := hD F m U NB (by omega) hU
  set D1 := 2 ^ (2 * N) * max 1 (κ ^ (2 * N))
  set C1 := |CB| * KB
  refine ⟨max kA (max kB (2 * N)), |CA| * KA + (C1 + D1), fun φ B hφ hU' hB' h => ?_⟩
  have sA : RightDerivativesBounded₂ kA B φ := A1.RightDerivativesBounded.mono hB' (le_max_left _ _) le_rfl
  have sB : RightDerivativesBounded₂ kB B φ := A1.RightDerivativesBounded.mono hB' ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
  have s2 : RightDerivativesBounded₂ (2 * N) B φ := A1.RightDerivativesBounded.mono hB' ((le_max_right _ _).trans (le_max_right _ _)) le_rfl
  have B0 : 0 ≤ B := A1.RightDerivativesBounded.nn hB'
  have : NeZero n := ⟨hn.ne'⟩
  have sm0 : 0 ≤ small h := by
    have := ad_pos h; have := normalizedMinimalVector_pos h; have := dd'_pos h; unfold small; positivity
  have sm20 := small2_nonneg hn h
  have C10 : 0 ≤ C1 := by positivity
  have D10 : 0 ≤ D1 := by positivity
  have : NeZero m := ⟨by omega⟩
  have hx0 : ∀ g : G F m, 0 ≤ min 1 (min (dd g) (dd' g)) := fun g => by
    have := normalizedMinimalVector_pos g; have := dd'_pos g; positivity
  refine ⟨?_, ?_, hL φ hφ.toAu hU' h⟩
  · refine norm_partialWhittakerCoefficient_le hχ fun u => (hCA φ B hφ hU' sA _).trans ?_
    calc CA * B * min 1 (min (dd (u.1.1 * em l.le h)) (dd' (u.1.1 * em l.le h))) ^ NA ≤
          |CA| * B * min 1 (min (dd (u.1.1 * em l.le h)) (dd' (u.1.1 * em l.le h))) ^ NA :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) B0) (pow_nonneg (hx0 _) _)
      _ ≤ |CA| * B * (KA * small h ^ N) := by gcongr; exact hA h u.1 u.2
      _ ≤ _ := by
          have : |CA| * KA ≤ |CA| * KA + (C1 + D1) := le_add_of_nonneg_right (by positivity)
          calc |CA| * B * (KA * small h ^ N) = (|CA| * KA) * B * small h ^ N := by ring
            _ ≤ _ := by gcongr
  · set ψ := PartialWhittakerCoefficient (χb F b) n φ (em l.le h)
    set X := ‖inf (lr h)‖
    have X0 : 0 ≤ X := norm_nonneg _
    have p1 : ‖ψ‖ ≤ C1 * B * small2 h ^ (2 * N) := by
      refine norm_partialWhittakerCoefficient_le (ps_b b) fun u => (hCB φ B hφ hU' sB _).trans ?_
      calc CB * B * min 1 (min (dd (u.1.1 * em l.le h)) (dd' (u.1.1 * em l.le h))) ^ NB ≤
            |CB| * B * min 1 (min (dd (u.1.1 * em l.le h)) (dd' (u.1.1 * em l.le h))) ^ NB :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) B0) (pow_nonneg (hx0 _) _)
        _ ≤ |CB| * B * (KB * small2 h ^ (2 * N)) := by gcongr; exact hB h u.1 u.2
        _ = _ := by ring
    have p2 : ‖ψ‖ * (1 + X) ^ (2 * N) ≤ B * D1 := by
      have a0 := hκ φ hφ 0 B (A1.RightDerivativesBounded.mono s2 (Nat.zero_le _) le_rfl) h
      have a1 := hκ φ hφ (2 * N) B s2 h
      simp only [pow_zero, mul_one] at a0
      calc ‖ψ‖ * (1 + X) ^ (2 * N) ≤ ‖ψ‖ * (2 ^ (2 * N) * max 1 (X ^ (2 * N))) := by
            gcongr
            calc (1 + X) ^ (2 * N) ≤ (2 * max 1 X) ^ (2 * N) := by gcongr; linarith [le_max_left 1 X, le_max_right 1 X]
              _ = 2 ^ (2 * N) * max 1 (X ^ (2 * N)) := by
                rw [mul_pow]; congr 1
                rcases le_total 1 X with e | e
                · rw [max_eq_right e, max_eq_right (one_le_pow₀ e)]
                · rw [max_eq_left e, max_eq_left (pow_le_one₀ X0 e), one_pow]
        _ = 2 ^ (2 * N) * max ‖ψ‖ (‖ψ‖ * X ^ (2 * N)) := by
            rw [mul_left_comm, mul_max_of_nonneg _ _ (norm_nonneg ψ), mul_one]
        _ ≤ 2 ^ (2 * N) * max B (B * κ ^ (2 * N)) := by gcongr
        _ = _ := by
            rw [show max B (B * κ ^ (2 * N)) = B * max 1 (κ ^ (2 * N)) by rw [mul_max_of_nonneg _ _ B0, mul_one]]
            simp only [D1]; ring
    have q0 : 0 < (1 + X) ^ N := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ q0]
    have key : (‖ψ‖ * (1 + X) ^ N) ^ 2 ≤ ((C1 + D1) * B * small2 h ^ N) ^ 2 := by
      calc (‖ψ‖ * (1 + X) ^ N) ^ 2 = ‖ψ‖ * (‖ψ‖ * (1 + X) ^ (2 * N)) := by ring
        _ ≤ (C1 * B * small2 h ^ (2 * N)) * (B * D1) := mul_le_mul p1 p2 (by positivity) (by positivity)
        _ = (C1 * D1) * (B * small2 h ^ N) ^ 2 := by ring
        _ ≤ (C1 + D1) ^ 2 * (B * small2 h ^ N) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = _ := by ring
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key
    calc ‖ψ‖ * (1 + X) ^ N ≤ (C1 + D1) * B * small2 h ^ N := this
      _ ≤ (|CA| * KA + (C1 + D1)) * B * small2 h ^ N := 
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg (abs_nonneg CA) KA0)) B0)
            (pow_nonneg sm20 N)
end RankinSelbergTheory.C2
end
end
section
noncomputable section
namespace RankinSelbergTheory.C2
theorem unfoldingFirstStep_of_decay (hD : Decay) : UnfoldingFirstStep := unfoldingFirstStep_of_majorant (fourierCoefficientMajorant_of_decay hD)
theorem unf_of_decay (hD : Decay) : CuspidalUnfolding := unfolding_of_majorant_of_decay (fourierCoefficientMajorant_of_decay hD) hD
theorem ient' (hD : Decay) : GlobalIntegralEntire := globalIntegralEntire_of_majorant (fourierCoefficientMajorant_of_decay hD)
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem minimalVector_mul_le_near_one [NeZero n] {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 (1 : G F n), ∀ x ∈ V, ∀ g, mv (g * x) ≤ (1 + ε) * mv g := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set δ := ε / n with hδ
  have d0 : 0 < δ := by positivity
  let V : Set (G F n) := ⋂ i, ⋂ j, {x | ‖(adelicMatrixHom₂ x i j).1 - ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct F)) i j).1‖ < δ ∧ (adelicMatrixHom₂ x i j).2 ∈ IntegralFiniteAdeles₃ F}
  have ov : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => by
    have c : Continuous fun x : G F n => adelicMatrixHom₂ x i j := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.matrix_elem _ _
    exact (isOpen_lt (continuous_norm.comp ((continuous_fst.comp c).sub continuous_const)) continuous_const).inter
      (isOpen_integralFiniteAdeles₄.preimage (continuous_snd.comp c))
  have m1 : (1 : G F n) ∈ V := by
    simp only [V, mem_iInter]
    intro i j
    refine ⟨by simpa [map_one] using d0, ?_⟩
    rw [map_one]
    by_cases e : i = j
    · subst e; simpa using one_mem _
    · simpa [one_apply_ne e] using zero_mem _
  refine ⟨V, ov.mem_nhds m1, fun x hx g => ?_⟩
  simp only [V, mem_iInter] at hx
  have key : ∀ y : AdelicRowVector F (Fin n), ‖inf (act y x)‖ ≤ (1 + ε) * ‖inf y‖ ∧ (Lev 1 y → Lev 1 (act y x)) := fun y => by
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_, fun h j => ?_⟩
    · have e : inf (act y x) j = inf y j + ∑ i, inf y i * ((adelicMatrixHom₂ x i j).1 - ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct F)) i j).1) := by
        have : inf (act y x) j = ∑ i, inf y i * (adelicMatrixHom₂ x i j).1 := Prod.fst_sum
        rw [this]
        simp only [mul_sub, Finset.sum_sub_distrib]
        have : ∑ i, inf y i * ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct F)) i j).1 = inf y j := by
          rw [Finset.sum_eq_single j (fun i _ hi => by simp [one_apply_ne hi]) (by simp)]
          simp
        rw [this]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have b : ‖∑ i, inf y i * ((adelicMatrixHom₂ x i j).1 - ((1 : Matrix (Fin n) (Fin n) (AdeleRingProduct F)) i j).1)‖ ≤ n * (‖inf y‖ * δ) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖inf y‖ * δ) fun i _ => (norm_mul_le _ _).trans
          (mul_le_mul (norm_le_pi_norm _ i) (hx i j).1.le (norm_nonneg _) (norm_nonneg _))).trans ?_)
        rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have e2 : (n : ℝ) * (‖inf y‖ * δ) = ε * ‖inf y‖ := by rw [hδ]; field_simp
      have := norm_le_pi_norm (inf y) j
      nlinarith
    · have : (act y x j).2 = ∑ i, (y i).2 * (adelicMatrixHom₂ x i j).2 := Prod.snd_sum
      rw [this, Finset.mul_sum]
      refine sum_mem fun i _ => ?_
      rw [← mul_assoc]
      exact mul_mem (h i) (hx i j).2
  rw [← inv_mul_le_iff₀ (by positivity)]
  refine le_mv fun ξ a t b d => ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  obtain ⟨h1, h2⟩ := key (act (rv ξ) (scA t * g))
  rw [← act_mul, mul_assoc] at h1 h2
  exact (mv_le a b (h2 d)).trans h1
theorem mv_cont [NeZero n] : Continuous (mv : G F n → ℝ) := by
  refine continuous_iff_continuousAt.2 fun g => Metric.continuousAt_iff'.2 fun η hη => ?_
  have M0 : 0 < mv g := mv_pos g
  set ε := min 1 (η / (3 * mv g)) with hε
  have e0 : 0 < ε := lt_min one_pos (by positivity)
  have e1 : ε ≤ 1 := min_le_left _ _
  have e2 : ε * mv g ≤ η / 3 := by
    have : ε ≤ η / (3 * mv g) := min_le_right _ _
    calc ε * mv g ≤ η / (3 * mv g) * mv g := by gcongr
      _ = η / 3 := by field_simp
  obtain ⟨V, hV, H⟩ := minimalVector_mul_le_near_one (F := F) (n := n) e0
  have hV' : {x : G F n | x ∈ V ∧ x⁻¹ ∈ V} ∈ 𝓝 (1 : G F n) :=
    inter_mem hV (continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hV))
  have c : Tendsto (fun y : G F n => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    have : Continuous fun y : G F n => g⁻¹ * y := continuous_const.mul continuous_id
    simpa using this.tendsto g
  filter_upwards [c hV'] with y hy
  obtain ⟨a, b⟩ := hy
  have u1 : mv (g * (g⁻¹ * y)) ≤ (1 + ε) * mv g := H _ a g
  have u2 : mv (y * (g⁻¹ * y)⁻¹) ≤ (1 + ε) * mv y := H _ b y
  rw [_root_.mul_inv_rev, inv_inv] at u2
  rw [mul_inv_cancel_left] at u1
  have u3 : mv (y * (y⁻¹ * g)) = mv g := by rw [mul_inv_cancel_left]
  rw [u3] at u2
  rw [Real.dist_eq, abs_lt]
  have y0 := mv_nonneg y
  constructor <;> nlinarith
theorem continuous_normalizedMinimalVector [NeZero n] : Continuous (dd : G F n → ℝ) := by
  have : (dd : G F n → ℝ) = fun g => Real.exp (-tG g) * mv g := funext normalizedMinimalVector_eq
  rw [this]
  exact (Real.continuous_exp.comp continuous_logNormDet.neg).mul mv_cont
def eta (x : ℝ) : ℝ := max 0 (min 1 (x - 1))
theorem eta_cont : Continuous eta := continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
theorem eta_nonneg (x) : 0 ≤ eta x := le_max_left _ _
theorem eta_le (x) : eta x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem eta_one {x} (h : 2 ≤ x) : eta x = 1 := by
  rw [eta, min_eq_left (by linarith), max_eq_right zero_le_one]
theorem eta_zero {x} (h : x ≤ 1) : eta x = 0 := by
  rw [eta]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
def tr (k : ℕ) (φ : G F n → ℂ) (g : G F n) : ℂ := φ g * (eta (k * dd g) : ℂ)
theorem tr_cont [NeZero n] (k) {φ : G F n → ℂ} (h : Continuous φ) : Continuous (tr k φ) :=
  h.mul (Complex.continuous_ofReal.comp (eta_cont.comp (continuous_const.mul continuous_normalizedMinimalVector)))
theorem tr_rat (k) {φ : G F n → ℂ} (h : Au φ) (γ g) : tr k φ (rationalToAdelicGL₄ F _ γ * g) = tr k φ g := by
  simp only [tr, h.inv, dd_ratG_mul]
theorem tr_norm (k) (φ : G F n → ℂ) (g) : ‖tr k φ g‖ ≤ ‖φ g‖ := by
  rw [tr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (eta_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (eta_le _)
theorem tr_lim [NeZero n] (φ : G F n → ℂ) (g) : ∀ᶠ k : ℕ in atTop, tr k φ g = φ g := by
  have d0 := normalizedMinimalVector_pos g
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / dd g)
  filter_upwards [eventually_ge_atTop N] with k hk
  have : 2 ≤ (k : ℝ) * dd g := by
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ d0] at hN
    nlinarith
  simp [tr, eta_one this]
theorem tr_supp {k : ℕ} {φ : G F n → ℂ} {g} (h : tr k φ g ≠ 0) : 1 < k * dd g := by
  by_contra c
  exact h (by simp [tr, eta_zero (not_lt.1 c)])
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI χK finiteAdeleAddChar)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (xk xM xk_val_eq_xM xM_apply_eq_dite LeadingInclusionMatrix xk_map_zero)
variable {F : Type} [Field F] [NumberField F] {m : ℕ}
def dU (τ : Fin m → IdeleGroup₃ F) : GL (Fin m) (AdeleRingProduct F) := ⟨Matrix.diagonal fun i => ideleToAdele (τ i), Matrix.diagonal fun i => ideleToAdele (τ i)⁻¹,
  by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [← map_mul, mul_inv_cancel, map_one],
  by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [← map_mul, inv_mul_cancel, map_one]⟩
def dA (τ : Fin m → IdeleGroup₃ F) : G F m := LocalHarmonicAnalysis.FlathNumberField.tG (dU τ)
theorem toAdelicGL_diagonal (τ : Fin m → IdeleGroup₃ F) : jG (dA τ) = dU τ := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
theorem vG_dA_eq_diagonal (τ : Fin m → IdeleGroup₃ F) : adelicMatrixHom₂ (dA τ) = Matrix.diagonal fun i => ideleToAdele (τ i) := congrArg Units.val (toAdelicGL_diagonal τ)
def ys {i : ℕ} (l : i + 1 < m) (s : AdeleRingProduct F) : Fin (i + 1) → AdeleRingProduct F := Pi.single (Fin.last i) s
def rt {i : ℕ} (l : i + 1 < m) (τ : Fin m → IdeleGroup₃ F) : IdeleGroup₃ F := τ ⟨i, by omega⟩ * (τ ⟨i + 1, l⟩)⁻¹
theorem yk_mul_dA_comm {i : ℕ} (l : i + 1 < m) (τ : Fin m → IdeleGroup₃ F) (s : AdeleRingProduct F) :
    (yk l (ys l (ideleToAdele (rt l τ) * s))).1 * dA τ = dA τ * (yk l (ys l s)).1 := by
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext ?_)
  rw [map_mul, map_mul, toAdelicGL_diagonal, show jG (yk l (ys l (ideleToAdele (rt l τ) * s))).1 = xk l _ from jH_yk_eq_xk l _,
    show jG (yk l (ys l s)).1 = xk l _ from jH_yk_eq_xk l _]
  show xM l _ * Matrix.diagonal _ = Matrix.diagonal _ * xM l _
  refine Matrix.ext fun a b => ?_
  rw [mul_diagonal, diagonal_mul, xM_apply_eq_dite, xM_apply_eq_dite]
  by_cases e : a.val < i + 1 ∧ b.val = i + 1
  · rw [dif_pos e, dif_pos e]
    have hb : b = ⟨i + 1, l⟩ := Fin.ext e.2
    by_cases ea : a.val = i
    · have ha : a = ⟨i, by omega⟩ := Fin.ext ea
      have h1 : (⟨a.val, e.1⟩ : Fin (i + 1)) = Fin.last i := Fin.ext ea
      simp only [ys, h1, Pi.single_eq_same]
      rw [show τ a = τ ⟨i, by omega⟩ from congrArg τ ha, show τ b = τ ⟨i + 1, l⟩ from congrArg τ hb, rt, map_mul]
      have : ideleToAdele (τ ⟨i + 1, l⟩) * ideleToAdele (τ ⟨i + 1, l⟩)⁻¹ = (1 : AdeleRingProduct F) := by
        rw [← map_mul, mul_inv_cancel, map_one]
      linear_combination (ideleToAdele (τ ⟨i, by omega⟩) * s) * this
    · have h1 : (⟨a.val, e.1⟩ : Fin (i + 1)) ≠ Fin.last i := fun c => ea (by simpa using congrArg Fin.val c)
      simp [ys, Pi.single_eq_of_ne h1]
  · rw [dif_neg e, dif_neg e]
    by_cases c : a = b
    · subst c; simp [mul_comm]
    · simp [one_apply_ne c]
theorem superdiagonalSum_simpleRootElement {i : ℕ} (l : i + 1 < m) (s : AdeleRingProduct F) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA (yk l (ys l s)) = s := by
  rw [superdiagonalSum_columnUnipotent₂, ys, single_dotProduct]
  simp [SymplecticTransfer.eA]
theorem yk_ys_mem_VV {i : ℕ} (l : i + 1 < m) (s : AdeleRingProduct F) : yk l (ys l s) ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical m F 1 :=
  LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicColumnRadical_anti (by omega) (yk_mem_VV l _)
theorem whittakerCoefficient_diagonal_mul_simpleRootElement {χ : AddChar (AdeleRingProduct F) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {φ : G F m → ℂ} (hφ : IsMirabolicAutomorphic φ) {i : ℕ} (l : i + 1 < m) (τ : Fin m → IdeleGroup₃ F)
    (s : AdeleRingProduct F) (c : G F m) : PartialWhittakerCoefficient χ 1 φ (dA τ * ((yk l (ys l s)).1 * c)) = χ (ideleToAdele (rt l τ) * s) * PartialWhittakerCoefficient χ 1 φ (dA τ * c) := by
  rw [← mul_assoc, ← yk_mul_dA_comm, mul_assoc, W_V hχ hφ (yk_ys_mem_VV l _), superdiagonalSum_simpleRootElement]
theorem root_W {C : Set (ArchimedeanGL₃ F m)} (hC : IsCompact C) {i : ℕ} (l : i + 1 < m) (b : Bool) : ∃ κ ≥ (0 : ℝ), ∀ φ : G F m → ℂ, IsSmoothBoundedCuspidal φ →
    ∀ (j : ℕ) (B : ℝ), RightDerivativesBounded₂ j B φ → ∀ (τ : Fin m → IdeleGroup₃ F) (c : G F m), c.1 ∈ C →
      ‖PartialWhittakerCoefficient (χb F b) 1 φ (dA τ * c)‖ * ‖(ideleToAdele (rt l τ)).1‖ ^ j ≤ B * κ ^ j := by
  obtain ⟨K0, K00, hK0⟩ := exists_linearMap_norm_bound (Λl (F := F) l)
  have rc : Continuous (rI (K := F) (n := m)) := A1.isEmbedding_rI.continuous
  obtain ⟨C1, hC1⟩ := (hC.image rc.norm).bddAbove
  obtain ⟨C2, hC2⟩ := (hC.image (rc.comp continuous_inv).norm).bddAbove
  refine ⟨K0 * |C1| * |C2| / (2 * Real.pi), by positivity, fun φ hφ j B hB τ c hc => ?_⟩
  have hχ := ps_b (F := F) b
  obtain ⟨smψ, semψ⟩ := A1.sm_WK_and_sem_WK hχ hφ.cont hφ.sm hφ.bd 1
  set ψ := PartialWhittakerCoefficient (χb F b) 1 φ with eψ
  have hBψ := semψ j B hB
  set X : ArchimedeanCompletionProduct F := (ideleToAdele (rt l τ)).1 with eX
  set y₀ : ArchimedeanCompletionProduct F := cj X
  set y : Fin (i + 1) → ArchimedeanCompletionProduct F := Pi.single (Fin.last i) y₀ with ey
  set A := ψ (dA τ * c)
  set θ := trI (X * y₀)
  have hθ : ‖X‖ ^ 2 ≤ θ := norm_sq_le_archimedeanTrace X
  have θ0 : 0 ≤ θ := (sq_nonneg _).trans hθ
  set σ : ℝ := if b then 1 else -1
  set cc : ℂ := ((σ * (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I
  set v : ArchimedeanMatrixAlgebra₂ F m := rI c.1⁻¹ * Λl l y * rI c.1 with ev
  have key : ∀ t : ℝ, lc ψ (dA τ * c) (t • v + 1) = A * Complex.exp (cc * t) := fun t => by
    have r1 := rI_yk_smul l y t
    set ut : ArchimedeanGL₃ F m := (yk l fun a => ((t • y a : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F))).1.1 with eut
    have e1 : t • v + 1 = rI (c.1⁻¹ * ut * c.1) := by
      rw [map_mul, map_mul, r1, mul_add, add_mul, ev, mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul, inv_mul_cancel, map_one]
    have e2 : (fun a => ((t • y a : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F))) = ys l ((t • y₀ : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F)) := by
      funext a
      by_cases h : a = Fin.last i
      · subst h; simp [ys, ey]
      · simp [ys, ey, Pi.single_eq_of_ne h]
    have e3 : (yk l (ys l ((t • y₀ : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F)))).1 = (ut, 1) := by
      rw [← e2]; exact yk_archimedean_part l _
    have e4 : dA τ * c * (c.1⁻¹ * ut * c.1, (1 : GF F m)) = dA τ * ((yk l (ys l ((t • y₀ : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F)))).1 * c) := by
      rw [e3, mul_assoc]
      congr 1
      refine Prod.ext ?_ ?_
      · show c.1 * (c.1⁻¹ * ut * c.1) = ut * c.1
        group
      · show c.2 * 1 = 1 * c.2
        simp
    rw [e1, A1.localChart_matrixRealisation, e4, eψ, whittakerCoefficient_diagonal_mul_simpleRootElement hχ (pa_of_au hφ.toAu), mul_comm]
    congr 1
    have e5 : ideleToAdele (rt l τ) * ((t • y₀ : ArchimedeanCompletionProduct F), (0 : FiniteAdeles₄ F)) = (t • (X * y₀), 0) :=
      Prod.ext (by simp [eX, mul_smul_comm]) (by simp)
    rw [e5, chi_inf, archimedeanTrace_smul₂]
    congr 1; simp only [cc]; push_cast; ring
  have hy : ‖y‖ ≤ ‖X‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by
    by_cases h : a = Fin.last i
    · subst h; simp only [ey, Pi.single_eq_same]; exact (norm_archimedeanConj _).le
    · simp only [ey, Pi.single_eq_of_ne h, norm_zero]; exact norm_nonneg _
  have hv : ‖v‖ ≤ K0 * |C1| * |C2| * ‖X‖ := by
    have a1 : ‖rI c.1‖ ≤ |C1| := (hC1 ⟨c.1, hc, rfl⟩).trans (le_abs_self _)
    have a2 : ‖rI c.1⁻¹‖ ≤ |C2| := (hC2 ⟨c.1, hc, rfl⟩).trans (le_abs_self _)
    calc ‖v‖ ≤ ‖rI c.1⁻¹‖ * ‖Λl l y‖ * ‖rI c.1‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ |C2| * (K0 * ‖X‖) * |C1| := by
          gcongr
          exact (hK0 y).trans (by gcongr)
      _ = _ := by ring
  have d := A1.norm_aff A1.isOpen_range_rI (smψ (dA τ * c)) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 1 (x := 0)
    (by simpa using A1.one_mem_range_matrixRealisation) j
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, zero_smul, zero_add, key] at d
  replace d := d.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_one_smulRight_le _) j) (norm_nonneg _))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_cexp] at d
  have nc : ‖cc‖ = 2 * Real.pi * θ := by
    simp only [cc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have s1 : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
    rw [s1, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_nonneg θ0, one_mul]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul, norm_pow, nc] at d
  set κ₁ := K0 * |C1| * |C2|
  have k0 : 0 ≤ κ₁ := by positivity
  have d2 : (2 * Real.pi * θ) ^ j * ‖A‖ ≤ B * (κ₁ * ‖X‖) ^ j :=
    d.trans (mul_le_mul (hBψ j le_rfl (dA τ * c)) (pow_le_pow_left₀ (norm_nonneg _) hv j) (by positivity)
      ((norm_nonneg _).trans (hBψ j le_rfl (dA τ * c))))
  have B0 : 0 ≤ B := A1.RightDerivativesBounded.nn hBψ
  rcases eq_or_lt_of_le (norm_nonneg X) with hX | hX
  · rw [← hX]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using A1.RightDerivativesBounded.norm hBψ (dA τ * c)
    · rw [zero_pow hj.ne', mul_zero]; positivity
  · have p0 : 0 < (2 * Real.pi) ^ j * ‖X‖ ^ j := by positivity
    rw [← mul_le_mul_iff_of_pos_left p0]
    calc (2 * Real.pi) ^ j * ‖X‖ ^ j * (‖A‖ * ‖X‖ ^ j) = (2 * Real.pi * ‖X‖ ^ 2) ^ j * ‖A‖ := by ring
      _ ≤ (2 * Real.pi * θ) ^ j * ‖A‖ := by gcongr
      _ ≤ B * (κ₁ * ‖X‖) ^ j := d2
      _ = (2 * Real.pi) ^ j * ‖X‖ ^ j * (B * (κ₁ / (2 * Real.pi)) ^ j) := by
          rw [div_pow, mul_pow]; field_simp
theorem root_L {C : Set (GF F m)} (hC : IsCompact C) {i : ℕ} (l : i + 1 < m) (b : Bool) {U : Subgroup (GF F m)}
    (hU : IsOpen (U : Set (GF F m))) : ∃ L : ℕ, 0 < L ∧ ∀ φ : G F m → ℂ, Au φ → Fix U φ → ∀ (τ : Fin m → IdeleGroup₃ F) (c : G F m), c.2 ∈ C →
      PartialWhittakerCoefficient (χb F b) 1 φ (dA τ * c) ≠ 0 → (L : FiniteAdeles₄ F) * (ideleToAdele (rt l τ)).2 ∈ IntegralFiniteAdeles₃ F := by
  have cs : Continuous fun t : FiniteAdeles₄ F => (Pi.single (Fin.last i) t : Fin (i + 1) → FiniteAdeles₄ F) := by
    refine continuous_pi fun a => ?_
    by_cases h : a = Fin.last i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_eq_of_ne h] using continuous_const
  have cO : Continuous fun p : GF F m × FiniteAdeles₄ F => p.1⁻¹ * xk l (Pi.single (Fin.last i) p.2) * p.1 :=
    (continuous_fst.inv.mul ((continuous_columnUnipotent₄ l).comp (cs.comp continuous_snd))).mul continuous_fst
  have oO := hU.preimage cO
  have sub : C ×ˢ ({0} : Set (FiniteAdeles₄ F)) ⊆ (fun p : GF F m × FiniteAdeles₄ F => p.1⁻¹ * xk l (Pi.single (Fin.last i) p.2) * p.1) ⁻¹' (U : Set (GF F m)) := by
    rintro ⟨k, t⟩ ⟨-, ht⟩
    have : t = 0 := ht
    subst this
    simp only [mem_preimage, Pi.single_zero, xk_map_zero, mul_one, inv_mul_cancel]
    exact one_mem U
  obtain ⟨V1, V2, -, oV, hV1, hV2, hsub⟩ := generalized_tube_lemma hC isCompact_singleton oO sub
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small (K := F) (oV.mem_nhds (hV2 rfl))
  obtain ⟨N, N0, hN⟩ := RankinSelbergTheory.D.exists_level_annihilator_integers (K := F)
  refine ⟨N * M, Nat.mul_pos N0 M0, fun φ hφ hf τ c hc hne => ?_⟩
  have hχ := ps_b (F := F) b
  have hA := pa_of_au hφ
  set z := (ideleToAdele (rt l τ)).2
  have key : ∀ v ∈ IntegralFiniteAdeles₃ F, finiteAdeleAddChar (v * ((M : FiniteAdeles₄ F) * z)) = 1 := fun v hv => by
    have e0 := hsub (mk_mem_prod (hV1 hc) (hM v hv))
    simp only [mem_preimage] at e0
    set u := xk l (Pi.single (Fin.last i) ((M : FiniteAdeles₄ F) * v) : Fin (i + 1) → FiniteAdeles₄ F) with eu
    set s' : AdeleRingProduct F := ((0 : ArchimedeanCompletionProduct F), (M : FiniteAdeles₄ F) * v) with es
    have e2 : (fun a => ((0 : ArchimedeanCompletionProduct F), (Pi.single (Fin.last i) ((M : FiniteAdeles₄ F) * v) : Fin (i + 1) → FiniteAdeles₄ F) a)) = ys l s' := by
      funext a
      by_cases h : a = Fin.last i
      · subst h; simp [ys, es]
      · simp [ys, es, Pi.single_eq_of_ne h]
    have e3 : (yk l (ys l s')).1 = (1, u) := by rw [← e2]; exact yk_finite_part l _
    have e4 : dA τ * c * (1, c.2⁻¹ * u * c.2) = dA τ * ((yk l (ys l s')).1 * c) := by
      rw [e3, mul_assoc]
      congr 1
      refine Prod.ext ?_ ?_
      · show c.1 * 1 = 1 * c.1
        simp
      · show c.2 * (c.2⁻¹ * u * c.2) = u * c.2
        group
    have e5 := fix_W hf (χb F b) 1 _ e0 (dA τ * c)
    rw [e4, whittakerCoefficient_diagonal_mul_simpleRootElement hχ hA] at e5
    have e6 := (mul_eq_right₀ hne).1 e5
    have e7 : ideleToAdele (rt l τ) * s' = ((0 : ArchimedeanCompletionProduct F), z * ((M : FiniteAdeles₄ F) * v)) :=
      Prod.ext (by simp [es]) (by simp [es, z])
    rw [e7, additiveCharacter_finite_component] at e6
    have e8 : z * ((M : FiniteAdeles₄ F) * v) = v * ((M : FiniteAdeles₄ F) * z) := by ring
    split_ifs at e6 with hb
    · rw [← e8]; exact Circle.ext e6
    · have h2 : finiteAdeleAddChar (-(z * ((M : FiniteAdeles₄ F) * v))) = 1 := Circle.ext e6
      rw [AddChar.map_neg_eq_inv, inv_eq_one] at h2
      rw [← e8]; exact h2
  have := hN _ key
  rw [show ((N * M : ℕ) : FiniteAdeles₄ F) * z = (N : FiniteAdeles₄ F) * ((M : FiniteAdeles₄ F) * z) by push_cast; ring]
  exact this
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem idele_infinite_norm_lower_bound (F : Type) [Field F] [NumberField F] : ∃ δ > (0 : ℝ), ∀ (M : ℕ), 0 < M → ∀ (s : IdeleGroup₃ F) (y : ℝ), 0 < y → y ≤ 1 → y ≤ abI s →
    (M : FiniteAdeles₄ F) * (ideleToAdele s).2 ∈ IntegralFiniteAdeles₃ F → δ * y ≤ M * ‖(ideleToAdele s).1‖ := by
  obtain ⟨δ, δ0, hδ⟩ := normOneIdele_infinite_norm_lower_bound F
  refine ⟨δ, δ0, fun M M0 s y y0 y1 hs hl => ?_⟩
  have d1 : (1 : ℝ) ≤ dK F := by exact_mod_cast dK_pos
  have a0 := ideleNorm_pos₂ s
  set t := Real.log (abI s) / dK F with ht
  have e1 : Real.exp (dK F * t) = abI s := by
    rw [ht, mul_div_cancel₀ _ (by positivity), Real.exp_log a0]
  set s' : IdeleGroup₃ F := s * aI (-t)
  have s1 : s' ∈ I1 F := by
    show abI s' = 1
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, Real.exp_neg, e1, mul_inv_cancel₀ a0.ne']
  have ev : ideleToAdele s' = LocalHarmonicAnalysis.FlathNumberField.eA (-t) * ideleToAdele s := by
    simp only [s']; rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA, mul_comm]
  have f : (ideleToAdele s').2 = (ideleToAdele s).2 := by rw [ev, LocalHarmonicAnalysis.FlathNumberField.e_snd]
  have g : ‖(ideleToAdele s').1‖ = Real.exp (-t) * ‖(ideleToAdele s).1‖ := by rw [ev, LocalHarmonicAnalysis.FlathNumberField.e_norm]
  have := hδ M M0 s' s1 (f ▸ hl)
  rw [g] at this
  have ey : y ≤ Real.exp t := by
    rcases le_total 0 t with h | h
    · exact y1.trans (Real.one_le_exp h)
    · refine hs.trans ?_
      rw [← e1]
      exact Real.exp_le_exp.2 (by nlinarith)
  have E := Real.exp_pos t
  calc δ * y ≤ δ * Real.exp t := by gcongr
    _ ≤ (M * (Real.exp (-t) * ‖(ideleToAdele s).1‖)) * Real.exp t := by gcongr
    _ = M * ‖(ideleToAdele s).1‖ * (Real.exp (-t) * Real.exp t) := by ring
    _ = _ := by rw [← Real.exp_add]; simp
theorem minimalVector_iwasawa_lower_bound [NeZero n] {S : Set (G F n)} (hS : IsCompact S) : ∃ δ > (0 : ℝ), ∀ (u : G F n) (τ : Fin n → IdeleGroup₃ F) (k : G F n) (y : ℝ),
    SymplecticTransfer.UniT (jG u) → k ∈ S → 0 < y → y ≤ 1 → (∀ i, y ≤ abI (τ i)) → δ * y ≤ mv (u * dA τ * k) := by
  obtain ⟨c, M, c1, M0, hb⟩ := act_bd hS.inv
  obtain ⟨δ, δ0, hδ⟩ := idele_infinite_norm_lower_bound F
  have M1 : (0 : ℝ) < M := by exact_mod_cast M0
  refine ⟨δ / (M * c), by positivity, fun u τ k y hu hk y0 y1 hy => le_mv fun ξ h0 s hs hl => ?_⟩
  set x := act (rv ξ) (scA s * (u * dA τ * k))
  set v := act (rv ξ) (scA s)
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0, ξ i0 ≠ 0 ∧ ∀ i < i0, ξ i = 0 := by
    have hne : (Finset.univ.filter fun i => ξ i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      exact ⟨i, by simpa using hi⟩
    refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun i hi => ?_⟩
    by_contra c
    exact absurd (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩)) (not_le.2 hi)
  have v0 : ∀ i < i0, v i = 0 := fun i hi => by
    simp [v, act_scalarIdele, rv, hmin i hi]
  obtain ⟨b1, b2⟩ := hb k⁻¹ (inv_mem_inv.2 hk) x
  have hP : ∀ i j, j ≤ i → (adelicMatrixHom₂ u) i j = (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct F)) i j := hu
  have ew : act x k⁻¹ = v ᵥ* adelicMatrixHom₂ u ᵥ* Matrix.diagonal (fun i => ideleToAdele (τ i)) := by
    rw [show x = act v (u * dA τ * k) from act_mul _ _ _, ← act_mul, mul_inv_cancel_right, act, map_mul, vG_dA_eq_diagonal, vecMul_vecMul]
  have ei : act x k⁻¹ i0 = v i0 * ideleToAdele (τ i0) := by rw [ew, vecMul_diagonal, vecMul_unitriangular_apply_first hP v0]
  let w : Fˣ := Units.mk0 (ξ i0) hi0
  have es : v i0 = ideleToAdele (s * principalIdele₂ F w) := by
    rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; simp [v, act_scalarIdele, rv, w]
  set s' : IdeleGroup₃ F := s * principalIdele₂ F w * τ i0
  have s1 : abI s' = abI (τ i0) := by
    rw [ideleNorm_mul₃, ideleNorm_mul₃, ideleNorm_principal_eq_one, mul_one, show abI s = 1 from hs, one_mul]
  have e3 : act x k⁻¹ i0 = ideleToAdele s' := by rw [ei, es, ← map_mul]
  have lv := b2 1 hl i0
  rw [e3, one_mul] at lv
  have d1 := hδ M M0 s' y y0 y1 (s1 ▸ hy i0) lv
  have n1 : ‖(ideleToAdele s').1‖ ≤ ‖inf (act x k⁻¹)‖ := by
    rw [← e3]; exact norm_le_pi_norm (inf (act x k⁻¹)) i0
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc δ * y ≤ M * ‖(ideleToAdele s').1‖ := d1
    _ ≤ M * (c * ‖inf x‖) := mul_le_mul_of_nonneg_left (n1.trans b1) M1.le
    _ = _ := by ring
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem pow_mul_inv_pow_eq_one_of_pos {a : ℝ} (a0 : 0 < a) (k : ℕ) : a ^ k * a⁻¹ ^ k = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ a0.ne', one_pow]
theorem inv_min_one_absDet_pow_le (g : G F n) (S : ℕ) [NeZero n] : (min 1 (ad g) ^ S)⁻¹ ≤ MM g ^ S := by
  rw [← inv_pow]
  have a0 := ad_pos g
  refine pow_le_pow_left₀ (inv_nonneg.2 (le_min zero_le_one a0.le)) ?_ S
  rcases le_total 1 (ad g) with h | h
  · rw [min_eq_left h, inv_one]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [min_eq_right h]; exact (le_max_right _ _).trans (le_max_right _ _)
theorem MM_le_on_truncation_support (hn : 0 < n) : ∃ C > (0 : ℝ), ∀ (k : ℕ) (g : G F n), 1 < k * dd g →
    MM g ≤ (C * (1 + k) ^ n) * max (ad g) (ad g)⁻¹ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, C0, hC⟩ := trans (F := F) hn
  refine ⟨1 + C, by positivity, fun k g h => ?_⟩
  have d0 := normalizedMinimalVector_pos g
  have d0' := dd'_pos g
  have a0 := ad_pos g
  have A1 : 1 ≤ max (ad g) (ad g)⁻¹ := by
    rcases le_total 1 (ad g) with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ a0).2 h).trans (le_max_right _ _)
  have k1 : (dd g)⁻¹ < k := by rw [inv_lt_iff_one_lt_mul₀ d0]; linarith [mul_comm (k : ℝ) (dd g)]
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have p1 : (1 : ℝ) ≤ (1 + k) ^ n := one_le_pow₀ (by linarith)
  have p2 : (1 + (k : ℝ)) ≤ (1 + k) ^ n := by
    calc (1 + (k : ℝ)) = (1 + k) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hn
  have t := hC (iT g)
  have e : dd' (iT g) = dd g := by rw [dd', adelicInvTranspose_adelicInvTranspose]
  rw [e, show dd (iT g) = dd' g from rfl] at t
  have d1 : (dd' g)⁻¹ ≤ C * (1 + k) ^ n := by
    rw [inv_le_iff_one_le_mul₀ d0']
    have q : 1 ≤ (1 + (k : ℝ)) ^ (n - 1) * dd g ^ (n - 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have : 1 < k * dd g := h
      nlinarith
    have q2 : (1 + (k : ℝ)) ^ (n - 1) ≤ (1 + k) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    calc (1 : ℝ) ≤ (1 + (k : ℝ)) ^ (n - 1) * dd g ^ (n - 1) := q
      _ ≤ (1 + k) ^ n * (C * dd' g) := by
          gcongr
      _ = _ := by ring
  have E0 : (0 : ℝ) < (1 + k) ^ n := by positivity
  have big : ∀ x, x ≤ (1 + C) * (1 + k) ^ n → x ≤ ((1 + C) * (1 + k) ^ n) * max (ad g) (ad g)⁻¹ := fun x hx =>
    hx.trans (le_mul_of_one_le_right (by positivity) A1)
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ ?_)
  · exact big _ (by nlinarith)
  · exact big _ (by nlinarith)
  · exact big _ (by nlinarith)
  · exact (le_max_left _ _).trans (le_mul_of_one_le_left (by linarith [A1]) (by nlinarith))
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by linarith [A1]) (by nlinarith))
theorem fin5 (hn : 0 < n) (r : ℕ) : ∃ S R : ℕ, ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP}, IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP →
    ∀ {φ' : G F n → ℂ} {B : ℝ} {L : ℕ} (k : ℕ), Au φ' → HasModerateGrowth₃ r B φ' → 0 < L →
    ∫⁻ g in DP, ‖tr k φ' g‖ₑ ^ 2 * ENNReal.ofReal (wt L R (lr g) * min 1 (ad g) ^ S) ∂μ ≠ ∞ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C1, C10, hC1⟩ := MM_le_on_truncation_support (F := F) hn
  set e := n * AutomorphicRepresentationsGL.dK F with he
  have e1 : 1 ≤ e := Nat.mul_pos hn AutomorphicRepresentationsGL.dK_pos
  set r0 := e + 1
  set R := e * (2 * r + 2)
  set S := 2 * r + r0 + 1
  have h0 : nd F (Fin n) < r0 := by simp [nd, r0, he]
  have h1 : r0 ≤ R := by simp only [r0, R]; nlinarith
  refine ⟨S, R, fun {μ _ D DP} hD hP φ' B L k a' hG hL => ?_⟩
  set E : ℝ := C1 * (1 + k) ^ n
  have E0 : 0 ≤ E := by positivity
  set Z : ℝ := |B| ^ 2 * E ^ (2 * r) * ((k : ℝ) ^ r0 + (k : ℝ) ^ R)
  have Z0 : 0 ≤ Z := by positivity
  have bt : ∀ g, tr k φ' g ≠ 0 → ‖tr k φ' g‖ ^ 2 ≤ |B| ^ 2 * (E * max (ad g) (ad g)⁻¹) ^ (2 * r) := fun g h => by
    have m := hC1 k g (tr_supp h)
    have m0 := zero_le_MM g
    have q : ‖tr k φ' g‖ ≤ |B| * MM g ^ r := (tr_norm k φ' g).trans ((hG g).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg m0 _)))
    calc ‖tr k φ' g‖ ^ 2 ≤ (|B| * MM g ^ r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) q 2
      _ = |B| ^ 2 * MM g ^ (2 * r) := by rw [mul_pow, ← pow_mul, mul_comm r 2]
      _ ≤ _ := by gcongr
  have kd : ∀ g, tr k φ' g ≠ 0 → (dd g)⁻¹ ≤ k := fun g h => by
    have := tr_supp h
    rw [inv_le_iff_one_le_mul₀ (normalizedMinimalVector_pos g)]; linarith [mul_comm (k : ℝ) (dd g)]
  refine lintegral_mirabolic_domain_ne_top hn hD hP (f := fun g => ‖tr k φ' g‖ ^ 2 * min 1 (ad g) ^ S) (L := L) (r0 := r0) (r := R) (C := Z)
    ((((tr_cont k a'.cont).measurable.enorm.pow_const 2).mul (((wt_meas L _).mul
      ((measurable_const.min ad_cont.measurable).pow_const S))).ennreal_ofReal)) (fun δ a g => ?_) hL h0 h1
    (fun g => ?_) (fun γ g => ?_) (fun g => ?_) (fun g l => ?_) fun g l => ?_
  · simp only [lr_P hn δ a, ad_P δ a]
    obtain ⟨γ, -, rfl⟩ := a; rw [tr_rat k a']
  · have := ad_pos g; exact mul_nonneg (sq_nonneg _) (pow_nonneg (le_min zero_le_one this.le) _)
  · simp only [tr_rat k a', ad_G]
  · have w0 := wt_nonneg L R (lr g)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact le_of_eq (congrArg _ (by ring))
  · have a0 := ad_pos g
    have m0 := mv_pos g
    by_cases t : tr k φ' g = 0
    · simp only [t, norm_zero]
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this, zero_mul, zero_mul]; positivity
    · have A : max (ad g) (ad g)⁻¹ = (ad g)⁻¹ := max_eq_right (l.trans ((one_le_inv₀ a0).2 l))
      have b1 := bt g t
      rw [A] at b1
      rw [min_eq_right l]
      have mi : (mv g)⁻¹ ≤ k * (ad g)⁻¹ := by
        have d0 := normalizedMinimalVector_pos g
        calc (mv g)⁻¹ ≤ (dd g * ad g)⁻¹ := inv_anti₀ (by positivity) (normalizedMinimalVector_mul_absDet_le hn l)
          _ = (dd g)⁻¹ * (ad g)⁻¹ := mul_inv _ _
          _ ≤ _ := by gcongr; exact kd g t
      have i0 : 0 ≤ (ad g)⁻¹ := by positivity
      calc _ ≤ |B| ^ 2 * (E * (ad g)⁻¹) ^ (2 * r) * ad g ^ S * (k * (ad g)⁻¹) ^ r0 := by gcongr
        _ = |B| ^ 2 * E ^ (2 * r) * (k : ℝ) ^ r0 * ad g * ((ad g ^ (2 * r) * (ad g)⁻¹ ^ (2 * r)) * (ad g ^ r0 * (ad g)⁻¹ ^ r0)) := by
            simp only [S, pow_add, mul_pow, pow_one]; ring
        _ = |B| ^ 2 * E ^ (2 * r) * (k : ℝ) ^ r0 * ad g := by
            rw [pow_mul_inv_pow_eq_one_of_pos a0, pow_mul_inv_pow_eq_one_of_pos a0]; ring
        _ ≤ _ := by
            have : (0 : ℝ) ≤ (k : ℝ) ^ R := by positivity
            simp only [Z]; gcongr; linarith
  · have a0 := ad_pos g
    have m0 := mv_pos g
    have i1 : (ad g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ l
    by_cases t : tr k φ' g = 0
    · simp only [t, norm_zero]
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this, zero_mul, zero_mul]; positivity
    · have A : max (ad g) (ad g)⁻¹ = ad g := max_eq_left (i1.trans l)
      have b1 := bt g t
      rw [A] at b1
      rw [min_eq_left l, one_pow, mul_one]
      have mi : (mv g)⁻¹ ^ R ≤ (k : ℝ) ^ R * (ad g)⁻¹ ^ (2 * r + 2) := by
        have d0 := normalizedMinimalVector_pos g
        rw [show R = e * (2 * r + 2) from rfl, pow_mul, inv_pow, mv_pow, mul_inv, mul_pow, ← inv_pow, ← pow_mul, pow_mul (k : ℝ)]
        rw [← pow_mul]
        gcongr
        exact kd g t
      have i0 : 0 ≤ (ad g)⁻¹ := by positivity
      calc _ ≤ |B| ^ 2 * (E * ad g) ^ (2 * r) * ((k : ℝ) ^ R * (ad g)⁻¹ ^ (2 * r + 2)) := by gcongr
        _ = |B| ^ 2 * E ^ (2 * r) * (k : ℝ) ^ R * (ad g)⁻¹ ^ 2 * (ad g ^ (2 * r) * (ad g)⁻¹ ^ (2 * r)) := by
            rw [mul_pow, pow_add]; ring
        _ = |B| ^ 2 * E ^ (2 * r) * (k : ℝ) ^ R * (ad g)⁻¹ ^ 2 := by rw [pow_mul_inv_pow_eq_one_of_pos a0]; ring
        _ ≤ |B| ^ 2 * E ^ (2 * r) * (k : ℝ) ^ R * (ad g)⁻¹ := by
            gcongr
            calc (ad g)⁻¹ ^ 2 = (ad g)⁻¹ * (ad g)⁻¹ := sq _
              _ ≤ (ad g)⁻¹ * 1 := by gcongr
              _ = _ := mul_one _
        _ ≤ _ := by
            have : (0 : ℝ) ≤ (k : ℝ) ^ r0 := by positivity
            simp only [Z]; gcongr; linarith
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem chainK (hD : Decay) (l : n < m) (b : Bool) (hn : 0 < n) (r : ℕ) : ∃ y₀ : ℝ, ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP DN},
    IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP → IsRationalFundamentalDomain 0 μ DN → ∀ {φ : G F m → ℂ} {φ' : G F n → ℂ} {B : ℝ}, IsSmoothBoundedCuspidal φ → Au φ' → HasModerateGrowth₃ r B φ' →
    ∀ z : ℂ, y₀ ≤ 2 * z.re → ∀ k : ℕ,
      IntegrableOn (fun g => PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) * PartialWhittakerCoefficient (χb F !b) 1 (tr k φ') g * (ad g : ℂ) ^ z) DN μ ∧
      ∫ g in DP, PartialWhittakerCoefficient (χb F b) n φ (em l.le g) * tr k φ' g * (ad g : ℂ) ^ z ∂μ =
        ∫ g in DN, PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) * PartialWhittakerCoefficient (χb F !b) 1 (tr k φ') g * (ad g : ℂ) ^ z ∂μ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hM := fourierCoefficientMajorant_of_decay hD
  have h := ps_b (F := F) b
  obtain ⟨S, R', h3⟩ := fin5 (F := F) hn r
  obtain ⟨y₀, hy⟩ := fin2 (F := F) hn S
  refine ⟨y₀, fun {μ _ D DP DN} h1 hP hN φ φ' B hφ a' hG z zr k => ?_⟩
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨x₀, hx⟩ := unfoldingFirstStep_of_decay hD F n m l b μ D DP r hn hμ h1 hP
  obtain ⟨u1, u2, -⟩ := hx φ φ' B hφ a' hG
  have hA := mirabolicAutomorphic_whittaker_blockEmbedding h (pa_of_au hφ.toAu) hn l
  have zr' : y₀ ≤ 2 * z.re := zr
  obtain ⟨N, R, hR, H⟩ := hy _ zr'
  obtain ⟨L, L0, lev, hL⟩ := partialWhittakerCoefficient_weight_majorant hM l b hn hφ
  obtain ⟨C, C0, hC⟩ := hL (N + R')
  set A : G F n → ℂ := fun x => PartialWhittakerCoefficient (χb F b) n φ (em l.le x) with eA
  have pA : IsMirabolicRationalInvariant A := by rintro _ ⟨γ, a, rfl⟩ g; exact hA.2 γ a g
  have pφ : IsMirabolicRationalInvariant (tr k φ') := by rintro _ ⟨γ, -, rfl⟩ g; exact tr_rat k a' γ g
  set w₁ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal (wt L (-R') (lr g) * ad g ^ (2 * z.re) * (min 1 (ad g) ^ S)⁻¹)
  set w₂ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal (wt L R' (lr g) * min 1 (ad g) ^ S)
  have m1 : Measurable w₁ := (((wt_meas L _).mul (ad_cont.measurable.pow_const _)).mul
    ((measurable_const.min ad_cont.measurable).pow_const S).inv).ennreal_ofReal
  have m2 : Measurable w₂ := ((wt_meas L _).mul
    ((measurable_const.min ad_cont.measurable).pow_const S)).ennreal_ofReal
  obtain ⟨-, c2, c3⟩ := chain F n (χb F b) μ DP DN A (tr k φ') w₁ w₂ (fun g => (wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) hn
    h hμ hP hN hA.1 (tr_cont k a'.cont) pA pφ (.inl u2) m1 m2
    ((Complex.measurable_ofReal.comp (wt_meas _ _)).mul (cpow_meas z))
    (fun δ a g => by simp only [w₁, lr_P hn δ a, ad_P δ a])
    (fun δ a g => by simp only [w₂, lr_P hn δ a, ad_P δ a])
    (fun δ a g => by simp only [lr_P hn δ a, ad_P δ a])
    (fun δ a g => by simp only [w₁, lr_N hn δ a, ad_N δ a])
    (fun δ a g => by simp only [w₂, lr_N hn δ a, ad_N δ a])
    (fun δ a g => by simp only [lr_N hn δ a, ad_N δ a])
    (fun g => by
      have a0 := ad_pos g
      have s0 : 0 < min 1 (ad g) ^ S := pow_pos (lt_min one_pos a0) S
      have w := fun k => wt_nonneg L k (lr g)
      simp only [w₁, w₂]
      rw [← ENNReal.ofReal_mul (by have := w (-R'); positivity)]
      have e : wt L (-R') (lr g) * ad g ^ (2 * z.re) * (min 1 (ad g) ^ S)⁻¹ *
          (wt L R' (lr g) * min 1 (ad g) ^ S) = wt L 0 (lr g) * ad g ^ (2 * z.re) := by
        have : wt L (-R') (lr g) * wt L R' (lr g) = wt L 0 (lr g) := by rw [wt_mul]; simp
        calc _ = (wt L (-R') (lr g) * wt L R' (lr g)) * ad g ^ (2 * z.re) *
              ((min 1 (ad g) ^ S)⁻¹ * min 1 (ad g) ^ S) := by ring
          _ = _ := by rw [this, inv_mul_cancel₀ s0.ne']; ring
      rw [e, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos a0, Complex.norm_real, Real.norm_of_nonneg (w 0), mul_pow,
        sq (wt L 0 (lr g)), wt_mul, ← Real.rpow_natCast, ← Real.rpow_mul a0.le]
      refine le_of_eq ?_
      congr 2
      all_goals first | rfl | (push_cast; ring) | norm_num)
    (H h1 hP (C := C ^ 2) ((hA.1.measurable.enorm.pow_const 2).mul m1) (fun δ a g => by
      simp only [Pi.mul_apply, w₁, lr_P hn δ a, ad_P δ a, pA δ a]) L0 (sq_nonneg _) fun g => by
      have a0 := ad_pos g
      have s0 := small2_nonneg hn g
      have s1 : small2 g ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have w := fun k => wt_nonneg L k (lr g)
      have t2 := inv_min_one_absDet_pow_le g S
      have mm := zero_le_MM g
      have si : 0 ≤ (min 1 (ad g) ^ S)⁻¹ := (inv_pos.2 (pow_pos (lt_min one_pos a0) S)).le
      simp only [Pi.mul_apply, w₁]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ (C * small2 g ^ (N + R') * wt L (N + R' : ℕ) (lr g)) ^ 2 *
            (wt L (-R') (lr g) * ad g ^ (2 * z.re) * (min 1 (ad g) ^ S)⁻¹) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC g) 2) (by have := w (-R'); positivity)
        _ = C ^ 2 * (small2 g ^ ((N + R') * 2) * (min 1 (ad g) ^ S)⁻¹ * ad g ^ (2 * z.re)) *
            (wt L (N + R' : ℕ) (lr g) * wt L (N + R' : ℕ) (lr g) * wt L (-R') (lr g)) := by ring
        _ ≤ C ^ 2 * (small2 g ^ N * MM g ^ S * ad g ^ (2 * z.re)) * wt L R (lr g) := by
            rw [wt_mul, wt_mul]
            have : (R : ℝ) ≤ N := by exact_mod_cast hR
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
              (pow_le_pow_of_le_one s0 s1 (by omega)) t2 si
              (by positivity)) (by positivity)) (sq_nonneg _)) (wt_mono ?_ _) (w _) (by positivity)
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) R']
        _ = _ := rfl)
    (h3 h1 hP k a' hG L0)
  have w1 : ∀ g : G F n, Lev L (lr g) → (wt L 0 (lr g) : ℂ) = 1 := fun g e => by simp [wt, e]
  have e1 : ∀ g : G F n, A g * tr k φ' g * ((wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) = A g * tr k φ' g * (ad g : ℂ) ^ z := fun g => by
    by_cases e : A g = 0
    · simp [e]
    · rw [w1 g (lev g e), one_mul]
  have e2 : ∀ g : G F n, PartialWhittakerCoefficient (χb F b) 1 A g * PartialWhittakerCoefficient (χb F b)⁻¹ 1 (tr k φ') g * ((wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) =
      PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) * PartialWhittakerCoefficient (χb F !b) 1 (tr k φ') g * (ad g : ℂ) ^ z := fun g => by
    rw [χb_not, ← u1]
    by_cases e : Lev L (lr g)
    · rw [w1 g e, one_mul]
    · have : PartialWhittakerCoefficient (χb F b) 1 A g = 0 := by
        rw [PartialWhittakerCoefficient]
        refine (integral_congr_ae (.of_forall fun u => ?_)).trans (integral_zero _ _)
        have : A (u.1.1 * g) = 0 := of_not_not fun k => e (apply_VV_mul_of_nInv (lr_N hn) u g ▸ lev _ k)
        simp only [this, zero_mul]
      simp [this]
  simp only [e1, e2] at c2 c3
  exact ⟨c2, c3⟩
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
def mm (g : G F n) : ℝ := min 1 (min (dd g) (dd' g))
theorem auxGroupFunction_pos [NeZero n] (g : G F n) : 0 < mm g := lt_min one_pos (lt_min (normalizedMinimalVector_pos g) (dd'_pos g))
theorem MM_le_of_ad_le_one [NeZero n] {g : G F n} (h : ad g ≤ 1) : MM g ≤ (mm g)⁻¹ * (ad g)⁻¹ := by
  have a0 := ad_pos g
  have m0 := auxGroupFunction_pos g
  have i1 : 1 ≤ (ad g)⁻¹ := (one_le_inv₀ a0).2 h
  have m1 : 1 ≤ (mm g)⁻¹ := (one_le_inv₀ m0).2 (min_le_left _ _)
  have d1 : (dd g)⁻¹ ≤ (mm g)⁻¹ := inv_anti₀ m0 ((min_le_right _ _).trans (min_le_left _ _))
  have d2 : (dd' g)⁻¹ ≤ (mm g)⁻¹ := inv_anti₀ m0 ((min_le_right _ _).trans (min_le_right _ _))
  have p : (mm g)⁻¹ ≤ (mm g)⁻¹ * (ad g)⁻¹ := le_mul_of_one_le_right (by linarith) i1
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ ?_)
  · linarith
  · linarith
  · linarith
  · nlinarith
  · exact le_mul_of_one_le_left (by linarith) m1
theorem MM_le_of_one_le_ad [NeZero n] {g : G F n} (h : 1 ≤ ad g) : MM g ≤ (mm g)⁻¹ * ad g := by
  have a0 := ad_pos g
  have m0 := auxGroupFunction_pos g
  have i1 : (ad g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  have m1 : 1 ≤ (mm g)⁻¹ := (one_le_inv₀ m0).2 (min_le_left _ _)
  have d1 : (dd g)⁻¹ ≤ (mm g)⁻¹ := inv_anti₀ m0 ((min_le_right _ _).trans (min_le_left _ _))
  have d2 : (dd' g)⁻¹ ≤ (mm g)⁻¹ := inv_anti₀ m0 ((min_le_right _ _).trans (min_le_right _ _))
  have p : (mm g)⁻¹ ≤ (mm g)⁻¹ * ad g := le_mul_of_one_le_right (by linarith) h
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ ?_)
  · linarith
  · linarith
  · linarith
  · exact le_mul_of_one_le_left a0.le m1
  · nlinarith
theorem fin6 (hn : 0 < n) (r : ℕ) {σ : ℝ} (hσ : ((r + (n * AutomorphicRepresentationsGL.dK F + 1) + 1 : ℕ) : ℝ) ≤ σ) : ∃ N R : ℕ, ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP},
    IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP → ∀ {X : G F n → ℝ≥0∞} {L : ℕ} {C : ℝ}, Measurable X → IsMirabolicRationalInvariant X → 0 < L → 0 ≤ C →
    (∀ g, X g ≤ ENNReal.ofReal (C * (mm g ^ N * MM g ^ r * ad g ^ σ) * wt L R (lr g))) → ∫⁻ g in DP, X g ∂μ ≠ ∞ := by
  have : NeZero n := ⟨hn.ne'⟩
  set e := n * AutomorphicRepresentationsGL.dK F with he
  have e1 : 1 ≤ e := Nat.mul_pos hn AutomorphicRepresentationsGL.dK_pos
  set r0 := e + 1
  have σ0 : 0 ≤ σ := (Nat.cast_nonneg _).trans hσ
  set t₁ := ⌈σ⌉₊
  set ρ := r + t₁ + 2
  set R := e * ρ
  have h0 : nd F (Fin n) < r0 := by simp [nd, r0, he]
  have h1 : r0 ≤ R := by simp only [r0, R, ρ]; nlinarith
  refine ⟨r + r0 + R, R, fun {μ _ D DP} hD hP X L C hm hX hL hC hb => ?_⟩
  refine lintegral_mirabolic_domain_ne_top hn hD hP hm hX (f := fun g => C * (mm g ^ (r + r0 + R) * MM g ^ r * ad g ^ σ)) (C := C) hL h0 h1 (fun g => ?_) (fun γ g => ?_) hb
    (fun g l => ?_) fun g l => ?_
  · have := auxGroupFunction_pos g; have := zero_le_MM g; have := ad_pos g; positivity
  · simp only [mm, MM, ad_G, dd_ratG_mul, dd'_rat]
  · have a0 := ad_pos g
    have m0 := auxGroupFunction_pos g
    have m1 : mm g ≤ 1 := min_le_left _ _
    have d0 := normalizedMinimalVector_pos g
    have mi : (mv g)⁻¹ ≤ (mm g)⁻¹ * (ad g)⁻¹ := by
      calc (mv g)⁻¹ ≤ (dd g * ad g)⁻¹ := inv_anti₀ (by positivity) (normalizedMinimalVector_mul_absDet_le hn l)
        _ = (dd g)⁻¹ * (ad g)⁻¹ := mul_inv _ _
        _ ≤ _ := by
            have : (dd g)⁻¹ ≤ (mm g)⁻¹ := inv_anti₀ m0 ((min_le_right _ _).trans (min_le_left _ _))
            gcongr
    have aσ : ad g ^ σ ≤ ad g ^ (r + r0 + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge a0 l (by exact_mod_cast hσ)
    have i0 : 0 ≤ (mm g)⁻¹ * (ad g)⁻¹ := by positivity
    have mq := zero_le_MM g
    have mv0 := mv_pos g
    calc _ ≤ C * (mm g ^ (r + r0 + R) * ((mm g)⁻¹ * (ad g)⁻¹) ^ r * ad g ^ (r + r0 + 1)) * ((mm g)⁻¹ * (ad g)⁻¹) ^ r0 := by
          have := MM_le_of_ad_le_one l
          gcongr
      _ = C * (ad g * mm g ^ R * ((mm g ^ r * (mm g)⁻¹ ^ r) * (mm g ^ r0 * (mm g)⁻¹ ^ r0) *
            ((ad g ^ r * (ad g)⁻¹ ^ r) * (ad g ^ r0 * (ad g)⁻¹ ^ r0)))) := by
          simp only [mul_pow, pow_add, pow_one]; ring
      _ = C * (ad g * mm g ^ R) := by simp only [pow_mul_inv_pow_eq_one_of_pos m0, pow_mul_inv_pow_eq_one_of_pos a0]; ring
      _ ≤ C * (ad g * 1) := by
          gcongr
          exact pow_le_one₀ m0.le m1
      _ = _ := by ring
  · have a0 := ad_pos g
    have m0 := auxGroupFunction_pos g
    have m1 : mm g ≤ 1 := min_le_left _ _
    have d0 := normalizedMinimalVector_pos g
    have mi : (mv g)⁻¹ ^ R ≤ (mm g)⁻¹ ^ R * (ad g)⁻¹ ^ ρ := by
      rw [show R = e * ρ from rfl, pow_mul, inv_pow, mv_pow, mul_inv, mul_pow, ← inv_pow, ← pow_mul, pow_mul (mm g)⁻¹]
      rw [← pow_mul]
      have : (dd g)⁻¹ ≤ (mm g)⁻¹ := inv_anti₀ m0 ((min_le_right _ _).trans (min_le_left _ _))
      gcongr
    have aσ : ad g ^ σ ≤ ad g ^ t₁ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le l (Nat.le_ceil σ)
    have i0 : 0 ≤ (ad g)⁻¹ := by positivity
    have mq := zero_le_MM g
    have mv0 := mv_pos g
    have i1 : (ad g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ l
    calc _ ≤ C * (mm g ^ (r + r0 + R) * ((mm g)⁻¹ * ad g) ^ r * ad g ^ t₁) * ((mm g)⁻¹ ^ R * (ad g)⁻¹ ^ ρ) := by
          have := MM_le_of_one_le_ad l
          gcongr
      _ = C * (mm g ^ r0 * (ad g)⁻¹ ^ 2 * ((mm g ^ r * (mm g)⁻¹ ^ r) * (mm g ^ R * (mm g)⁻¹ ^ R) *
            ((ad g ^ r * (ad g)⁻¹ ^ r) * (ad g ^ t₁ * (ad g)⁻¹ ^ t₁)))) := by
          simp only [ρ, mul_pow, pow_add]; ring
      _ = C * (mm g ^ r0 * (ad g)⁻¹ ^ 2) := by simp only [pow_mul_inv_pow_eq_one_of_pos m0, pow_mul_inv_pow_eq_one_of_pos a0]; ring
      _ ≤ C * (1 * (ad g)⁻¹) := by
          have := pow_le_one₀ (n := r0) m0.le m1
          have : (ad g)⁻¹ ^ 2 ≤ (ad g)⁻¹ := by nlinarith
          gcongr
      _ = _ := by ring
end RankinSelbergTheory.UnfoldingMajorant
end
end
