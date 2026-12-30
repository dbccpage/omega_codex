import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.OperatorNormFromPowers

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (E E_pos)
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC

namespace CowlingHaagerupHowe
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def L2 [IsFiniteMeasure (mu0 k n)] : AdelicBoundedContinuous k n →ₗ[ℂ] Lp ℂ 2 (mu0 k n) := (BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ).toLinearMap

theorem inner_L2 [IsFiniteMeasure (mu0 k n)] (v w : AdelicBoundedContinuous k n) : ⟪L2 w, L2 v⟫_ℂ = ip v w := BoundedContinuousFunction.inner_toLp _ w v

theorem norm_L2 [IsFiniteMeasure (mu0 k n)] (w : AdelicBoundedContinuous k n) : ‖L2 w‖ = nm w := by
  have h := inner_L2 w w
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ip w w = ((∫ g, ‖w g‖ ^ 2 ∂mu0 k n : ℝ) : ℂ) := by
    unfold ip
    rw [← integral_complex_ofReal]
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  have h3 : ‖L2 w‖ ^ 2 = ∫ g, ‖w g‖ ^ 2 ∂mu0 k n := by
    have := h.trans h2
    exact_mod_cast (show ((‖L2 w‖ : ℝ) : ℂ) ^ 2 = _ from this)
  rw [nm, ← h3, Real.sqrt_sq (norm_nonneg _)]

variable (P : AdelicFactorPlace k ℂ) {ν : Measure (GL (Fin n) ℂ)}

theorem jc : Continuous (P.j : GL (Fin n) ℂ → G k n) := (poincare_parseval_aux_one k ℂ P n).cont.1

def ConvolutionEndomorphism (hν : IsBiInvariantHaarMeasure ν) {c : GL (Fin n) ℂ → ℂ} (hc : IsContinuousCompactSupport₅ c) : Module.End ℂ (AdelicBoundedContinuous k n) where
  toFun := cb (cci hν hc) (jc P).measurable
  map_add' v w := by
    ext g
    simp only [BoundedContinuousFunction.add_apply, cb_apply_eq_integral, mul_add]
    exact integral_add (itg (cci hν hc) (jc P).measurable v g) (itg (cci hν hc) (jc P).measurable w g)
  map_smul' e v := by
    ext g
    simp only [BoundedContinuousFunction.smul_apply, cb_apply_eq_integral, RingHom.id_apply, smul_eq_mul, ← integral_const_mul, mul_left_comm e]

def Rx (x : G k n) : Module.End ℂ (AdelicBoundedContinuous k n) := (RightTranslationOperator₂ x).toLinearMap

theorem coe_rightTranslate (x : G k n) (v : AdelicBoundedContinuous k n) : ⇑(Rx x v) = fun g => v (g * x) := rfl

theorem rightTranslate_one (v : AdelicBoundedContinuous k n) : Rx (P.j 1) v = v := by
  ext g
  simp only [coe_rightTranslate, map_one, mul_one]

def Bd (Θ : GL (Fin n) ℂ → ℝ) (ψ v : AdelicBoundedContinuous k n) (A : ℝ) : Prop := 0 ≤ A ∧ ∀ h, ‖ip (fun g => v (g * P.j h)) ψ‖ ≤ A * Θ h

theorem star [IsFiniteMeasure (mu0 k n)] (hν : IsBiInvariantHaarMeasure ν) {Θ : GL (Fin n) ℂ → ℝ} (h0 : ∀ x, 0 ≤ Θ x)
    (hΘ : ∀ Ω, IsCompact Ω → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ∫⁻ z in Ω, ENNReal.ofReal (Θ (x * z * y)) ∂ν ≤ ENNReal.ofReal (C * (Θ x * Θ y)))
    {c : GL (Fin n) ℂ → ℂ} (hc : IsContinuousCompactSupport₅ c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ v A y, Bd P Θ ψ v A → Bd P Θ ψ (ConvolutionEndomorphism P hν hc (Rx (P.j y) v)) (C * Θ y * A) := by
  obtain ⟨C, C0, hC⟩ := hΘ _ hc.2
  obtain ⟨B, hB⟩ := hc.1.bounded_above_of_compact_support hc.2
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  have := sf hν
  refine ⟨B * C, by positivity, fun ψ v A y ⟨A0, hA⟩ => ⟨by have := h0 y; positivity, fun h => ?_⟩⟩
  have hm : Measurable fun z : GL (Fin n) ℂ => (P.j (h * z * y) : G k n) := ((jc P).comp (by fun_prop)).measurable
  have e : (fun g => ConvolutionEndomorphism P hν hc (Rx (P.j y) v) (g * P.j h)) = cb (cci hν hc) hm v := by
    funext g
    show ∫ x, c x * v (g * P.j h * P.j x * P.j y) ∂ν = ∫ x, c x * v (g * P.j (h * x * y)) ∂ν
    simp only [map_mul, mul_assoc]
  rw [e, ip_cb_left_eq_integral]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by have := h0 y; have := h0 h; positivity) ?_)
  rw [← setLIntegral_eq_of_support_subset (s := tsupport c) fun z hz => subset_tsupport c fun hz' => hz (by simp [hz'])]
  calc _ ≤ ∫⁻ z in tsupport c, ENNReal.ofReal (B * A) * ENNReal.ofReal (Θ (h * z * y)) ∂ν := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_mul (by positivity), norm_mul, mul_assoc B]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul (hB z) (hA _) (norm_nonneg _) B0)
    _ ≤ ENNReal.ofReal (B * A) * ENNReal.ofReal (C * (Θ h * Θ y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (hC h y) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

def W (hs : St_space) (f : Form k) : Submodule ℂ (AdelicBoundedContinuous k f.n) where
  carrier := {w | V f w}
  zero_mem' := .inl rfl
  add_mem' {v w} hv hw := by simpa using (hs k f).1 1 v w hv hw
  smul_mem' c v hv := by
    have := (hs k f).1 c v 0 hv (.inl rfl)
    rwa [add_zero] at this

theorem ip_zero_left₂ (w : G k n → ℂ) : ip 0 w = 0 := by simp [ip]
theorem ip_zero_right₂ (w : G k n → ℂ) : ip w 0 = 0 := by simp [ip]

theorem ext (hs : St_space) (f : Form k) {T T' : Module.End ℂ (AdelicBoundedContinuous k f.n)} (h : ∀ v : AdelicBoundedContinuous k f.n, WhittakerRays.InCuspidalClass f v → (⇑(T v) ≠ 0 → WhittakerRays.InCuspidalClass f (T v)) ∧
    ∀ w : AdelicBoundedContinuous k f.n, WhittakerRays.InCuspidalClass f w → ip (T v) w = ip v (T' w)) : ∀ v ∈ W hs f, T v ∈ W hs f ∧ ∀ w ∈ W hs f, ip (T v) w = ip v (T' w) := by
  rintro v (hv | hv)
  · obtain rfl : v = 0 := DFunLike.coe_injective hv
    rw [map_zero]
    exact ⟨zero_mem _, fun w _ => (ip_zero_left₂ _).trans (ip_zero_left₂ _).symm⟩
  refine ⟨or_iff_not_imp_left.2 (h v hv).1, ?_⟩
  rintro w (hw | hw)
  · obtain rfl : w = 0 := DFunLike.coe_injective hw
    rw [map_zero]
    exact (ip_zero_right₂ _).trans (ip_zero_right₂ _).symm
  exact (h v hv).2 w hw

theorem rightTranslate_mem_and_ip_adjoint (hs : St_space) (f : Form k) (x : G k f.n) : ∀ v ∈ W hs f, Rx x v ∈ W hs f ∧ ∀ w ∈ W hs f, ip (Rx x v) w = ip v (Rx x⁻¹ w) :=
  ext hs f fun v hv => ⟨fun _ => s_ClassAdmissibility_St_clX k f v x hv, fun w hw => (s_ClassAdmissibility_St_ipT k f v w hv hw).2.1 x⟩

theorem Rc_W (hs : St_space) (f : Form k) (hP : P.Inf) {ν : Measure (GL (Fin f.n) ℂ)} (hν : IsBiInvariantHaarMeasure ν) {c : GL (Fin f.n) ℂ → ℂ} (hc : IsContinuousCompactSupport₅ c) :
    ∀ v ∈ W hs f, ConvolutionEndomorphism P hν hc v ∈ W hs f ∧ ∀ w ∈ W hs f, ip (ConvolutionEndomorphism P hν hc v) w = ip v (ConvolutionEndomorphism P hν (cc_star hc) w) :=
  ext hs f fun v hv => have h := (s_GlobalArchimedeanVectors_St_cjC k ℂ P f.n ν c hP hν hc).2 f.pos f.φ f.cusp v hv
    ⟨h.1, fun w hw => h.2 w hw⟩

theorem main (hs : St_space) (hd : Dense) (f : Form k) (hP : P.Inf) {ν : Measure (GL (Fin f.n) ℂ)} (hν : IsBiInvariantHaarMeasure ν) {Θ : GL (Fin f.n) ℂ → ℝ} (h0 : ∀ x, 0 ≤ Θ x)
    (hΘ : ∀ Ω, IsCompact Ω → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ∫⁻ z in Ω, ENNReal.ofReal (Θ (x * z * y)) ∂ν ≤ ENNReal.ofReal (C * (Θ x * Θ y)))
    {a b : GL (Fin f.n) ℂ → ℂ} (ha : IsContinuousCompactSupport₅ a) (hb : IsContinuousCompactSupport₅ b) {ψ : AdelicBoundedContinuous k f.n} (hψ : WhittakerRays.InCuspidalClass f ψ) {A : ℝ} (hA : Bd P Θ ψ ψ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : AdelicBoundedContinuous k f.n) g (e : ℝ), V f w → 0 < e → Θ g ≤ e → Θ g⁻¹ ≤ e → nm (ConvolutionEndomorphism P hν hb (Rx (P.j g) (ConvolutionEndomorphism P hν ha w))) ≤ C * e * nm w := by
  have := (slice_measure_integration k f.n f.pos).1
  have api := poincare_parseval_aux_one k ℂ P f.n
  obtain ⟨C₁, p₁, h₁⟩ := star P hν h0 hΘ ha
  obtain ⟨C₂, p₂, h₂⟩ := star P hν h0 hΘ hb
  obtain ⟨C₃, p₃, h₃⟩ := star P hν h0 hΘ (cc_star hb)
  obtain ⟨C₄, p₄, h₄⟩ := star P hν h0 hΘ (cc_star ha)
  have t1 := h0 1
  set K := C₄ * (C₃ * Θ 1) * C₂ * (C₁ * Θ 1) with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨K + 1, by positivity, fun w g e hw he g1 g2 => ?_⟩
  have ψW : ψ ∈ W hs f := .inr hψ
  set T : Module.End ℂ (AdelicBoundedContinuous k f.n) := ConvolutionEndomorphism P hν hb * Rx (P.j g) * ConvolutionEndomorphism P hν ha with hT
  set T' : Module.End ℂ (AdelicBoundedContinuous k f.n) := ConvolutionEndomorphism P hν (cc_star ha) * Rx (P.j g⁻¹) * ConvolutionEndomorphism P hν (cc_star hb) with hT'
  have s1 : ∀ ψ v A y, Bd P Θ ψ v A → Bd P Θ ψ ((T' * T) (Rx (P.j y) v)) (C₄ * Θ g⁻¹ * (C₃ * Θ 1 * (C₂ * Θ g * (C₁ * Θ y * A)))) := fun ψ v A y h => by
    have := h₄ _ _ _ g⁻¹ (h₃ _ _ _ 1 (h₂ _ _ _ g (h₁ _ _ _ y h)))
    rwa [rightTranslate_one] at this
  have s2 : ∀ ψ v A, Bd P Θ ψ v A → Bd P Θ ψ ((T' * T) v) (A * ((K + 1) * e) ^ 2) := fun ψ v A h => by
    have h' := s1 ψ v A 1 h
    have A0 := h.1
    rw [rightTranslate_one] at h'
    refine ⟨by positivity, fun x => (h'.2 x).trans (mul_le_mul_of_nonneg_right ?_ (h0 x))⟩
    calc _ = A * (K * (Θ g⁻¹ * Θ g)) := by rw [hK]; ring
      _ ≤ A * ((K + 1) ^ 2 * (e * e)) := mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) (mul_le_mul g2 g1 (h0 _) he.le) (mul_nonneg (h0 _) (h0 _)) (by positivity)) A0
      _ = _ := by ring
  have s3 : ∀ ψ (r : ℕ) v A, Bd P Θ ψ v A → Bd P Θ ψ (((T' * T) ^ r) v) (A * (((K + 1) * e) ^ 2) ^ r) := fun ψ r v A h => by
    induction r with
    | zero => simpa using h
    | succ r ih => rw [pow_succ', pow_succ _ r, ← mul_assoc A]; exact s2 _ _ _ ih
  have TW : ∀ v ∈ W hs f, T v ∈ W hs f := fun v hv => (Rc_W P hs f hP hν hb _ (rightTranslate_mem_and_ip_adjoint hs f _ _ (Rc_W P hs f hP hν ha v hv).1).1).1
  have T'W : ∀ v ∈ W hs f, T' v ∈ W hs f := fun v hv => (Rc_W P hs f hP hν (cc_star ha) _ (rightTranslate_mem_and_ip_adjoint hs f _ _ (Rc_W P hs f hP hν (cc_star hb) v hv).1).1).1
  rw [← norm_L2, ← norm_L2]
  refine Power.adj (W := W hs f) (T := T) (T' := T') (D := Set.range fun x => Rx x ψ) TW T'W (fun v hv w hw => ?_) (by positivity) ?_ ?_ hw fun δ hδ => ?_
  · have a1 := Rc_W P hs f hP hν ha v hv
    have a2 := rightTranslate_mem_and_ip_adjoint hs f (P.j g) _ a1.1
    have b1 := (Rc_W P hs f hP hν (cc_star hb) w hw).1
    rw [inner_L2, inner_L2, hT, hT', map_inv]
    exact ((Rc_W P hs f hP hν hb _ a2.1).2 w hw).trans ((a2.2 _ b1).trans (a1.2 _ (rightTranslate_mem_and_ip_adjoint hs f _ _ b1).1))
  · rintro _ ⟨x, rfl⟩
    exact (rightTranslate_mem_and_ip_adjoint hs f x ψ ψW).1
  · rintro _ ⟨x, rfl⟩
    have oW := (rightTranslate_mem_and_ip_adjoint hs f (P.off x) ψ ψW).1
    have com : ∀ h, P.j h * P.off x = P.off x * P.j h := fun h => (api.commuteOfProjEqOne _ h (api.off.2.1 x)).symm
    have e1 : Rx x ψ = Rx (P.j (P.π x)) (Rx (P.off x) ψ) := by
      ext g
      simp only [coe_rightTranslate]
      rw [mul_assoc, com, api.off.2.2.2.2]
    have hA' : Bd P Θ (Rx (P.off x) ψ) (Rx (P.off x) ψ) A := ⟨hA.1, fun h => by
      have := (rightTranslate_mem_and_ip_adjoint hs f (P.off x) _ (rightTranslate_mem_and_ip_adjoint hs f (P.j h) ψ ψW).1).2 _ oW
      simp only [coe_rightTranslate, mul_assoc, inv_mul_cancel, mul_one] at this
      simp only [coe_rightTranslate, mul_assoc, com]
      rw [this]
      exact hA.2 h⟩
    obtain ⟨B, hB⟩ : ∃ B, Bd P Θ (Rx (P.off x) ψ) ((T' * T) (Rx x ψ)) B := ⟨_, e1 ▸ s1 _ _ _ (P.π x) hA'⟩
    refine ⟨B * Θ (P.π x)⁻¹ / ((K + 1) * e) ^ 2, fun r hr => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h5 := (s3 _ r _ _ hB).2 (P.π x)⁻¹
    have h6 := (rightTranslate_mem_and_ip_adjoint hs f (P.j (P.π x)⁻¹) _ (Power.power_mem_aux (S := T' * T) (fun v hv => T'W _ (TW v hv)) (r + 1) _ (rightTranslate_mem_and_ip_adjoint hs f x ψ ψW).1)).2 _ oW
    rw [← map_inv P.j, inv_inv, ← e1] at h6
    show ‖⟪L2 (Rx x ψ), L2 (((T' * T) ^ (r + 1)) (Rx x ψ))⟫_ℂ‖ ≤ _
    rw [inner_L2, ← h6, pow_succ (T' * T)]
    refine h5.trans_eq ?_
    rw [pow_succ _ r]
    field_simp
  · obtain ⟨v, hv, hδ⟩ := hd k f ψ w hψ hw δ hδ
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Submodule.span ℂ (Set.range fun x => Rx x ψ), ⇑u = v := by
      clear hδ
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨x, rfl⟩ := hv; exact ⟨Rx x ψ, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, rfl⟩
      | add u v _ _ hu hv => obtain ⟨u, hu, rfl⟩ := hu; obtain ⟨v, hv, rfl⟩ := hv; exact ⟨u + v, add_mem hu hv, rfl⟩
      | smul c v _ hv => obtain ⟨v, hv, rfl⟩ := hv; exact ⟨c • v, Submodule.smul_mem _ c hv, rfl⟩
    exact ⟨u, hu, by rw [norm_L2]; exact hδ⟩

end CowlingHaagerupHowe

theorem cowling_haagerup_howe_bound : CowlingHaagerupHoweImplication := by
  intro hs ht ho hd k _ _ _ P τ m φ hφ ν a b ε hP hτ hk hf hν ha hb e0 e1
  obtain ⟨Ξ, hΞ, -, hth⟩ := ht m
  obtain ⟨hΘ, C₀, p₀, hC₀⟩ := hth ε e0 e1
  obtain ⟨ψ, hψ, hB⟩ := ho k P τ m φ hφ Ξ hP hτ hk hf hΞ
  obtain ⟨A, hA⟩ := hB ε e0
  obtain ⟨ψ, rfl⟩ := exists_boundedContinuous_of_cuspForm hψ.1
  have h0 : ∀ x, 0 ≤ XiTimesSizePower Ξ ε x := fun x => mul_nonneg (hΞ.pos x) (Real.rpow_nonneg (by unfold AdaptedFunctions.sz; positivity) _)
  obtain ⟨C, p, hC⟩ := CowlingHaagerupHowe.main P hs hd ⟨m + 1, m.succ_pos, φ, hφ⟩ hP hν h0 (fun Ω => hΘ ν Ω hν) ha hb hψ (A := |A|)
    ⟨abs_nonneg _, fun h => (hA h).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (h0 h))⟩
  refine ⟨C * (C₀ + 1), by positivity, fun w g t hw hg => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ u : AdelicBoundedContinuous k (m + 1), ⇑u = w := hw.elim (fun h => ⟨0, h.symm⟩) fun h => exists_boundedContinuous_of_cuspForm h.1
  have hE : 0 < E t ^ (1 - 2 * ε) := Real.rpow_pos_of_pos (E_pos t) _
  have le : C₀ * E t ^ (1 - 2 * ε) ≤ (C₀ + 1) * E t ^ (1 - 2 * ε) := by nlinarith
  rw [mul_assoc C]
  exact hC w g _ hw (by positivity) ((hC₀ g t hg).1.trans le) ((hC₀ g t hg).2.trans le)

end GeneralLinearForms.Link.A
