import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {n : ℕ}

theorem smooth_zero_function : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

theorem wd_cons (p : Fin n × Fin n) (w : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ) :
    wd (p :: w) f = wd [p] (wd w f) := rfl

section r1
variable (h1 : ConverseTheoremPreliminaries.St_r1)
include h1

theorem wd_zero (w : List (Fin n × Fin n)) : wd w (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  have := ((h1 n 0 smooth_zero_function).2.2.1 0 1 smooth_zero_function).2 w
  simp only [one_smul, add_zero] at this
  linear_combination -this

theorem wd_smul {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (c : ℂ) (w : List (Fin n × Fin n)) :
    wd w (c • f) = c • wd w f := by
  have := ((h1 n f hf).2.2.1 0 c smooth_zero_function).2 w
  rwa [add_zero, wd_zero h1, add_zero] at this

theorem smooth_smul_function {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (c : ℂ) : IsSmoothOnRealGroup (c • f) := by
  have := ((h1 n f hf).2.2.1 0 c smooth_zero_function).1
  rwa [add_zero] at this

theorem smooth_smul_add₂ {f f' : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hf' : IsSmoothOnRealGroup f') (c : ℂ) : IsSmoothOnRealGroup (c • f + f') :=
  ((h1 n f hf).2.2.1 f' c hf').1

theorem wd_add {f f' : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hf' : IsSmoothOnRealGroup f') (c : ℂ) (w : List (Fin n × Fin n)) :
    wd w (c • f + f') = c • wd w f + wd w f' :=
  ((h1 n f hf).2.2.1 f' c hf').2 w

theorem smooth_wordDeriv_forall {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) : ∀ w : List (Fin n × Fin n), IsSmoothOnRealGroup (wd w f)
  | [] => hf
  | p :: w => by rw [wd_cons]; exact ((h1 n _ (smooth_wordDeriv_forall hf w)).2.2.2.1 p).1

theorem ind_wd {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) {χ : ℕ → ℝˣ → ℂ} (hi : Ind χ f) :
    ∀ w : List (Fin n × Fin n), Ind χ (wd w f)
  | [] => hi
  | p :: w => by rw [wd_cons]; exact ((h1 n _ (smooth_wordDeriv_forall h1 hf w)).2.2.2.1 p).2.1 χ (ind_wd hf hi w)

theorem cont_wd {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (w : List (Fin n × Fin n)) : Continuous (wd w f) :=
  (h1 n _ (smooth_wordDeriv_forall h1 hf w)).1

theorem smooth_rightTranslate₃ {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (g : GL (Fin n) ℝ) : IsSmoothOnRealGroup fun x => f (x * g) :=
  (h1 n f hf).2.1 g

end r1

theorem ind_R {χ : ℕ → ℝˣ → ℂ} {f : GL (Fin n) ℝ → ℂ} (hi : Ind χ f) (g : GL (Fin n) ℝ) :
    Ind χ fun x => f (x * g) := by
  intro y t h hy
  show f (y * dg t * h * g) = _ * f (h * g)
  rw [mul_assoc (y * dg t) h g]; exact hi y t (h * g) hy

theorem ind_lin {χ : ℕ → ℝˣ → ℂ} {f f' : GL (Fin n) ℝ → ℂ} (hi : Ind χ f) (hi' : Ind χ f') (c : ℂ) :
    Ind χ (c • f + f') := by
  intro y t g hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi y t g hy, hi' y t g hy]; ring

theorem rp {a e : ℝ} (ha : 0 < a) (N : ℕ) (he : |e| ≤ N) : a ^ e ≤ max a a⁻¹ ^ N := by
  have h0 : 0 ≤ max a a⁻¹ := ha.le.trans (le_max_left _ _)
  rcases le_total 1 a with h | h
  · calc a ^ e ≤ a ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h ((le_abs_self e).trans he)
      _ = a ^ N := Real.rpow_natCast a N
      _ ≤ _ := pow_le_pow_left₀ ha.le (le_max_left _ _) N
  · have hi : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.2 h
    calc a ^ e = a⁻¹ ^ (-e) := by rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
      _ ≤ a⁻¹ ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hi ((neg_le_abs e).trans he)
      _ = a⁻¹ ^ N := Real.rpow_natCast _ N
      _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.2 ha.le) (le_max_right _ _) N

theorem one_le_M (t : ℝˣ) : 1 ≤ max ‖t.val‖ ‖t.val‖⁻¹ := by
  have hp : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  rcases le_total 1 ‖t.val‖ with h | h
  · exact h.trans (le_max_left _ _)
  · exact (one_le_inv₀ hp |>.2 h).trans (le_max_right _ _)

theorem fac_bd {χ : ℝˣ → ℂ} {c₀ : ℕ} (hc : ∀ t : ℝˣ, ‖χ t‖ ≤ max ‖t.val‖ ‖t.val‖⁻¹ ^ c₀) (t : ℝˣ) (Q e : ℝ)
    (hQ : max ‖t.val‖ ‖t.val‖⁻¹ ≤ Q) (he : |e| ≤ n) :
    ‖χ t * ((‖(t : ℝ)‖ ^ e : ℝ) : ℂ)‖ ≤ max 1 Q ^ (c₀ + n) := by
  have hp : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), pow_add]
  have hM := one_le_M t
  have hMQ : max ‖t.val‖ ‖t.val‖⁻¹ ≤ max 1 Q := hQ.trans (le_max_right _ _)
  have h0 : (0 : ℝ) ≤ max ‖t.val‖ ‖t.val‖⁻¹ := zero_le_one.trans hM
  gcongr
  · exact (hc t).trans (pow_le_pow_left₀ h0 hMQ _)
  · exact (rp hp n he).trans (pow_le_pow_left₀ h0 hMQ _)

theorem exists_iwasawa_factor_bound (h2 : ConverseTheoremPreliminaries.St_r2) {χ : ℕ → ℝˣ → ℂ} (hm : Mod χ) (C : ℝ) : ∃ K : ℝ, ∀ h : GL (Fin n) ℝ, HasEntriesBoundedBy C h →
    ∃ o, transposeInverse₃ o = o ∧ ∃ a : ℂ, ‖a‖ ≤ K ∧ ∀ F, Ind χ F → F h = a * F o := by
  obtain ⟨c₀, hc₀⟩ := hm
  refine ⟨(max 1 (n * C) ^ (c₀ + n)) ^ n, fun h hh => ?_⟩
  obtain ⟨y, t, x, hy, hx, rfl, ht⟩ := (h2 n).2.2 h C hh
  refine ⟨x, hx, ∏ i : Fin n, χ i (t i) * ((‖(t i : ℝ)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ), ?_,
    fun F hF => hF y t x hy⟩
  rw [norm_prod]
  calc ∏ i : Fin n, ‖χ i (t i) * ((‖(t i : ℝ)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)‖
      ≤ ∏ _i : Fin n, max 1 (n * C) ^ (c₀ + n) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => fac_bd (hc₀ i) _ _ _ (ht i) ?_)
        have h1 : ((i.val : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
        have h2 : (0 : ℝ) ≤ (i.val : ℕ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def un (x : Mx n ℝ) : GL (Fin n) ℝ := if h : IsUnit (of x) then h.unit else 1

theorem toUnit_val_of_isUnit {x : Mx n ℝ} (h : IsUnit (of x)) : (un x).val = of x := by simp [un, h]

theorem continuousOn_toUnit : ContinuousOn (un (n := n)) {x | IsUnit (of x)} := by
  rw [continuousOn_iff_continuous_domRestrict, Units.continuous_iff]
  constructor
  · have : (fun x : {x : Mx n ℝ | IsUnit (of x)} => ((un x.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
        fun x => of x.1 := funext fun x => toUnit_val_of_isUnit x.2
    simp only [Set.domRestrict_apply, Function.comp_def]
    rw [this]; exact continuous_subtype_val
  · have : (fun x : {x : Mx n ℝ | IsUnit (of x)} => ((un x.1 : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ).val) =
        fun x => ((of x.1).det)⁻¹ • (of x.1).adjugate := by
      funext x
      rw [Matrix.coe_units_inv, toUnit_val_of_isUnit x.2, Matrix.inv_def, Ring.inverse_eq_inv']
    simp only [Set.domRestrict_apply]
    rw [this]
    have hc : Continuous fun x : {x : Mx n ℝ | IsUnit (of x)} => of x.1 := continuous_subtype_val
    exact (hc.matrix_det.inv₀ fun x => ((Matrix.isUnit_iff_isUnit_det _).mp x.2).ne_zero).smul hc.matrix_adjugate

end GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
