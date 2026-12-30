import Gln.ForMathlib.Complex.Holomorphic.Extension
import Gln.ForMathlib.LaurentSeries.Convergent
import Gln.ForMathlib.Modular.Expansions.LaurentSeries
import Gln.ForMathlib.Modular.Invariant
import Gln.ForMathlib.Compatibility02.QExpansion
later_mathlib

open UpperHalfPlane Function.Periodic Filter Topology Derivative LaurentSeries
open scoped Manifold MatrixGroups Real

namespace Modular

variable {N : ℕ} {f g : ℍ → ℂ} {φ ψ : ℂ⸨X⸩}

noncomputable def orderAt (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ :=
  analyticOrderAt (fun z => f (ofComplex z)) τ

theorem orderAt_comp_smul (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    orderAt (fun τ => f (γ • τ)) τ = orderAt f (γ • τ) := by
  have det_pos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
  simpa [orderAt, Function.comp_def] using
    analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => f (ofComplex z))
      (analyticAt_smul det_pos τ) (deriv_smul_ne_zero det_pos τ)

theorem orderAt_mul (hf : MDiff f) (hg : MDiff g) (τ : ℍ) :
    orderAt (f * g) τ = orderAt f τ + orderAt g τ :=
  analyticOrderAt_mul (analyticAt_ofComplex hf τ) (analyticAt_ofComplex hg τ)

theorem orderAt_eq_zero_iff (hf : MDiff f) (τ : ℍ) : orderAt f τ = 0 ↔ f τ ≠ 0 := by
  rw [orderAt, (analyticAt_ofComplex hf τ).analyticOrderAt_eq_zero, ofComplex_apply]

theorem orderAt_pow (hf : MDiff f) (n : ℕ) (τ : ℍ) : orderAt (f ^ n) τ = n * orderAt f τ := by
  rw [← nsmul_eq_mul]
  exact analyticOrderAt_pow (analyticAt_ofComplex hf τ) n

theorem orderAt_prod {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, MDiff (f i))
    (τ : ℍ) : orderAt (∏ i ∈ s, f i) τ = ∑ i ∈ s, orderAt (f i) τ := by
  induction s using Finset.cons_induction with
  | empty => exact (orderAt_eq_zero_iff mdifferentiable_const τ).2 one_ne_zero
  | cons i s hi ih =>
    obtain ⟨hfi, hfs⟩ := (Finset.forall_mem_cons hi _).1 hf
    rw [Finset.prod_cons, Finset.sum_cons, orderAt_mul hfi (Finset.prod_induction f (fun g ↦ MDiff g)
      (fun _ _ ↦ .mul) mdifferentiable_const hfs), ih hfs]

theorem exists_eq_mul_of_orderAt_le (hf : MDiff f) (hg : MDiff g)
    (le_order : ∀ τ, orderAt g τ ≤ orderAt f τ) : ∃ K : ℍ → ℂ, MDiff K ∧ f = g * K := by
  obtain ⟨K, analytic, eq⟩ :=
    AnalyticOnNhd.exists_eventuallyEq_mul_of_analyticOrderAt_le (U := upperHalfPlaneSet)
    (analyticAt_ofComplex hf ⟨·, ·⟩) (analyticAt_ofComplex hg ⟨·, ·⟩) (le_order ⟨·, ·⟩)
  refine ⟨fun τ => K τ, fun τ => ?_, funext fun τ => by simpa using (eq τ τ.im_pos).eq_of_nhds⟩
  exact (analytic τ τ.im_pos).differentiableAt.mdifferentiableAt.comp τ (mdifferentiable_coe τ)

open Classical in
theorem orderAt_coe_sub (τ z : ℍ) :
    orderAt (fun z : ℍ => (z - τ : ℂ)) z = if z = τ then 1 else 0 := by
  rw [orderAt, analyticOrderAt_congr (g := (· - (τ : ℂ)))]
  · split_ifs with h <;> simp [h]
  · filter_upwards [eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
    simpa using hw

theorem mdifferentiable_coe_sub (τ : ℍ) : MDiff fun z : ℍ => (z - τ : ℂ) :=
  mdifferentiable_coe.sub mdifferentiable_const

theorem exists_eq_sub_pow_mul {μ : ℕ} {τ : ℍ} (hf : MDiff f) (le_order : μ ≤ orderAt f τ) :
    ∃ K : ℍ → ℂ, MDiff K ∧ f = (fun z : ℍ => (z - τ : ℂ)) ^ μ * K := by
  have holo := mdifferentiable_coe_sub τ
  refine exists_eq_mul_of_orderAt_le hf (holo.pow μ) fun z => ?_
  by_cases h : z = τ <;> simp [orderAt_pow holo, orderAt_coe_sub, h, le_order]

theorem normalizedDeriv_comp_smul (hf : MDiff f) (γ : SL(2, ℤ)) (τ : ℍ) :
    normalizedDerivOfComplex (fun z => f (γ • z)) τ =
      normalizedDerivOfComplex f (γ • τ) / denom γ τ ^ 2 := by
  have slash_eq : (fun z => f (γ • z)) = SlashAction.map (0 : ℤ) γ f := by
    ext z
    simp [ModularForm.SL_slash_apply]
  rw [slash_eq, normalizedDerivOfComplex_SL_slash hf]
  simp [ModularForm.SL_slash_apply, div_eq_mul_inv]

def HasQExpansion (N : ℕ) (f : ℍ → ℂ) (φ : ℂ⸨X⸩) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℤ => φ.coeff n * qParam N τ ^ n) (f τ)

theorem qParam_mem_puncturedDisc [NeZero N] (τ : ℍ) :
    qParam N τ ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
  ⟨mem_ball_zero_iff.2 (norm_qParam_lt_one N τ), qParam_ne_zero _⟩

theorem exists_qParam_eq (N : ℕ) [NeZero N] {q : ℂ} (ne_zero : q ≠ 0) (norm_lt : ‖q‖ < 1) :
    ∃ τ : ℍ, qParam N τ = q :=
  ⟨⟨invQParam N q, im_invQParam_pos_of_norm_lt_one (mod_cast NeZero.pos N) norm_lt ne_zero⟩,
    qParam_right_inv (NeZero.ne _) ne_zero⟩

theorem exists_qParam_eq_of_mem_sphere [NeZero N] {w : ℍ} {q : ℂ}
    (hq : q ∈ Metric.sphere 0 ‖qParam N w‖) : ∃ z : ℍ, z.im = w.im ∧ qParam N z = q := by
  rw [mem_sphere_zero_iff_norm] at hq
  obtain ⟨z, rfl⟩ := exists_qParam_eq N (norm_ne_zero_iff.1 (by simp [hq, qParam_ne_zero]))
    (hq.trans_lt (norm_qParam_lt_one N w))
  exact ⟨z, by simpa [norm_qParam, NeZero.ne N] using hq, rfl⟩

theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (qParam h) (qParam h z * (2 * π * Complex.I / h)) z :=
  ((hasDerivAt_const_mul _).div_const _).cexp

theorem _root_.hasSum_ite_dvd_iff {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α] {a : α}
    [∀ m, Decidable (a ∣ m)] (ha : a ≠ 0) {u : α → ℂ} {s : ℂ} :
    HasSum (fun m => if a ∣ m then u m else 0) s ↔ HasSum (fun n => u (a * n)) s := by
  rw [← (mul_right_injective₀ ha).hasSum_iff]
  · simp [Function.comp_def]
  · exact fun m hm => if_neg fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩

theorem HasQExpansion.add (hf : HasQExpansion N f φ) (hg : HasQExpansion N g ψ) :
    HasQExpansion N (f + g) (φ + ψ) := fun τ => by
  simpa [add_mul] using (hf τ).add (hg τ)

theorem HasQExpansion.mul (hf : HasQExpansion N f φ) (hg : HasQExpansion N g ψ) :
    HasQExpansion N (f * g) (φ * ψ) :=
  fun τ => hasSum_coeff_mul_mul_zpow (qParam_ne_zero _) (hf τ) (hg τ)

theorem hasQExpansion_single (n : ℤ) (c : ℂ) :
    HasQExpansion N (fun τ => c * qParam N τ ^ n) (HahnSeries.single n c) :=
  fun _ => hasSum_coeff_single_mul_zpow n c _

theorem hasQExpansion_const (c : ℂ) : HasQExpansion N (fun _ => c) (HahnSeries.C c) := by
  simpa using hasQExpansion_single (N := N) 0 c

variable (N) in
def qExpansionPairs : Subalgebra ℂ ((ℍ → ℂ) × ℂ⸨X⸩) where
  carrier := {x | HasQExpansion N x.1 x.2}
  add_mem' := .add
  mul_mem' := .mul
  algebraMap_mem' c := by simpa only [← algebraMap_eq_hahnSeriesC] using! hasQExpansion_const c

noncomputable section

def QSeriesFunction (N : ℕ) : Type := qExpansionPairs N
deriving CommRing, Algebra ℂ

namespace QSeriesFunction

def toFun : QSeriesFunction N →ₐ[ℂ] ℍ → ℂ := (AlgHom.fst ..).comp (qExpansionPairs N).val

instance : CoeFun (QSeriesFunction N) fun _ => ℍ → ℂ := ⟨toFun⟩

def value (τ : ℍ) : QSeriesFunction N →+* ℂ := (Pi.evalRingHom _ τ).comp toFun.toRingHom

def series : QSeriesFunction N →+* ℂ⸨X⸩ := (RingHom.snd ..).comp (qExpansionPairs N).val.toRingHom

def _root_.Modular.HasQExpansion.toQSeriesFunction (hf : HasQExpansion N f φ) : QSeriesFunction N :=
  ⟨(f, φ), hf⟩

@[simp] theorem coe_toQSeriesFunction (hf : HasQExpansion N f φ) : hf.toQSeriesFunction = f := (rfl)

@[simp] theorem series_toQSeriesFunction (hf : HasQExpansion N f φ) :
    hf.toQSeriesFunction.series = φ := (rfl)

@[simp] theorem series_algebraMap (c : ℂ) : (algebraMap ℂ (QSeriesFunction N) c).series = .C c :=
  algebraMap_eq_hahnSeriesC c

variable (F : QSeriesFunction N)

theorem hasQExpansion : HasQExpansion N F F.series := F.2

@[simp] theorem series_smul (c : ℂ) : (c • F).series = c • F.series :=
  (smul_eq_algebraMap_mul ..).symm

@[simp] theorem aeval_apply (P : Polynomial ℂ) (τ : ℍ) : P.aeval F τ = P.eval (F τ) := by
  simp [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]

end QSeriesFunction

end

theorem HasQExpansion.pow (hf : HasQExpansion N f φ) (k : ℕ) : HasQExpansion N (f ^ k) (φ ^ k) :=
  (hf.toQSeriesFunction ^ k).hasQExpansion

theorem HasQExpansion.eval_qParam (hf : HasQExpansion N f φ) (τ : ℍ) : φ.eval (qParam N τ) = f τ :=
  (hf τ).tsum_eq

theorem HasQExpansion.eq (hf : HasQExpansion N f φ) (hg : HasQExpansion N g φ) : f = g :=
  funext fun τ => (hf τ).unique (hg τ)

theorem QSeriesFunction.series_injective : Function.Injective (series (N := N)) := fun F G eq =>
  Subtype.ext (Prod.ext (F.hasQExpansion.eq (eq ▸ G.hasQExpansion)) eq)

@[simp] theorem QSeriesFunction.series_eq_zero {F : QSeriesFunction N} : F.series = 0 ↔ F = 0 :=
  map_eq_zero_iff _ series_injective

instance : IsDomain (QSeriesFunction N) := QSeriesFunction.series_injective.isDomain

theorem hasQExpansion_ofPowerSeries_iff {P : PowerSeries ℂ} :
    HasQExpansion N f (HahnSeries.ofPowerSeries ℤ ℂ P) ↔
      ∀ τ : ℍ, HasSum (fun n : ℕ => P.coeff n * qParam N τ ^ n) (f τ) :=
  forall_congr' fun _ => by
    rw [hasSum_coeff_mul_zpow_iff_nat (m := 0) fun n hn => by simp [PowerSeries.coeff_coe, hn]]
    simp

theorem _root_.LaurentSeries.hasSum_substXPow_iff {e : ℕ} [NeZero e] {s a : ℂ} :
    HasSum (fun n : ℤ ↦ (substXPow e φ).coeff n * s ^ n) a ↔
      HasSum (fun n : ℤ ↦ φ.coeff n * (s ^ e) ^ n) a := by
  simp [coeff_substXPow_eq_ite, hasSum_ite_dvd_iff, NeZero.ne e, zpow_mul]

theorem hasQExpansion_substXPow_iff {n : ℕ} [NeZero n] :
    HasQExpansion (n * N) f (substXPow n φ) ↔ HasQExpansion N f φ :=
  forall_congr' fun τ ↦ by
    simp [hasSum_substXPow_iff, qParam, ← Complex.exp_nat_mul, ← mul_div_assoc, mul_div_mul_left,
      NeZero.ne n]

variable [NeZero N]

theorem hasQExpansion_eval (hφ : φ ∈ convergent 1) :
    HasQExpansion N (fun τ => φ.eval (qParam N τ)) φ :=
  fun τ => hasSum_eval hφ (qParam_mem_puncturedDisc τ)

theorem HasQExpansion.mem_convergent (hf : HasQExpansion N f φ) : φ ∈ convergent 1 := by
  intro q hq
  obtain ⟨τ, rfl⟩ := exists_qParam_eq N hq.2 (mem_ball_zero_iff.1 hq.1)
  exact (hf τ).summable

theorem HasQExpansion.vadd_eq (hf : HasQExpansion N f φ) (τ : ℍ) :
    f ((N : ℝ) +ᵥ τ) = f τ := by
  simp [← hf.eval_qParam, qParam, mul_add, add_div, Complex.exp_add, NeZero.ne N]

theorem HasQExpansion.tendsto_atImInfty_coeff_zero (hf : HasQExpansion N f φ)
    (pole_le : PoleOrderLE 0 φ) :
    Tendsto f atImInfty (𝓝 (φ.coeff 0)) :=
  tendsto_atImInfty_of_hasSum_qExpansion (c := (φ.coeff ·)) (Nat.cast_pos.2 (NeZero.pos N))
    fun τ => by simpa using (hasSum_coeff_mul_zpow_iff_nat pole_le).1 (hf τ)

theorem HasQExpansion.tendsto_zpow_mul (hf : HasQExpansion N f φ) :
    Tendsto (fun τ : ℍ => qParam N τ ^ (-φ.order) * f τ) atImInfty (𝓝 (φ.coeff φ.order)) := by
  have start : StartsWith (HahnSeries.single (-φ.order) 1 * φ) 0 (φ.coeff φ.order) := by
    simpa using (startsWith_single (-φ.order) 1).mul (startsWith_order φ)
  simpa [start.coeff_eq, Pi.mul_def]
    using ((hasQExpansion_single _ 1).mul hf).tendsto_atImInfty_coeff_zero start.poleOrderLE

theorem HasQExpansion.eq_zero_iff (hf : HasQExpansion N f φ) : f = 0 ↔ φ = 0 := by
  constructor <;> rintro rfl
  · have leading : 0 = φ.coeff φ.order := by simpa using hf.tendsto_zpow_mul
    exact HahnSeries.coeff_order_eq_zero.1 leading.symm
  · exact hf.eq fun _ => by simp

theorem HasQExpansion.unique (hφ : HasQExpansion N f φ) (hψ : HasQExpansion N f ψ) :
    φ = ψ :=
  sub_eq_zero.1
    ((hφ.toQSeriesFunction - hψ.toQSeriesFunction).hasQExpansion.eq_zero_iff.1 (sub_self f))

@[ext] theorem QSeriesFunction.ext {F G : QSeriesFunction N} (eq : ∀ τ, F τ = G τ) :
    F = G :=
  Subtype.ext (Prod.ext (funext eq) (F.hasQExpansion.unique (funext eq ▸ G.hasQExpansion :)))

theorem HasQExpansion.hasDerivAt (hf : HasQExpansion N f φ) (τ : ℍ) :
    HasDerivAt (f ∘ ofComplex)
      ((derivative ℂ φ).eval (qParam N τ) * (qParam N τ * (2 * π * Complex.I / N))) τ := by
  refine ((hasDerivAt_eval hf.mem_convergent (qParam_mem_puncturedDisc τ)).comp (τ : ℂ)
    (hasDerivAt_qParam N τ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  simpa [ofComplex_apply_of_im_pos hz] using (hf.eval_qParam ⟨z, hz⟩).symm

theorem HasQExpansion.mdifferentiable (hf : HasQExpansion N f φ) : MDiff f :=
  fun τ => UpperHalfPlane.mdifferentiableAt_iff.2 (hf.hasDerivAt τ).differentiableAt

theorem QSeriesFunction.mdifferentiable (F : QSeriesFunction N) : MDiff F :=
  F.hasQExpansion.mdifferentiable

theorem HasQExpansion.normalizedDeriv (hf : HasQExpansion N f φ) :
    HasQExpansion N ((N : ℂ) • normalizedDerivOfComplex f) (eulerDerivative φ) := by
  have ne_zero : (N : ℂ) ≠ 0 := mod_cast NeZero.ne N
  have deriv_eq : (N : ℂ) • normalizedDerivOfComplex f =
      (fun τ : ℍ => 1 * qParam N τ ^ (1 : ℤ)) *
        fun τ : ℍ => (derivative ℂ φ).eval (qParam N τ) := by
    ext τ
    simp only [Pi.smul_apply, Pi.mul_apply, normalizedDerivOfComplex, (hf.hasDerivAt τ).deriv,
      smul_eq_mul]
    field_simp
  rw [deriv_eq]
  exact (hasQExpansion_single 1 1).mul
    (hasQExpansion_eval (derivative_mem_convergent hf.mem_convergent))

noncomputable def QSeriesFunction.deriv : QSeriesFunction N →ₗ[ℂ] QSeriesFunction N where
  toFun F := F.hasQExpansion.normalizedDeriv.toQSeriesFunction
  map_add' _ _ := series_injective (by ext; simp [mul_add])
  map_smul' _ _ := series_injective (by ext; simp [mul_left_comm])

@[simp] theorem QSeriesFunction.series_deriv (F : QSeriesFunction N) :
    F.deriv.series = eulerDerivative F.series := (rfl)

theorem hasQExpansion_qExpansion (hf : MDiff f) (periodic : ∀ τ, f ((N : ℝ) +ᵥ τ) = f τ)
    (bounded : IsBoundedAtImInfty f) : HasQExpansion N f (qExpansion N f) :=
  hasQExpansion_ofPowerSeries_iff.2 <|
    hasSum_qExpansion (mod_cast NeZero.pos N) (periodic_comp_ofComplex periodic) hf bounded

theorem exists_hasQExpansion (hf : MDiff f) (periodic : ∀ τ, f ((N : ℝ) +ᵥ τ) = f τ)
    {A : ℤ}
    (bounded : IsBoundedAtImInfty fun τ : ℍ => qParam N τ ^ A * f τ) :
    ∃ φ, HasQExpansion N f φ := by
  have monomial : HasQExpansion N (fun τ => qParam N τ ^ A) (HahnSeries.single A 1) := by
    simpa only [one_mul] using hasQExpansion_single (N := N) A 1
  have series := hasQExpansion_qExpansion (monomial.mdifferentiable.mul hf)
    (fun τ => congr($(monomial.vadd_eq τ) * $(periodic τ))) bounded
  exact ⟨_, by simpa [Pi.mul_def, zpow_ne_zero, qParam_ne_zero] using (hasQExpansion_single (-A) 1).mul series⟩

theorem HasQExpansion.mul_right_cancel {f' : ℍ → ℂ} (hg : HasQExpansion N g ψ)
    (hψ : ψ ≠ 0) (hf : MDiff f) (hf' : MDiff f') (mul_eq : f * g = f' * g) : f = f' := by
  rw [← sub_eq_zero, ← sub_mul, UpperHalfPlane.mul_eq_zero_iff (hf.sub hf') hg.mdifferentiable,
    hg.eq_zero_iff] at mul_eq
  exact sub_eq_zero.1 (mul_eq.resolve_right hψ)

theorem HasQExpansion.of_mul {h : ℍ → ℂ} (hh : MDiff h) (hg : HasQExpansion N g ψ)
    (hψ : ψ ≠ 0) (hf : HasQExpansion N (h * g) φ) : HasQExpansion N h (φ / ψ) := by
  have periodic : (fun τ : ℍ => h ((N : ℝ) +ᵥ τ)) = h := by
    have cancel := hg.mul_right_cancel hψ (hh.comp_smul (ModularGroup.T ^ (N : ℤ))) hh
    simp only [modular_T_zpow_smul, Int.cast_natCast] at cancel
    exact cancel (funext fun τ => by simpa [hg.vadd_eq] using hf.vadd_eq τ)
  let A := ψ.order - φ.order
  let F (τ : ℍ) := qParam N τ ^ A * h τ
  have leading : ψ.coeff ψ.order ≠ 0 := by simpa
  have limit : Tendsto F atImInfty (𝓝 (φ.coeff φ.order / ψ.coeff ψ.order)) := by
    refine (hf.tendsto_zpow_mul.div hg.tendsto_zpow_mul leading).congr' ?_
    filter_upwards [hg.tendsto_zpow_mul.eventually_ne leading] with τ ne
    simpa [F, A, zpow_sub₀, qParam_ne_zero, field] using
      mul_div_cancel_right₀ (h τ) (right_ne_zero_of_mul ne)
  obtain ⟨χ, hχ⟩ := exists_hasQExpansion hh (congrFun periodic) (limit.isBigO_one ℝ)
  rwa [hf.unique (hχ.mul hg), mul_div_cancel_right₀ _ hψ]

theorem QSeriesFunction.dvd_of_orderAt_le {F G : QSeriesFunction N} (ne : G.series ≠ 0)
    (le_order : ∀ τ, orderAt G τ ≤ orderAt F τ) : G ∣ F := by
  obtain ⟨K, hK, eq⟩ := exists_eq_mul_of_orderAt_le F.mdifferentiable G.mdifferentiable le_order
  exact ⟨(G.hasQExpansion.of_mul hK ne
    (by simpa [eq, mul_comm] using F.hasQExpansion)).toQSeriesFunction,
    ext (congrFun eq)⟩

theorem HasQExpansion.inv (hf : HasQExpansion N f φ) (ne_zero : ∀ τ, f τ ≠ 0) :
    HasQExpansion N f⁻¹ φ⁻¹ := by
  have hφ : φ ≠ 0 := hf.eq_zero_iff.not.1 (Function.ne_iff.2 ⟨I, ne_zero I⟩)
  simpa using HasQExpansion.of_mul (φ := 1) (hf.mdifferentiable.inv ne_zero) hf hφ
    (by simpa [Pi.mul_def, ne_zero] using hasQExpansion_const (N := N) 1)

theorem QSeriesFunction.isUnit_of_ne_zero {F : QSeriesFunction N}
    (ne_zero : ∀ τ, F τ ≠ 0) : IsUnit F :=
  .of_mul_eq_one (F.hasQExpansion.inv ne_zero).toQSeriesFunction
    (ext fun τ => mul_inv_cancel₀ (ne_zero τ))

theorem HasQExpansion.zpow (hf : HasQExpansion N f φ) (ne_zero : ∀ τ, f τ ≠ 0) (n : ℤ) :
    HasQExpansion N (f ^ n) (φ ^ n) := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hf.pow k
  · simpa using (hf.inv ne_zero).pow k

open Metric in
theorem HasQExpansion.exists_norm_le (hf : HasQExpansion N f φ)
    (regular : PoleOrderLE 0 φ) (c : ℍ) :
    ∃ u : ℍ, u.im = c.im ∧ ∀ z : ℍ, c.im ≤ z.im → ‖f z‖ ≤ ‖f u‖ := by
  have pos : 0 < ‖qParam N c‖ := norm_pos_iff.2 (qParam_ne_zero _)
  obtain ⟨q, hq, largest⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    (nonempty_ball.2 pos) <| (differentiableOn_eval_of_coeff_neg_eq_zero hf.mem_convergent
      regular).diffContOnCl_ball (closedBall_subset_ball (norm_qParam_lt_one N c))
  obtain ⟨u, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere (frontier_ball_subset_sphere hq)
  refine ⟨u, im_eq, fun z hz ↦ ?_⟩
  have inside : qParam N z ∈ closure (ball 0 ‖qParam N c‖) := by
    rw [closure_ball _ pos.ne', mem_closedBall_zero_iff]
    simp only [norm_qParam, coe_im, neg_mul, neg_div]
    gcongr
  simpa [hf.eval_qParam] using largest inside

theorem HasQExpansion.norm_coeff_mul_le (hf : HasQExpansion N f φ) {w : ℍ} {M : ℝ}
    (le : ∀ z : ℍ, z.im = w.im → ‖f z‖ ≤ M) (n : ℤ) : ‖φ.coeff n * qParam N w ^ n‖ ≤ M := by
  refine LaurentSeries.norm_coeff_mul_le (fun q hq ↦ ?_) n
  obtain ⟨z, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere hq
  exact ⟨_, hf z, le z im_eq⟩

theorem HasQExpansion.coeff_eq_of_T_zpow_smul (hf : HasQExpansion N f φ)
    (hg : HasQExpansion N g ψ) {b : ℤ} (eq : ∀ τ, f (ModularGroup.T ^ b • τ) = g τ) (m : ℤ) :
    ψ.coeff m = ZMod.stdAddChar (b * m : ZMod N) * φ.coeff m := by
  let ζ := (ZMod.stdAddChar.val_isUnit (b : ZMod N)).unit
  have parameter (τ : ℍ) : qParam N (ModularGroup.T ^ b • τ : ℍ) = ζ * qParam N τ := by
    rw [modular_T_zpow_smul]
    simp [ζ, ZMod.stdAddChar_coe, qParam, mul_add, add_div, Complex.exp_add]
  have translation : HasQExpansion N g (rescale ζ φ) := fun τ => by
    simpa only [coeff_twist, RingHom.id_apply, Units.val_zpow_eq_zpow_val, parameter, eq, mul_zpow,
      mul_assoc, mul_left_comm] using hf (ModularGroup.T ^ b • τ)
  simp [hg.unique translation, ζ, ← AddChar.map_zsmul_eq_zpow, mul_comm]

theorem HasQExpansion.coeff_eq_zero_of_not_dvd (hf : HasQExpansion N f φ)
    (periodic : ∀ τ, f (ModularGroup.T • τ) = f τ) {m : ℤ} (hm : ¬(N : ℤ) ∣ m) : φ.coeff m = 0 :=
  eq_zero_of_eq_stdAddChar_mul hm (by simpa using hf.coeff_eq_of_T_zpow_smul hf (b := 1) periodic m)

end Modular
