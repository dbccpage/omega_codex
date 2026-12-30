import Gln.ForMathlib.Modular.Expansions.LevelOne
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Polynomial Derivative Real LaurentSeries
open ModularGroup (sl_moeb)
open scoped MatrixGroups Manifold Modular

namespace Modular

variable (N : ℕ) [NeZero N]

noncomputable def jFunction : QSeriesFunction N := levelOneMonomial N 3 0 (-1)

@[simp] theorem coe_jFunction : jFunction N = jInvariant := by
  simp [funext_iff, jFunction, jInvariant, div_eq_mul_inv]

theorem startsWith_jFunction : StartsWith (jFunction N).series (-N) 1 := by
  simpa [jFunction] using startsWith_levelOneMonomial N 3 0 (-1)

theorem startsWith_jFunction_sub (z : ℂ) :
    StartsWith (jFunction N - algebraMap ℂ _ z).series (-N) 1 := by
  have ne {m : ℤ} (hm : m ≤ -N) : m ≠ 0 := by grind [NeZero.pos N]
  obtain ⟨lower, leading⟩ := startsWith_jFunction N
  exact ⟨fun m hm => by simp [ne hm.le, lower m hm], by simp [leading, NeZero.ne]⟩

variable {N} {a : ℕ} {f : QSeriesFunction N} {φ : ℂ⸨X⸩}

omit [NeZero N] in
theorem poleOrderLE_of_forall_not_dvd (sparse : ∀ n, ¬(N : ℤ) ∣ n → φ.coeff n = 0)
    (lt : PoleOrderLE ((a + 1 : ℕ) * N - 1) φ) : PoleOrderLE (a * N) φ := fun n hn => by
  obtain ⟨k, rfl⟩ | not_dvd := em ((N : ℤ) ∣ n)
  · exact lt _ (by push_cast; nlinarith [show k < -a by nlinarith])
  · exact sparse n not_dvd

section Invariant

variable (hf : ∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ)
include hf

theorem eq_const_of_poleOrderLE_zero (pole_le : PoleOrderLE 0 f.series) (τ : ℍ) :
    f τ = f.series.coeff 0 := by
  obtain ⟨u, -, largest⟩ := f.hasQExpansion.exists_norm_le pole_le ⟨⟨0, 1 / 2⟩, one_half_pos⟩
  have isMaxOn : IsMaxOn (norm ∘ f) .univ u := fun z _ => by
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul z
    simpa only [hf] using! largest _ hγ
  have constant : f = algebraMap ℂ _ (f u) := QSeriesFunction.ext fun z =>
    f.mdifferentiable.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_univ
      isOpen_univ trivial isMaxOn trivial
  rw [constant]
  simp

theorem exists_eq_smul_of_orderAt_le {h : QSeriesFunction N} {n : ℤ} {r : ℂ}
    (hh : ∀ (g : SL(2, ℤ)) τ, h (g • τ) = h τ)
    (start : StartsWith h.series (-n) r) (hr : r ≠ 0) (pole_le : PoleOrderLE n f.series)
    (le_order : ∀ τ, orderAt h τ ≤ orderAt f τ) : ∃ c : ℂ, f = c • h := by
  have ne := start.ne_zero hr
  obtain ⟨K, rfl⟩ := exists_eq_mul_left_of_dvd (QSeriesFunction.dvd_of_orderAt_le ne le_order)
  have invariant (γ : SL(2, ℤ)) : (fun τ => K (γ • τ)) = K :=
    h.hasQExpansion.mul_right_cancel ne (K.mdifferentiable.comp_smul γ) K.mdifferentiable <|
      funext fun τ => by simpa only [map_mul, Pi.mul_apply, hh] using hf γ τ
  have no_pole : PoleOrderLE 0 K.series := by simpa [ne] using pole_le.mul (start.inv hr).eq_zero
  exact ⟨K.series.coeff 0, QSeriesFunction.ext fun τ => by
    simp [eq_const_of_poleOrderLE_zero (congrFun <| invariant ·) no_pole τ]⟩

theorem exists_eq_const_of_ne_zero (ne_zero : ∀ τ, f τ ≠ 0) : ∃ c, ∀ τ, f τ = c := by
  have start := startsWith_order f.series
  obtain nonneg | neg := le_or_gt 0 f.series.order
  · exact ⟨_, eq_const_of_poleOrderLE_zero hf start.poleOrderLE⟩
  · have no_pole : PoleOrderLE 0 f.series⁻¹ := (start.inv (by aesop)).poleOrderLE
    exact ⟨_, fun τ => inv_eq_iff_eq_inv.1 <| eq_const_of_poleOrderLE_zero
      (f := (f.hasQExpansion.inv ne_zero).toQSeriesFunction)
        (fun g τ => congr(($(hf g τ))⁻¹)) no_pole τ⟩

variable {T : Type*} [SetLike T ℂ] [AddSubgroupClass T ℂ] {S : T}

theorem exists_eq_aeval_jFunction (pole_le : PoleOrderLE (a * N) f.series)
    (mem : ∀ n ≤ 0, f.series.coeff n ∈ S) :
    ∃ P : ℂ[X], P.natDegree ≤ a ∧ (∀ n, P.coeff n ∈ S) ∧ f = P.aeval (jFunction N) := by
  induction a generalizing f with
  | zero =>
    refine ⟨C (f.series.coeff 0), by simp, by simp [coeff_C, ite_mem, mem], ?_⟩
    ext τ
    simpa using! eq_const_of_poleOrderLE_zero hf (by simpa using pole_le) τ
  | succ a ih =>
    set c := f.series.coeff (-((a + 1 : ℕ) * N))
    have c_mem : c ∈ S := mem _ (neg_nonpos.2 (by positivity))
    let r := f - c • jFunction N ^ (a + 1)
    have invariant (g : SL(2, ℤ)) (τ) : r (g • τ) = r τ := by
      simp [r, hf, jInvariant_smul, -sl_moeb]
    have leading : StartsWith (c • jFunction N ^ (a + 1)).series (-((a + 1 : ℕ) * N)) c := by
      simpa using ((startsWith_jFunction N).pow (a + 1)).smul c
    have lower : PoleOrderLE (a * N) r.series :=
      poleOrderLE_of_forall_not_dvd
        (fun _ => r.hasQExpansion.coeff_eq_zero_of_not_dvd (invariant _))
        (pole_le.startsWith.poleOrderLE_sub leading)
    obtain ⟨P, degree_le, P_mem, r_eq⟩ := ih invariant lower fun n hn => by
      simpa [r] using! sub_mem (mem n hn)
        (coeff_smul_mem (pow_mem (levelOneMonomial_mem_coeffSubring ⊥) (a + 1)) c_mem n)
    refine ⟨P + c • X ^ (a + 1), by compute_degree!; omega, fun n => ?_, by simp [← r_eq, r]⟩
    simpa using add_mem (P_mem n) (ite_mem.2 ⟨fun _ => c_mem, fun _ => zero_mem S⟩)

theorem coeff_mem_of_forall_nonpos (mem : ∀ n ≤ 0, f.series.coeff n ∈ S)
    (n : ℤ) : f.series.coeff n ∈ S := by
  obtain ⟨a, pole_le⟩ := exists_poleOrderLE_of_finite N fun _ : Unit => f.series
  obtain ⟨P, -, P_mem, rfl⟩ := exists_eq_aeval_jFunction hf (pole_le ()) mem
  simp only [aeval_eq_sum_range, map_sum, QSeriesFunction.series_smul, map_pow,
    HahnSeries.coeff_sum]
  exact sum_mem fun k _ => coeff_smul_mem (pow_mem (levelOneMonomial_mem_coeffSubring ⊥) k)
    (P_mem k) n

end Invariant

theorem jInvariant_surjective : Function.Surjective jInvariant := fun z ↦ by
  by_contra! omits
  obtain ⟨c, hc⟩ : ∃ c, ∀ τ, (jFunction 1 - algebraMap ℂ _ z) τ = c :=
    exists_eq_const_of_ne_zero (by simp [jInvariant_smul, -sl_moeb]) (by simpa [sub_eq_zero])
  have zero : jFunction 1 - algebraMap ℂ _ (z + c) = 0 :=
    QSeriesFunction.ext fun τ => by simp [← hc τ]
  exact (startsWith_jFunction_sub 1 (z + c)).ne_zero one_ne_zero (by rw [zero, map_zero])

theorem exists_eq_jInvariant_and_le_im (z : ℂ) : ∃ τ, z = jInvariant τ ∧ 3 / 4 ≤ τ.im := by
  obtain ⟨τ, rfl⟩ := jInvariant_surjective z
  obtain ⟨γ, mem⟩ := ModularGroup.exists_smul_mem_fd τ
  exact ⟨γ • τ, (jInvariant_smul ..).symm,
    by nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd mem, (γ • τ).im_pos]⟩

theorem mdifferentiable_jInvariant_sub (z : ℂ) : MDiff fun τ => jInvariant τ - z :=
  mdifferentiable_jInvariant.sub mdifferentiable_const

theorem orderAt_jInvariant_sub_eq_one {τ : ℍ} (ne : E₄ τ * E₆ τ ≠ 0) :
    orderAt (fun z => jInvariant z - jInvariant τ) τ = 1 := by
  have deriv_ne_zero : normalizedDerivOfComplex jInvariant τ ≠ 0 := by
    simpa [normalizedDeriv_jInvariant, discriminant_ne_zero] using ne
  simpa [orderAt] using
    (analyticAt_ofComplex mdifferentiable_jInvariant τ).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
    (right_ne_zero_of_mul deriv_ne_zero)

variable {τ : ℍ}

theorem norm_discriminant_mul_pow_le (hτ : 1 / 2 ≤ τ.im) {i : ℕ} (hi : i ≤ 1) :
    ‖discriminant τ * jInvariant τ ^ i‖ ≤ exp 27 := by
  interval_cases i
  · simpa using (norm_discriminant_mem hτ).2.trans (one_le_exp (by norm_num))
  · grw [pow_one, jInvariant, mul_div_cancel₀ _ (discriminant_ne_zero τ), norm_pow, norm_E₄_le hτ]
    norm_num [← exp_nat_mul]

theorem inv_norm_discriminant_le (hτ : 1 / 2 ≤ τ.im) :
    ‖discriminant τ‖⁻¹ ≤ exp (log⁺ ‖jInvariant τ‖ + 37) := by
  rcases le_total ‖E₄ τ‖ 2⁻¹ with small | large
  ·
    have le_q : (20 ^ 4)⁻¹ ≤ ‖Function.Periodic.qParam 1 τ‖ := by
      have close := norm_eisenstein_sub_one_le qExpansion_E₄_coeff hτ
      norm_num [Nat.factorial] at close
      linarith [norm_le_insert (E₄ τ) 1, norm_one (α := ℂ)]
    have le_Δ : (20 ^ 5)⁻¹ ≤ ‖discriminant τ‖ := by linarith [(norm_discriminant_mem hτ).1]
    grw [← le_Δ, inv_inv, twenty_le_exp_three, ← exp_nat_mul, ← posLog_nonneg]
    norm_num
  calc _ ≤ ‖jInvariant τ‖ * 8 := by
        grw [jInvariant, norm_div, norm_pow, ← large]
        exact le_of_eq (by ring)
    _ ≤ _ := by
        grw [exp_add, ← add_one_le_exp 37, posLog_apply, ← le_max_right, ← le_exp_log]
        gcongr
        norm_num

theorem le_norm_intCast_mul_add {c d : ℤ} (ne : c * (τ : ℂ) + d ≠ 0) {y : ℝ} (le_one : y ≤ 1)
    (hτ : y ≤ τ.im) : y ≤ ‖c * (τ : ℂ) + d‖ := by
  have one_le {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := mod_cast Int.one_le_abs hk
  obtain rfl | hc := eq_or_ne c 0
  · simpa using le_one.trans (one_le (by simpa using ne))
  · grw [← Complex.abs_im_le_norm, hτ]
    simpa [abs_mul, abs_of_pos, τ.im_pos] using one_le hc

end Modular
