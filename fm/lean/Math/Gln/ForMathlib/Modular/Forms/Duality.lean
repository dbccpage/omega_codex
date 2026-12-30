import Gln.ForMathlib.Modular.Forms.Arithmetic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Derivative Matrix Finset LaurentSeries SetLike
open scoped MatrixGroups

namespace Modular

variable {N : ℕ} [NeZero N] {k : ℤ}

variable (N) in
def IsExactSeries (φ : ℂ⸨X⸩) : Prop := ∀ n, ((N : ℤ) ∣ n → n = 0) → φ.coeff n = 0

theorem eq_zero_of_coeff_j_pow_mul_eq_zero {χ : ℂ⸨X⸩} (no_pole : PoleOrderLE 0 χ)
    (vanishes : ∀ m : ℕ, IsExactSeries N ((jFunction N).series ^ m * χ)) :
    χ = 0 := by
  by_contra ne
  have leading : χ.coeff χ.order ≠ 0 := by simpa
  lift χ.order to ℕ using no_pole.neg_le_of_coeff_ne_zero leading with n order_eq
  obtain ⟨m, rfl⟩ : N ∣ n := by
    by_contra not_dvd
    exact leading (by simpa using vanishes 0 n fun dvd => (not_dvd (mod_cast dvd)).elim)
  have start : StartsWith ((jFunction N).series ^ m * χ) 0 (χ.coeff (N * m : ℕ)) := by
    simpa [← order_eq, mul_comm] using ((startsWith_jFunction N).pow m).mul (startsWith_order χ)
  exact leading (start.coeff_eq.symm.trans (vanishes m 0 fun _ => rfl))

open Polynomial in
theorem exists_eq_aeval_j_mul_of_coeff_eq_zero {χ : ℂ⸨X⸩}
    (vanishes : ∀ m : ℕ, IsExactSeries N ((jFunction N).series ^ m * χ)) :
    ∃ P : ℂ[X], χ = (P.aeval (jFunction N) * levelOneMonomial N 2 1 (-1)).series := by
  set J := (jFunction N).series
  let ω := (levelOneMonomial N 2 1 (-1)).series
  have ω_vanishes (m : ℕ) : IsExactSeries N (J ^ m * ω) := fun n hn => by
    have exact : (jFunction N ^ (m + 1)).deriv =
        (-N * (m + 1) : ℂ) • (jFunction N ^ m * levelOneMonomial N 2 1 (-1)) := by
      ext
      simp [QSeriesFunction.deriv, normalizedDerivOfComplex_pow _ _ mdifferentiable_jInvariant,
        normalizedDeriv_jInvariant, field]
    have zero : n * (J ^ (m + 1)).coeff n = 0 := by
      by_cases dvd : (N : ℤ) ∣ n
      · simp [hn dvd]
      · exact mul_eq_zero_of_right _ <| (jFunction N ^ (m + 1)).hasQExpansion
          |>.coeff_eq_zero_of_not_dvd (by simp [jInvariant_smul, -ModularGroup.sl_moeb]) dvd
    simpa [zero, J, ω, NeZero.ne N, Nat.cast_add_one_ne_zero] using congr(($exact).series.coeff n)
  obtain ⟨a, pole_le⟩ := exists_poleOrderLE_of_finite N fun _ : Unit => χ
  replace pole_le := pole_le ()
  induction a generalizing χ with
  | zero =>
    exact ⟨0, by simpa using eq_zero_of_coeff_j_pow_mul_eq_zero (by simpa using pole_le) vanishes⟩
  | succ a ih =>
    set c := χ.coeff (-((a + 1 : ℕ) * N))
    have rest (m : ℕ) : IsExactSeries N (J ^ m * (χ - c • (J ^ a * ω))) := fun n hn => by
      simp [mul_sub, mul_smul_comm, ← mul_assoc, ← pow_add, vanishes m n hn, ω_vanishes _ n hn]
    have monic : StartsWith (J ^ a * ω) (-((a + 1 : ℕ) * N)) 1 := by
      simpa [add_mul, add_comm] using
        ((startsWith_jFunction N).pow a).mul (startsWith_levelOneMonomial N 2 1 (-1))
    obtain ⟨P, rest_eq⟩ := ih rest <|
      poleOrderLE_of_forall_not_dvd (fun n hn => by simpa using rest 0 n hn.elim)
        (pole_le.startsWith.poleOrderLE_sub (by simpa [c] using monic.smul c))
    exact ⟨P + c • X ^ a, by simpa [add_mul, J, ω, sub_eq_iff_eq_add] using rest_eq⟩

variable (N k) in
theorem exists_levelOneMonomial_eq_mul : ∃ μ ν, (fun _ => μ) ∈ arithmeticForms N (-k) ∧
    (fun _ => ν) ∈ forms N Unit (k + 1) ∧ levelOneMonomial N 2 1 (-1) = μ * ν := by
  obtain ⟨a, b, n, ha, hb, weight⟩ :
      ∃ (a b : ℕ) (n : ℤ), a ≤ 2 ∧ b ≤ 1 ∧ 2 * a + 3 * b + 6 * n = k + 1 :=
    ⟨((2 * k + 2) % 3).toNat, ((k + 1) % 2).toNat,
      (k + 1 - 2 * ((2 * k + 2) % 3) - 3 * ((k + 1) % 2)) / 6, by omega⟩
  have weight' : 2 * (2 - a : ℕ) + 3 * (1 - b : ℕ) + 6 * (-1 - n) = -k := by omega
  refine ⟨_, _, weight' ▸ levelOneMonomial_mem_arithmeticForms ..,
    weight ▸ levelOneMonomial_mem_forms a b n, ?_⟩
  ext τ
  simp only [map_mul, Pi.mul_apply, levelOneMonomial_apply]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (E₄ τ ^ (2 - a)), pow_sub_mul_pow _ ha,
    pow_sub_mul_pow _ hb, ← zpow_add₀ (discriminant_ne_zero τ), sub_add_cancel]

theorem exists_mem_arithmeticForms_ne {Y Z : MatMod N} (ne : Z ≠ Y) (ne_neg : Z ≠ -Y) :
    ∃ k, ∃ f ∈ arithmeticForms N k, ∀ τ, f Y τ ≠ f Z τ := by
  by_contra! value_eq
  have zero_iff (v) : Z *ᵥ v = 0 ↔ Y *ᵥ v = 0 := by
    obtain ⟨-, eq : (if Y *ᵥ v = 0 then 1 else 0 : ℂ) = if Z *ᵥ v = 0 then 1 else 0⟩ :=
      value_eq _ _ (indicator_mem_arithmeticForms (· *ᵥ v = 0) (mul_mulVec_eq_zero_iff v))
    grind
  have torsion_eq (v) : ∃ τ, torsionValue N (Y *ᵥ v) τ = torsionValue N (Z *ᵥ v) τ := by
    simpa [NeZero.ne N] using value_eq _ _ (torsionForm_mem_arithmeticForms v)
  have separates (a) (ha : a ≠ 0) (b) (hb : b ≠ 0) :
      (∃ τ, torsionValue N b τ = torsionValue N a τ) → a = b ∨ a = -b :=
    fun ⟨_, eq⟩ => (torsionValue_eq_iff ha hb).1 eq.symm
  exact (eq_or_eq_neg_of_separates zero_iff separates torsion_eq).elim ne ne_neg

theorem mem_of_forall_sum_smul_mem {M : Type*} [AddCommGroup M] [Module (QSeriesFunction N) M]
    {I : Submodule (QSeriesFunction N) M} {x : MatMod N → M} (even : ∀ W, x (-W) = x W)
    (pairing_mem : ∀ k, ∀ f ∈ arithmeticForms N k, ∑ W, f W • x W ∈ I)
    (Y : MatMod N) : x Y ∈ I := by
  choose k θ hθ separates using fun Z : {Z // Z ≠ Y ∧ Z ≠ -Y} =>
    Z.2.elim exists_mem_arithmeticForms_ne
  let E := ∏ Z, (θ Z - algebraMap _ _ (θ Z Z))
  have combination :
      E ∈ Submodule.span (QSeriesFunction N) (homogeneousSubmonoid (arithmeticForms N)) := by
    rw [← Submonoid.closure_eq (homogeneousSubmonoid _), ← Algebra.adjoin_eq_span]
    exact Subalgebra.prod_mem _ fun Z _ => sub_mem (Algebra.subset_adjoin ⟨_, hθ Z⟩)
      (algebraMap_mem ..)
  have pairing : ∑ W, E W • x W ∈ I := by
    refine (Submodule.span_le (p := I.comap (Fintype.linearCombination _ x))).2 ?_ combination
    exact fun f ⟨l, hf⟩ => pairing_mem l f hf
  have sum_eq : ∑ W, E W • x W = (#{Y, -Y} * E Y) • x Y := by
    have vanishes (W) (hW : W ∉ ({Y, -Y} : Finset _)) : E W = 0 :=
      (Finset.prod_apply ..).trans (prod_eq_zero (mem_univ ⟨W, by simpa using hW⟩) (sub_self _))
    rw [← sum_subset (subset_univ {Y, -Y})
      (by simp +contextual [vanishes]), mul_smul, Nat.cast_smul_eq_nsmul]
    exact sum_eq_card_nsmul (by simp [E, even, apply_neg_of_mem_forms (hθ _).mem_forms])
  have unit : IsUnit (#{Y, -Y} * E Y) :=
    QSeriesFunction.isUnit_of_ne_zero (by simp [E, Finset.prod_eq_zero_iff, sub_eq_zero, separates])
  rwa [sum_eq, I.smul_mem_iff_of_isUnit unit] at pairing

section Duality

variable {γ : MatMod N → ℂ⸨X⸩}
  (vanishes : ∀ f ∈ arithmeticForms N 0, IsExactSeries N (∑ Y, (f Y).series * γ Y))
include vanishes

theorem exists_levelOne_series_eq_sum_mul {f} (hf : f ∈ arithmeticForms N k) :
    ∃ T ∈ forms N Unit (k + 1), (T ()).series = ∑ Y, (f Y).series * γ Y := by
  set χ := ∑ Y, (f Y).series * γ Y
  obtain ⟨μ, ν, hμ, hν, split⟩ := exists_levelOneMonomial_eq_mul N k
  have orthogonal (m : ℕ) : IsExactSeries N ((jFunction N).series ^ m * (μ.series * χ)) := by
    have function : (fun Y => jFunction N ^ m * (μ * f Y)) ∈ arithmeticForms N 0 := by
      simpa using! mul_mem_graded (pow_mem_graded m (levelOneMonomial_mem_arithmeticForms 3 0 (-1)))
        (mul_mem_graded hμ hf)
    simpa only [χ, mul_sum, map_mul, map_pow, mul_assoc] using vanishes _ function
  obtain ⟨P, eq⟩ : ∃ P : Polynomial ℂ, μ.series * χ = (μ * (P.aeval (jFunction N) * ν)).series := by
    simpa only [split, mul_left_comm μ] using exists_eq_aeval_j_mul_of_coeff_eq_zero orthogonal
  have ne : μ.series ≠ 0 := fun zero => by
    simpa [split, zero] using (startsWith_levelOneMonomial N 2 1 (-1)).coeff_eq
  refine ⟨fun _ => P.aeval (jFunction N) * ν, fun g _ τ => ?_, mul_left_cancel₀ ne eq.symm⟩
  simp [hν g () τ, jInvariant_smul, mul_left_comm, -ModularGroup.sl_moeb]

theorem exists_weight_two_series_eq_of_even (even : ∀ Y, γ (-Y) = γ Y) :
    ∃ u ∈ forms N (MatMod N) 1, ∀ Y, (u Y).series = γ Y := by
  have converges (Y) : ∃ u : QSeriesFunction N, u.series = γ Y := by
    let := (QSeriesFunction.series (N := N)).toAlgebra
    refine Submodule.mem_one.1 (mem_of_forall_sum_smul_mem even (fun k f hf => ?_) Y)
    obtain ⟨T, -, T_eq⟩ := exists_levelOne_series_eq_sum_mul vanishes hf
    exact Submodule.mem_one.2 ⟨T (), T_eq⟩
  choose u hu using converges
  have u_neg (Y) : u (-Y) = u Y := QSeriesFunction.series_injective (by rw [hu, hu, even])
  refine ⟨u, fun g Y τ => ?_, hu⟩
  set c := denom g τ ^ 2
  have c_ne : c ≠ 0 := pow_ne_zero 2 (denom_ne_zero g τ)
  have pairing {k f} (hf : f ∈ arithmeticForms N k) :
      ∑ W, f W τ * u (reduce N g * W) (g • τ) = ∑ W, f W τ * (c * u W τ) := by
    obtain ⟨T, hT, T_eq⟩ := exists_levelOne_series_eq_sum_mul vanishes hf
    replace T_eq : T () = ∑ W, f W * u W :=
      QSeriesFunction.series_injective (by simpa [hu] using T_eq)
    apply mul_left_cancel₀ (zpow_ne_zero k c_ne)
    calc _ = ∑ W, f (reduce N g * W) (g • τ) * u (reduce N g * W) (g • τ) := by
          simp only [apply_smul_of_mem_forms hf.mem_forms, mul_sum, mul_assoc, c]
      _ = T () (g • τ) := by
        simpa [T_eq] using (bijective_reduce_mul g).sum_comp fun W => (f W * u W) (g • τ)
      _ = c ^ (k + 1) * T () τ := hT g () τ
      _ = _ := by simp [T_eq, zpow_add_one₀ c_ne, mul_left_comm _ c, ← mul_sum, mul_assoc]
  let := (QSeriesFunction.value (N := N) τ).toModule
  have difference :
      u (reduce N g * Y) (g • τ) - c * u Y τ ∈ (⊥ : Submodule (QSeriesFunction N) ℂ) :=
    mem_of_forall_sum_smul_mem (x := fun W => u (reduce N g * W) (g • τ) - c * u W τ)
      (by simp [u_neg])
      (fun k f hf => by simpa only [smul_sub, sum_sub_distrib] using! sub_eq_zero.2 (pairing hf)) Y
  simpa [sub_eq_zero] using! difference

end Duality

open Function.Periodic in
theorem exists_hasSum_dual {l : ℕ → Module.Dual ℂ (MatMod N → ℂ)}
    (kills : ∀ f ∈ arithmeticForms N 0, ∀ n : ℤ, ((N : ℤ) ∣ n → n = 0) →
      HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (n - m)) 0) :
    ∃ u ∈ forms N (MatMod N) 1, ∀ c : MatMod N → ℂ, (∀ Y, c (-Y) = c Y) → ∀ τ : ℍ,
      HasSum (fun m : ℕ => qParam N τ ^ m * l m c) (∑ Y, c Y * u Y τ) := by
  let e (Y : MatMod N) : MatMod N → ℂ := (2⁻¹ : ℂ) • (Pi.single Y 1 + Pi.single (-Y) 1)
  let γ (Y : MatMod N) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ (.mk (l · (e Y)))
  have expand {c : MatMod N → ℂ} (even : ∀ Y, c (-Y) = c Y) (m : ℕ) :
      ∑ Y, c Y * l m (e Y) = l m c := by
    have sum_e : ∑ Y, c Y • e Y = c := funext fun W => by
      simp [e, Pi.single_apply, sum_add_distrib, ← neg_eq_iff_eq_neg, even, ← mul_add]
      ring
    simpa using congr(l m $sum_e)
  have pairing {φ : MatMod N → ℂ⸨X⸩} (even : ∀ Y, φ (-Y) = φ Y) (n : ℤ) :
      HasSum (fun m : ℕ => l m fun Y => (φ Y).coeff (n - m)) ((∑ Y, φ Y * γ Y).coeff n) := by
    simpa [expand, even, HahnSeries.coeff_sum] using
      hasSum_sum fun Y (_ : Y ∈ univ) => hasSum_coeff_mul_ofPowerSeries (φ Y) (l · (e Y)) n
  obtain ⟨u, hu, series_eq⟩ : ∃ u ∈ forms N (MatMod N) 1, ∀ Y, (u Y).series = γ Y := by
    refine exists_weight_two_series_eq_of_even
      (fun f hf n hn => ?_) fun Y => by simp only [γ, e, neg_neg, add_comm]
    exact (pairing (by simp [apply_neg_of_mem_forms hf.mem_forms]) n).unique (kills f hf n hn)
  refine ⟨u, hu, fun c even τ => ?_⟩
  have component (Y : MatMod N) : HasSum (fun m : ℕ => l m (e Y) * qParam N τ ^ m) (u Y τ) := by
    simpa using hasQExpansion_ofPowerSeries_iff.1 (series_eq Y ▸ (u Y).hasQExpansion :) τ
  refine (hasSum_sum fun Y _ => (component Y).mul_left _).congr_fun fun m : ℕ => ?_
  simp only [← mul_assoc, ← sum_mul, expand even, mul_comm (qParam N τ ^ m)]

end Modular
