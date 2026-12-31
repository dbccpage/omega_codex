import Gln.ForMathlib.Modular.Hecke.Isogeny
import Gln.ForMathlib.Modular.Expansions.LaurentSeries
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Matrix Real PeriodPair Function.Periodic
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Modular

noncomputable def torsionValue (N : ℕ) (a : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ℘[periodPair τ] (latticePoint τ (fun i => (a i).val) / N) / (2 * π) ^ 2

noncomputable def fricke (N : ℕ) (a : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  E₄ τ * E₆ τ * torsionValue N a τ / discriminant τ

@[simp] theorem torsionValue_zero {N : ℕ} (τ : ℍ) : torsionValue N 0 τ = 0 := by simp [torsionValue]

variable {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N} {v : Fin 2 → ℤ} {τ : ℍ} {M M' : MatMod N}

theorem latticePoint_div_mem_iff :
    latticePoint τ v / N ∈ (periodPair τ).lattice ↔ reduceVec N v = 0 := by
  simp only [mem_periodPair_lattice, eq_div_iff (NeZero.ne (N : ℂ)), ← nsmul_eq_mul', ← map_nsmul,
    (latticePoint_injective τ).eq_iff]
  simp [funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Dvd.dvd, Classical.skolem,
    eq_comm (b := v _), -Fin.forall_fin_two]

theorem torsionValue_reduceVec (v : Fin 2 → ℤ) (τ : ℍ) : torsionValue N (reduceVec N v) τ =
    ℘[periodPair τ] (latticePoint τ v / N) / (2 * π) ^ 2 := by
  rw [torsionValue, weierstrassP_eq_of_sub_mem]
  rw [← sub_div, ← map_sub, latticePoint_div_mem_iff]
  ext
  simp

theorem torsionValue_smul (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) (τ : ℍ) :
    torsionValue N (reduce N g *ᵥ a) (g • τ) = denom g τ ^ 2 * torsionValue N a τ := by
  have homothety (v) : latticePoint τ v = denom g τ * latticePoint (g • τ) (g *ᵥ v) := by
    rw [ModularGroup.denom_apply, (isIsogeny_coe g τ).denom_mul_latticePoint, mulVec_mulVec,
      adjugate_mul, g.det_coe, one_smul, one_mulVec]
  have onto := mul_mem_lattice_iff (denom_ne_zero g τ) (E₄_smul g τ).symm (E₆_smul g τ).symm
  obtain ⟨v, rfl⟩ := reduceVec_surjective a
  rw [← reduceVec_mulVec, torsionValue_reduceVec, torsionValue_reduceVec, homothety, mul_div_assoc,
    weierstrassP_mul (denom_ne_zero g τ) onto]
  field [denom_ne_zero g τ]

section TorsionPointAbscissae

open WeierstrassCurve Affine.Point Classical

structure _root_.WeierstrassCurve.IsTorsionBasis {A : Type*} [AddCommGroup A]
    (e : (Fin 2 → ZMod N) →+ A) : Prop where
  injective : Function.Injective e
  mem_range (T : A) (hT : N • T = 0) : T ∈ e.range

theorem _root_.WeierstrassCurve.exists_isTorsionBasis (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (τ : ℍ) {d : ℂ} (hd : d ≠ 0) (h₄ : d ^ 4 * W.c₄ = E₄ τ) (h₆ : d ^ 6 * W.c₆ = E₆ τ)
    (N : ℕ) [NeZero N] : ∃ e : (Fin 2 → ZMod N) →+ W.toAffine.Point, IsTorsionBasis e ∧
      ∀ a ≠ 0, ∃ y hxy, e a = .some (torsionValue N a τ / d ^ 2 - W.b₂ / 12) y hxy := by
  obtain ⟨L, h, mem_iff⟩ := W.exists_isPeriodPair τ hd h₄ h₆
  have hc : 2 * π * d ≠ 0 := by simpa
  let φ : ℂ →+ W.toAffine.Point :=
    .mk' (fun z => h.point (2 * π * d * z)) fun z z' => by rw [mul_add, h.point_add]
  have ker (z : ℂ) : φ z = 0 ↔ z ∈ (periodPair τ).lattice :=
    h.point_eq_zero_iff.trans (mem_iff z)
  have eq_iff (v w) : φ (latticePoint τ v / N) = φ (latticePoint τ w / N) ↔
      reduceVec N v = reduceVec N w := by
    rw [← sub_eq_zero, ← map_sub, ← sub_div, ← map_sub, ker, latticePoint_div_mem_iff, map_sub,
      sub_eq_zero]
  let z (a : Fin 2 → ZMod N) := latticePoint τ (fun i => (a i).val) / N
  let e : (Fin 2 → ZMod N) →+ W.toAffine.Point := .mk' (fun a => φ (z a)) fun a b => by
    simp only [z, ← map_add, ← add_div, eq_iff]
    simp [funext_iff]
  have injective (a b) (eq : φ (z a) = φ (z b)) : a = b := by
    simpa [funext_iff] using (eq_iff ..).1 eq
  have onto (T : W.toAffine.Point) (torsion : N • T = 0) : ∃ a, φ (z a) = T := by
    obtain ⟨w, rfl⟩ : ∃ w, φ w = T := h.point_surjective.comp (mul_left_surjective₀ hc) T
    obtain ⟨v, rfl⟩ : ∃ v, latticePoint τ v / N = w := by
      simpa only [← map_nsmul, ker, mem_periodPair_lattice, div_eq_iff (NeZero.ne (N : ℂ)),
        nsmul_eq_mul'] using torsion
    exact ⟨reduceVec N v, (eq_iff ..).2 (by simp [funext_iff])⟩
  refine ⟨e, ⟨injective, onto⟩, fun a ha => ?_⟩
  have notMem : 2 * π * d * z a ∉ L.lattice :=
    h.point_eq_zero_iff.not.1 ((map_ne_zero_iff e injective).2 ha)
  rw [torsionValue, div_div, ← mul_pow, ← weierstrassP_mul hc mem_iff]
  exact ⟨_, _, h.point_of_notMem notMem⟩

theorem torsionValue_eq_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    torsionValue N a τ = torsionValue N b τ ↔ a = b ∨ a = -b := by
  obtain ⟨e, he, abscissa⟩ :=
    (weierstrassCurve τ).exists_isTorsionBasis τ one_ne_zero (by simp) (by simp) N
  choose y hy point using abscissa
  simp only [← he.injective.eq_iff, map_neg, point a ha, point b hb, ← X_eq_iff]
  simp

end TorsionPointAbscissae

omit [NeZero N] in
theorem eq_or_eq_neg_of_separates (zero_iff : ∀ a, M *ᵥ a = 0 ↔ M' *ᵥ a = 0)
    {r : (Fin 2 → ZMod N) → (Fin 2 → ZMod N) → Prop}
    (separates : ∀ a ≠ 0, ∀ b ≠ 0, r a b → a = b ∨ a = -b) (h : ∀ a, r (M *ᵥ a) (M' *ᵥ a)) :
    M = M' ∨ M = -M' := by
  have sign (a) : M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := by
    by_cases zero : M *ᵥ a = 0
    · simp [zero, (zero_iff a).1 zero]
    · exact separates _ zero _ ((zero_iff a).not.1 zero) (h a)
  have cover : ((⊤ : Submodule (ZMod N) (Fin 2 → ZMod N)) : Set (Fin 2 → ZMod N)) ⊆
      M.mulVecLin.eqLocus M'.mulVecLin ∪ M.mulVecLin.eqLocus (-M').mulVecLin :=
    fun a _ => by simpa [neg_mulVec] using sign a
  simpa [ext_iff_mulVec, Submodule.eq_top_iff', neg_mulVec, -LinearMap.eqLocus_eq_top]
    using AddSubgroupClass.subset_union.1 cover

theorem _root_.HasSum.comp_of_intCast_eq {f : ℤ → ℂ} {s : ℂ} {t : ZMod N}
    (h : HasSum (fun n : ℤ => if n = t then f n else 0) s) (v : ℤ) (hv : v = t) :
    HasSum (fun j : ℤ => f (v + N * j)) s := by
  subst hv
  have injective : Function.Injective fun j : ℤ => v + N * j :=
    (add_right_injective _).comp (mul_right_injective₀ (NeZero.ne _))
  have range (n : ℤ) (hn : (v : ZMod N) = n) : ∃ j, v + N * j = n := by
    simpa [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_add_fac, eq_comm] using hn
  simpa [Function.comp_def] using (injective.hasSum_iff (by grind)).2 h

theorem summable_abs_mul_zpow_mul {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1) :
    Summable fun x : ℤ × ℤ => if 0 < x.1 * x.2 then |x.2| * ρ ^ (x.1 * x.2) else 0 := by
  have simple : Summable fun k : ℤ => ‖k * ρ ^ |k|‖ := by
    apply Summable.of_nat_of_neg <;> simpa using
      summable_norm_pow_mul_geometric_of_norm_lt_one 1 (r := ρ) (by simpa [abs_of_pos pos])
  refine ((simple.mul_norm simple).div_const ρ).of_nonneg_of_le (fun _ => by positivity) ?_
  rintro ⟨r, k⟩
  split_ifs with same_sign
  · obtain ⟨hr, hk⟩ := mul_ne_zero_iff.1 same_sign.ne'
    have exponent : |r| + |k| - 1 ≤ r * k := by
      nlinarith [Int.one_le_abs hr, Int.one_le_abs hk, abs_mul r k, abs_of_pos same_sign]
    grw [zpow_le_zpow_right_of_le_one₀ pos lt.le exponent]
    simpa [zpow_sub₀, zpow_add₀, pos.ne', abs_of_pos pos, hk, field] using
      mod_cast Int.one_le_abs hr
  · positivity

noncomputable def rowSum (z : ℂ) : ℂ := (∑' n : ℤ, 1 / (z + n) ^ 2) / (2 * π) ^ 2

theorem summable_row (z : ℂ) : Summable fun n : ℤ => 1 / (z + n) ^ 2 := by
  simpa using EisensteinSeries.linear_right_summable z 1 le_rfl

theorem rowSum_neg (z : ℂ) : rowSum (-z) = rowSum z := by
  rw [rowSum, ← tsum_comp_neg]
  simp only [Int.cast_neg, ← neg_add, neg_sq, rowSum]

theorem hasSum_rowSum_weierstrassP (τ : ℍ) (z : ℂ) :
    HasSum (fun m : ℤ => rowSum (z + m * τ) - rowSum (m * τ))
      (℘[periodPair τ] z / (2 * π) ^ 2) := by
  have double : HasSum (fun x : ℤ × ℤ => 1 / (z + x.1 * τ + x.2) ^ 2 - 1 / (x.1 * τ + x.2 : ℂ) ^ 2)
      (℘[periodPair τ] (-z)) := by
    let e := (Equiv.prodComm ℤ ℤ).trans (periodPair τ).latticeEquivProd.symm.toEquiv
    have coe_e (x : ℤ × ℤ) : (e x : ℂ) = x.2 * 1 + x.1 * τ :=
      (periodPair τ).latticeEquiv_symm_apply _
    refine (e.hasSum_iff.2 ((periodPair τ).hasSum_weierstrassP (-z))).congr_fun fun x => ?_
    simp only [Function.comp_apply, coe_e]
    ring
  have rows := double.prod_fiberwise fun m =>
    (summable_row (z + m * τ)).hasSum.sub (summable_row (m * τ)).hasSum
  simpa only [rowSum, sub_div, weierstrassP_neg] using rows.div_const ((2 * π : ℂ) ^ 2)

theorem hasSum_rowSum (t : ℤ) {r : ℤ} (hr : r ≠ 0) (τ : ℍ) :
    HasSum (fun k : ℤ => if 0 < r * k then
      -|k| * stdAddChar (t * k : ZMod N) * qParam N τ ^ (r * k) else 0)
      (rowSum ((t + r * τ) / N)) := by
  wlog pos : 0 < r generalizing t r
  · rw [← rowSum_neg, ← (Equiv.neg ℤ).hasSum_iff]
    simpa [Function.comp_def, ← neg_div, add_comm] using this (-t) (r := -r) (by omega) (by omega)
  let z : ℍ := ⟨(t + r * τ) / N, by simp [τ.im_pos, pos, NeZero.pos]⟩
  have upper : HasSum (fun k : ℕ => -(k * qParam 1 z ^ k)) (rowSum z) := by
    rw [rowSum, EisensteinSeries.qExpansion_identity (k := 1) le_rfl z]
    simpa [qParam, mul_pow, neg_div] using
      (hasSum_coe_mul_geometric_of_norm_lt_one (norm_qParam_lt_one 1 z)).summable.hasSum.neg
  have power (k : ℕ) : qParam 1 z ^ k = stdAddChar (t * k : ZMod N) * qParam N τ ^ (r * k) := by
    rw [← Int.cast_natCast (R := ZMod N), ← Int.cast_mul, ZMod.stdAddChar_coe]
    simp only [qParam, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, z]
    push_cast
    ring_nf
  rw [← Nat.cast_injective.hasSum_iff (by simp +contextual [pos, lt_asymm])]
  exact upper.congr_fun (by simp +contextual [pos, power, mul_assoc])

theorem rowSum_val_div (t : ZMod N) : rowSum (t.val / N) =
    ∑ k : ZMod N, N / 2 * (bernoulliFun 2 (k.val / N) : ℂ) * stdAddChar (-(t * k)) := by
  have bernoulli (k : ZMod N) :
      HasSum (fun n : ℤ => N / (2 * π * n) ^ 2 * stdAddChar (n * k : ZMod N))
        (N / 2 * (bernoulliFun 2 (k.val / N) : ℂ)) := by
    have series := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun le_rfl (x := k.val / N)
      ⟨by positivity, div_le_one_of_le₀ (mod_cast k.val_lt.le) N.cast_nonneg⟩
    have character (n : ℤ) : fourier n (ZMod.toAddCircle k) = stdAddChar (n * k : ZMod N) := by
      rw [fourier_apply, ← map_zsmul, zsmul_eq_mul]
      rfl
    simp only [← ZMod.toAddCircle_apply, character, mul_pow, Complex.I_sq] at series
    convert! series.mul_left (N / (2 * π) ^ 2 : ℂ) using 1
    · exact funext fun n => by ring
    · simp [field, -bernoulliFun_two]
  have orthogonal (n : ℤ) : ∑ k, stdAddChar (n * k : ZMod N) * stdAddChar (-(t * k)) =
      if n = t then (N : ℂ) else 0 := by
    simp only [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, mul_comm (n - t)]
    simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), sub_eq_zero]
  have transform : HasSum (fun n : ℤ => if n = t then N / (2 * π * n : ℂ) ^ 2 * N else 0)
      (∑ k : ZMod N, N / 2 * (bernoulliFun 2 (k.val / N) : ℂ) * stdAddChar (-(t * k))) := by
    simpa only [mul_assoc _ (stdAddChar _), ← Finset.mul_sum, orthogonal, mul_ite, mul_zero] using
      hasSum_sum (s := .univ) fun k _ => (bernoulli k).mul_right (stdAddChar (-(t * k)))
  rw [← (transform.comp_of_intCast_eq t.val (by simp)).tsum_eq, rowSum, ← tsum_div_const]
  exact tsum_congr fun j => by push_cast; field [NeZero.ne (N : ℂ)]

noncomputable def eisensteinCoeff (a : Fin 2 → ZMod N) (n : ℕ) : ℂ :=
  if n = 0 then (if a 1 = 0 then rowSum ((a 0).val / N) else 0)
  else ∑ x ∈ (n : ℤ).divisorsAntidiag,
    if x.1 = -a 1 then -|x.2| * stdAddChar (a 0 * x.2 : ZMod N) else 0

theorem exists_hasSum_eisensteinCoeff (a : Fin 2 → ZMod N) (τ : ℍ) : ∃ s,
    HasSum (fun m : ℤ => rowSum (latticePoint τ (fun i => (a i).val) / N + m * τ)) s ∧
    HasSum (fun n : ℕ => eisensteinCoeff a n * qParam N τ ^ n) s := by
  let row (r : ℤ) := if r = -a 1 then rowSum (((a 0).val + r * τ) / N) else 0
  let c (x : ℤ × ℤ) := if x.1 = -a 1 then -|x.2| * stdAddChar (a 0 * x.2 : ZMod N) else 0
  let term (x : ℤ × ℤ) := if 0 < x.1 * x.2 then c x * qParam N τ ^ (x.1 * x.2) else 0
  obtain ⟨s, double⟩ : Summable term :=
    (summable_abs_mul_zpow_mul (norm_pos_iff.2 (qParam_ne_zero _))
      (norm_qParam_lt_one N τ)).of_norm_bounded fun x => by
        simp only [term, c]
        split_ifs <;> simp [mul_nonneg, zpow_nonneg]
  have by_rows : HasSum (fun r => if r = 0 then 0 else row r) s :=
    double.prod_fiberwise fun r => by
      obtain rfl | ne := eq_or_ne r 0
      · simp [term]
      by_cases congruent : r = -a 1
      · simpa [term, c, row, ne, congruent] using hasSum_rowSum (N := N) (a 0).val ne τ
      · simp [term, c, row, congruent]
  have by_powers :
      HasSum (fun n : ℕ => (∑ x ∈ (n : ℤ).divisorsAntidiag, c x) * qParam N τ ^ n) s := by
    refine (double.tsum_fiberwise fun x => (x.1 * x.2).toNat).congr_fun fun n => ?_
    rw [tsum_subtype, Finset.sum_mul, sum_eq_tsum_indicator]
    exact tsum_congr fun x => by grind [Set.indicator, Int.mem_divisorsAntidiag, zpow_natCast]
  have rows : HasSum row (row 0 + s) :=
    ((hasSum_ite_eq 0 _).add by_rows).congr_fun fun r => by split_ifs <;> simp [*]
  refine ⟨row 0 + s, ?_, ((hasSum_ite_eq 0 _).add by_powers).congr_fun fun n => ?_⟩
  · convert rows.comp_of_intCast_eq (-(a 1).val) (by simp) using 3
    push_cast [latticePoint_apply]
    field [NeZero.ne (N : ℂ)]
  · by_cases zero : n = 0 <;> simp [eisensteinCoeff, row, c, zero, -ZMod.natCast_val]

theorem hasQExpansion_torsionValue (a : Fin 2 → ZMod N) : HasQExpansion N (torsionValue N a)
    (.ofPowerSeries ℤ ℂ (.mk (eisensteinCoeff a - eisensteinCoeff (N := N) 0))) := by
  refine hasQExpansion_ofPowerSeries_iff.2 fun τ => ?_
  obtain ⟨s, rows, powers⟩ := exists_hasSum_eisensteinCoeff a τ
  obtain ⟨s₀, rows₀, powers₀⟩ := exists_hasSum_eisensteinCoeff (N := N) 0 τ
  have value : torsionValue N a τ = s - s₀ :=
    (hasSum_rowSum_weierstrassP τ _).unique (rows.sub (by simpa using rows₀))
  simpa [value, sub_mul] using powers.sub powers₀

theorem mul_eisensteinCoeff_mem_cyclotomicIntegers (a : Fin 2 → ZMod N) (n : ℕ) :
    (6 * N) ^ 2 * eisensteinCoeff a n ∈ cyclotomicIntegers N := by
  set R := cyclotomicIntegers N
  unfold eisensteinCoeff
  split_ifs
  ·
    have integer (k : ZMod N) : (6 * N) ^ 2 * (N / 2 * (bernoulliFun 2 (k.val / N) : ℂ)) =
        (3 * N * (6 * k.val ^ 2 - 6 * k.val * N + N ^ 2) : ℤ) := by
      push_cast [bernoulliFun_two]
      field [NeZero.ne (N : ℂ)]
    rw [rowSum_val_div, Finset.mul_sum]
    refine sum_mem fun k _ => ?_
    rw [← mul_assoc, integer]
    exact mul_mem (intCast_mem R _) (stdAddChar_mem_cyclotomicIntegers _)
  · simp
  ·
    refine mul_mem (mod_cast natCast_mem R ((6 * N) ^ 2)) (sum_mem fun x _ => ?_)
    simp [ite_mem, mul_mem, R, stdAddChar_mem_cyclotomicIntegers, -Int.cast_abs]

theorem map_eisensteinCoeff (σ : ℂ ≃+* ℂ) (a : Fin 2 → ZMod N) (n : ℕ) :
    σ (eisensteinCoeff a n) = eisensteinCoeff (!![cyclotomicExponent N σ, 0; 0, 1] *ᵥ a) n := by
  have real_row (t : ZMod N) :
      σ (rowSum (t.val / N)) = rowSum ((cyclotomicExponent N σ * t).val / N) := by
    simp [rowSum_val_div, bernoulliFun_two, map_stdAddChar, mul_assoc, map_ofNat, -ZMod.natCast_val]
  simp [eisensteinCoeff, real_row, apply_ite σ, map_stdAddChar, mul_assoc, vecHead, vecTail,
    -ZMod.natCast_val]

end Modular
