import Gln.ForMathlib.GeometryOfNumbers.Transference
import Gln.ForMathlib.NumberField.Adelic.Norm
import Gln.ForMathlib.NumberField.Discriminant.Different

open Module Real Function Submodule Finset IsDedekindDomain Fintype NumberField.ComplexEmbedding
open scoped ComplexConjugate RealInnerProductSpace

namespace NumberField

variable {K V κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]

local notation "Tr" => Algebra.trace ℚ K
local notation "𝐙" => AddSubgroup.zmultiples (1 : ℝ)

theorem sum_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) : ∑ i, (∑ τ, x τ * τ (b.traceDual i)) * σ (b i) = x σ := by
  classical
  have diagonal (τ : K →+* ℂ) : ∑ i, τ (b.traceDual i) * σ (b i) = if σ = τ then 1 else 0 := by
    simpa [mul_comm, DFunLike.ext_iff] using
      b.sum_apply_mul_apply_traceDual σ.toRatAlgHom τ.toRatAlgHom
  simp [sum_mul, sum_comm (γ := ι), mul_assoc, ← mul_sum, diagonal]

theorem exists_eq_sum_real_mul_embedding_of_conj {ι : Type*} [Fintype ι] (b : Basis ι ℚ K)
    {x : (K →+* ℂ) → ℂ} (hx : ∀ σ, x (conjugate σ) = conj (x σ)) :
    ∃ c : ι → ℝ, ∀ σ, x σ = ∑ i, c i * σ (b i) := by
  classical
  let c (i) := ∑ τ, x τ * τ (b.traceDual i)
  have hc : ∀ σ : K →+* ℂ, ∑ i, c i * σ (b i) = x σ := sum_mul_embedding_eq b x
  refine ⟨fun i ↦ (c i).re, fun σ ↦ ?_⟩
  have hc' : ∑ i, conj (c i) * σ (b i) = x σ := by
    simpa [hx] using congr(conj $(hc (conjugate σ)))
  simp only [Complex.re_eq_add_conj, div_mul_eq_mul_div, add_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, hc, hc', add_self_div_two]

theorem exists_forall_embedding_eq {x : (K →+* ℂ) → ℂ}
    (rational : ∀ a, ∃ q : ℚ, q = ∑ σ : K →+* ℂ, x σ * σ a) : ∃ z, ∀ σ : K →+* ℂ, σ z = x σ := by
  choose q hq using rational
  let b := finBasis ℚ K
  exact ⟨∑ i, q (b.traceDual i) * b i, by simp [hq, sum_mul_embedding_eq]⟩

namespace AdelicNorm

variable [Finite κ] (N : AdelicNorm K V κ) {x : V} {s t : ℝ}

def lattice : AddSubgroup V where
  carrier := {y | ∀ v, N (.finite v) y ≤ 1}
  add_mem' ha hb v := by
    simp only [Set.mem_ofPred, N.le_iff zero_le_one, map_add] at ha hb ⊢
    exact fun i ↦ (Place.isNonarchimedean_abs_finite v).abs_add_le (ha v i) (hb v i)
  zero_mem' := by simp
  neg_mem' := by simp

theorem smul_mem_lattice (hx : x ∈ N.lattice) {a : K} (ha : IsIntegral ℤ a) :
    a • x ∈ N.lattice := fun v ↦ by
  grw [N.smul_eq, hx v, mul_one, Place.abs_finite_le_one_of_isIntegral v ha]

theorem exists_smul_mem_lattice (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a ≠ (0 : K), a • x ∈ N.lattice ∧ N (.finite v) (a • x) = 1 := by
  obtain ⟨n, finite, log_eq⟩ :=
    exists_forall_eq_mul_valueGroupStep (N.hasFiniteSupport_log x) (N.log_mem_valueGroup · hx)
  obtain ⟨I, hI, count_eq : ∀ u, FractionalIdeal.count K u I = n u⟩ :=
    FractionalIdeal.exists_count_eq K finite
  obtain ⟨a, mem, ne, ord_eq⟩ := v.exists_mem_ord_eq_count hI
  have norm_eq (u) :
      N (.finite u) (a • x) = exp ((n u - u.ord a) * (Place.finite u).valueGroupStep) := by
    rw [N.smul_eq, ← exp_log (N.pos _ hx), log_eq, Place.abs_finite_eq_exp u ne, ← exp_add,
      sub_mul, neg_add_eq_sub]
  refine ⟨a, ne, fun u ↦ ?_, by simp [norm_eq, ord_eq, count_eq]⟩
  grw [norm_eq, ← u.count_le_ord mem ne, count_eq, sub_self, zero_mul, exp_zero]
  exact Place.valueGroupStep_nonneg _

theorem exists_zsmul_mem_lattice (x : V) : ∃ m ≠ (0 : ℤ), m • x ∈ N.lattice := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨1, by simp⟩
  obtain ⟨a, ne, mem, -⟩ := N.exists_smul_mem_lattice hx (Classical.arbitrary _)
  obtain ⟨m, hm, integral⟩ : ∃ m ≠ (0 : ℤ), IsIntegral ℤ (m • a⁻¹) :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ..)).exists_integral_multiple
  exact ⟨m, hm, by
    simpa [ne, smul_smul, Int.cast_smul_eq_zsmul] using N.smul_mem_lattice mem integral⟩

theorem abs_le_of_trace_eq_intCast {φ : Dual K V}
    (integer : ∀ x : N.lattice, ∃ k : ℤ, k = Tr (φ x)) (v x) :
    (Place.finite v).abs (φ x) ≤ exp ((Place.finite v).differentSize ℚ) * N (.finite v) x := by
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨a, ha, mem, norm_eq⟩ := N.exists_smul_mem_lattice ne v
  have integral (b : 𝓞 K) : IsIntegral ℤ (Tr (a * φ x * b)) :=
    IsIntegrallyClosed.isIntegral_iff.2 <| by
      simpa [mul_comm] using integer ⟨_, N.smul_mem_lattice mem b.isIntegral_coe⟩
  have value_le : v.valuation K (a * φ x) ≤ .exp (v.differentExponent ℚ : ℤ) :=
    forall_isIntegral_trace_mul_iff.1 integral v
  refine le_of_mul_le_mul_left ?_ ((Place.finite v).abs.pos ha)
  rw [← map_mul, mul_left_comm, ← N.smul_eq, norm_eq, mul_one]
  exact (Place.abs_finite_le_exp_mul_valueGroupStep_iff v).2 value_le

local notation "E" => EuclideanSpace ℂ ((K →+* ℂ) × κ)

noncomputable def conjugates : V →+ E :=
  .mk' (fun x ↦ .toLp 2 fun (σ, i) ↦
      exp (-N.side (.infinite (.mk σ)) i) * σ (N.forms (.infinite (.mk σ)) x i))
    (by simp [PiLp.ext_iff, mul_add])

theorem le_iff_norm_conjugates_le {σ : K →+* ℂ} {r : ℝ} (hr : 0 ≤ r) :
    N (.infinite (.mk σ)) x ≤ r ↔ ∀ i, ‖N.conjugates x (σ, i)‖ ≤ r := by
  simp [conjugates, N.le_iff hr, Complex.norm_exp, exp_neg, inv_mul_le_iff₀ (exp_pos _)]

variable [Fintype κ]

theorem isShort_of_norm_conjugates_le (hx : x ∈ N.lattice) (le : ‖N.conjugates x‖ ≤ exp t) :
    N.IsShort t x
  | .infinite w => by
    simpa using (N.le_iff_norm_conjugates_le (exp_nonneg t)).2 fun i ↦
      (PiLp.norm_apply_le _ (w.embedding, i)).trans le
  | .finite v => by simpa using hx v

theorem exists_trace_eq_inner {c : E} (rational : ∀ x, ∃ q : ℚ, q = ⟪c, N.conjugates x⟫) :
    ∃ φ : Dual K V, (∀ x, Tr (φ x) = ⟪c, N.conjugates x⟫) ∧
      ∀ (w : InfinitePlace K) x, w (φ x) ≤ card κ * (N (.infinite w) x * ‖c‖) := by
  let c' (σ i) := (conj (c (σ, i)) + c (conjugate σ, i)) / 2
  let γ (x σ) := ∑ i, N.conjugates x (σ, i) * c' σ i
  have symmetric (x σ i) : N.conjugates x (conjugate σ, i) = conj (N.conjugates x (σ, i)) := by
    simp [conjugates, InfinitePlace.mk_conjugate_eq, -Complex.ofReal_exp]
  have inner_eq (x) : ⟪c, N.conjugates x⟫ = ∑ σ, γ x σ := by
    simp only [PiLp.inner_apply, Complex.inner, Complex.ofReal_sum, Complex.re_eq_add_conj,
      sum_prod_type, add_div, sum_add_distrib]
    rw [← (involutive_conjugate K).bijective.sum_comp fun σ ↦ ∑ i, conj _ / 2]
    simp [γ, c', symmetric, sum_add_distrib, mul_add, add_div, mul_div_assoc]
  have smul (a : K) (x σ) : γ (a • x) σ = γ x σ * σ a := by
    simp [γ, conjugates, mul_sum, mul_left_comm, mul_comm]
  have conjugates (x) : ∃ z, ∀ σ : K →+* ℂ, σ z = γ x σ := exists_forall_embedding_eq fun a ↦ by
    simpa only [← smul, ← inner_eq, ← Complex.ofReal_ratCast, Complex.ofReal_inj] using rational _
  choose ξ hξ using conjugates
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let φ : Dual K V :=
    { toFun := ξ
      map_add' x y := σ.injective (by simp [hξ, γ, add_mul, sum_add_distrib])
      map_smul' a x := σ.injective (by simp [hξ, smul, mul_comm]) }
  refine ⟨φ, fun x ↦ Complex.ofReal_injective ?_, fun w x ↦ ?_⟩
  · simp [inner_eq, ratCast_trace_eq_sum, φ, hξ]
  have c'_le (σ i) : ‖c' σ i‖ ≤ ‖c‖ := by
    grw [norm_div, norm_add_le, Complex.norm_conj, PiLp.norm_apply_le, PiLp.norm_apply_le]
    simp
  calc w (ξ x) = ‖γ x w.embedding‖ := by rw [← hξ, w.norm_embedding_eq]
    _ ≤ ∑ _ : κ, N (.infinite w) x * ‖c‖ := norm_sum_le_of_le _ fun i _ ↦ norm_mul_le_of_le
      ((N.le_iff_norm_conjugates_le (N.nonneg ..)).1 (by simp) i) (c'_le ..)
    _ = _ := by simp

theorem exists_isShortForm_trace_eq_inner {c : E}
    (integer : ∀ z : N.lattice, ⟪c, N.conjugates z⟫ ∈ 𝐙)
    (small : card κ * ‖c‖ ≤ exp (-(s + logRootDiscr K))) :
    ∃ φ, N.IsShortForm ⊤ (-s) φ ∧ ∀ x, Tr (φ x) = ⟪c, N.conjugates x⟫ := by
  have rational (x) : ∃ q : ℚ, q = ⟪c, N.conjugates x⟫ := by
    obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
    obtain ⟨k, hk⟩ := integer ⟨_, mem⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ m, inner_smul_right] at hk
    exact ⟨k / m, by simpa [div_eq_iff, ne, mul_comm] using hk⟩
  obtain ⟨φ, trace_eq, bounded⟩ := N.exists_trace_eq_inner rational
  let β (w : Place K) := w.differentSize ℚ - w.arch * (s + logRootDiscr K)
  have average : placeAverage β = -s := by
    rw [placeAverage_sub, placeAverage_differentSize, placeAverage_arch_mul, logRootDiscr_rat]
    ring
  have traces : ∀ z : N.lattice, ∃ k : ℤ, k = Tr (φ z) := by
    simpa [AddSubgroup.mem_zmultiples_iff, ← trace_eq, ← Rat.cast_inj (α := ℝ)] using integer
  have le : ∀ (w : Place K) x, w.abs (φ x) ≤ exp (β w) * N w x
    | .finite v, x => by simpa [β] using N.abs_le_of_trace_eq_intCast traces v x
    | .infinite w, x => by
      grw [Place.abs_infinite, bounded, mul_left_comm, small, mul_comm]
      · simp [β, Place.differentSize]
      · exact N.nonneg ..
  exact ⟨φ, ⟨β, by fun_prop, average.le, fun w x _ ↦ le w x⟩, trace_eq⟩

variable {W : Type*} [AddCommGroup W] [Module K W] (p : W →ₗ[K] V) {T : Submodule K W} {y : W}
  (hy : y ∈ T) (killed : ∀ φ, N.IsShortForm (T.map p) (-s) φ → φ (p y) = 0)
include hy killed

theorem mem_span_isShort_of_le (F : Type*) [Field F] [CharZero F] [Module F W]
    (ht : s + logRootDiscr K + 6 * (1 + log (finrank ℚ K) + log (card κ)) ≤ t) :
    y ∈ span F {u ∈ T | N.IsShort t (p u)} := by
  let G := T.toAddSubgroup ⊓ N.lattice.comap p.toAddMonoidHom
  obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice (p y)
  let g : G := ⟨m • y, zsmul_mem hy m, by simpa using mem⟩
  let L := log (finrank ℚ K) + log (card κ)
  let D := 2 * exp L
  have rank : finrank ℝ E = 2 * (finrank ℚ K * card κ) := by
    simpa [Embeddings.card] using (finrank_mul_finrank ℝ ℂ E).symm
  have rank_le : finrank ℝ E ≤ D := by
    grw [rank, Nat.cast_mul, Nat.cast_mul, le_exp_log (card κ), le_exp_log (finrank ℚ K),
      ← exp_add, Nat.cast_two]
  have card_le : card κ ≤ D :=
    rank_le.trans' (mod_cast by nlinarith [finrank_pos (R := ℚ) (M := K)])
  set H := T.map p
  let f := N.conjugates.comp (p.toAddMonoidHom.comp G.subtype)
  let ρ := D * (D * exp (s + logRootDiscr K))
  have dual (c) (small : ρ * ‖c‖ ≤ D) (integer : ∀ u, ⟪c, f u⟫ ∈ 𝐙) : ⟪c, f g⟫ = 0 := by
    have norm_le : card κ * ‖c‖ ≤ exp (-(s + logRootDiscr K)) := by
      grw [card_le, exp_neg]
      simpa [ρ, D, field, mul_right_comm] using small
    have on_image : ∀ z : (N.restrict H).lattice, ⟪c, (N.restrict H).conjugates z⟫ ∈ 𝐙 :=
      fun ⟨⟨_, u, hu, rfl⟩, mem⟩ ↦ integer ⟨u, hu, mem⟩
    obtain ⟨φ, short, trace_eq⟩ := exists_isShortForm_trace_eq_inner _ on_image norm_le
    obtain ⟨φ, rfl⟩ := φ.exists_extend
    calc ⟪c, f g⟫ = Tr (φ (p (m • y))) := (trace_eq ⟨_, mem_map_of_mem (zsmul_mem hy m)⟩).symm
      _ = 0 := by simp [killed φ (by simpa [IsShortForm] using short)]
  have sum : g ∈ AddSubgroup.closure {u | ‖f u‖ ≤ 3 * (D * (2 * D ^ 2 * ρ))} :=
    f.mem_closure_of_dual rank_le (by positivity) (by positivity) dual
  have loss_le := calc 3 * (D * (2 * D ^ 2 * ρ))
    _ = exp (s + logRootDiscr K) * (192 * exp L ^ 5) := by ring
    _ ≤ exp (s + logRootDiscr K) * (exp 1 ^ 6 * exp L ^ 6) := by
      gcongr
      · grw [← exp_one_gt_d9]
        norm_num
      · exact one_le_exp (by positivity)
      · simp
    _ ≤ exp t := by
      grw [← mul_pow, ← exp_add, ← exp_nat_mul, ← exp_add, ← ht, ← add_assoc, Nat.cast_ofNat]
  let S := (span F {u ∈ T | N.IsShort t (p u)}).toAddSubgroup.comap G.subtype
  have short : {u | ‖f u‖ ≤ 3 * (D * (2 * D ^ 2 * ρ))} ⊆ S := fun ⟨u, hu, mem⟩ le ↦
    subset_span ⟨hu, N.isShort_of_norm_conjugates_le mem (le.trans loss_le)⟩
  have multiple : m • y ∈ span F {u ∈ T | N.IsShort t (p u)} := S.closure_le.2 short sum
  rwa [← Int.cast_smul_eq_zsmul F, smul_mem_iff _ (mod_cast ne)] at multiple

theorem mem_span_isShort (ht : s + (card κ + 1) * logDegreeRootDiscr K ≤ t) :
    y ∈ span K {u ∈ T | N.IsShort t (p u)} := by
  refine N.mem_span_isShort_of_le p hy killed K ?_
  grw [← ht, log_le_self (card κ).cast_nonneg, logDegreeRootDiscr]
  nlinarith [log_natCast_nonneg (finrank ℚ K), logRootDiscr_nonneg K, (card κ).cast_nonneg (α := ℝ)]

end AdelicNorm

end NumberField
