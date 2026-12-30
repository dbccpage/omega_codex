import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNorm
section

open scoped WithZeroTopology
open WithZero Polynomial DefiniteUnitaryGroup

namespace UnitaryTraceComparison.LandherrPencil

theorem fin_form {F : Type} [Field F] [Finite F] {T N c : F} (hD : T ^ 2 - 4 * N ≠ 0) :
    ∃ x y : F, x ^ 2 + T * x * y + N * y ^ 2 = c := by
  have := Fintype.ofFinite F
  by_cases h2 : ringChar F = 2
  · obtain ⟨x, hx⟩ := FiniteField.isSquare_of_char_two h2 c
    exact ⟨x, 0, by rw [hx]; ring⟩
  have h2' : (2 : F) ≠ 0 := Ring.two_ne_zero h2
  obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic (R := F) (f := X ^ 2)
    (g := C (-(T ^ 2 - 4 * N)) * X ^ 2 + C 0 * X + C (-4 * c)) (degree_X_pow 2)
    (degree_quadratic (neg_ne_zero.2 hD)) (FiniteField.odd_card_of_char_ne_two h2)
  refine ⟨(a - T * b) / 2, b, ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
  field_simp
  linear_combination h

variable {k : Type} [Field k] [Valued k ℤᵐ⁰]
  (hc : IsCompact {x : k | Valued.v x ≤ 1}) (hcv : Continuous (Valued.v : k → ℤᵐ⁰))
  (hf : Finite (IsLocalRing.ResidueField (Valued.v : Valuation k ℤᵐ⁰).valuationSubring))

theorem v4 : Valued.v (4 : k) ≤ 1 := (natCast_mem (Valued.v : Valuation k _).integer 4 :)
theorem v2 : Valued.v (2 : k) ≤ 1 := (natCast_mem (Valued.v : Valuation k _).integer 2 :)

include hc hcv in
theorem hens {a b c x₀ : k} (ha : Valued.v a ≤ 1) (hx₀ : Valued.v x₀ ≤ 1)
    (h0 : Valued.v (a * x₀ ^ 2 + b * x₀ + c) < 1) (h1 : Valued.v (2 * a * x₀ + b) = 1) :
    ∃ x, a * x ^ 2 + b * x + c = 0 := by
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn ⟨0, by simp⟩
    (f := fun x => Valued.v (a * x ^ 2 + b * x + c)) (hcv.comp (by fun_prop)).continuousOn
  have h2 : Valued.v (a * x ^ 2 + b * x + c) < 1 := lt_of_le_of_lt (hm hx₀) h0
  have h4 : ∀ z : k, Valued.v z < 1 → Valued.v (4 * a * z) < 1 := fun z hz => by
    rw [map_mul, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one' v4 ha) zero_le hz
  have h3 : Valued.v (2 * a * x + b) = 1 := by
    have e : (2 * a * x + b) ^ 2 = (2 * a * x₀ + b) ^ 2 +
      (4 * a * (a * x ^ 2 + b * x + c) - 4 * a * (a * x₀ ^ 2 + b * x₀ + c)) := by ring
    have : Valued.v ((2 * a * x + b) ^ 2) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_left, map_pow, h1, one_pow]
      rw [map_pow, h1, one_pow]
      exact Valuation.map_sub_lt _ (h4 _ h2) (h4 _ h0)
    rwa [map_pow, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
  refine ⟨x, ?_⟩
  by_contra hn
  set f := a * x ^ 2 + b * x + c with hf
  set g := 2 * a * x + b with hg
  have g0 : g ≠ 0 := by rintro h; simp [h] at h3
  have hv : Valued.v (f / g) = Valued.v f := by rw [map_div₀, h3, div_one]
  have h5 := hm (a := x - f / g) (Valuation.map_sub_le _ hx (hv.trans_lt h2).le)
  have e : a * (x - f / g) ^ 2 + b * (x - f / g) + c = a * (f / g) * (f / g) := by
    have : g * (f / g) = f := by field_simp
    linear_combination -this - hf + (f / g) * hg
  simp only [Set.mem_ofPred_eq] at h5
  rw [e, map_mul, map_mul, hv] at h5
  have h6 : Valued.v f ≠ 0 := by simpa using hn
  rw [le_mul_iff_one_le_left (zero_lt_iff.2 h6)] at h5
  exact (mul_lt_one_of_nonneg_of_lt_one_right ha zero_le h2).not_ge h5

include hc hcv hf in
theorem unit_form {T N c : k} (hT : Valued.v T ≤ 1) (hN : Valued.v N ≤ 1)
    (hD : Valued.v (T ^ 2 - 4 * N) = 1) (h1 : Valued.v c = 1) :
    ∃ x y : k, x ^ 2 + T * x * y + N * y ^ 2 = c := by
  let O := (Valued.v : Valuation k ℤᵐ⁰).valuationSubring
  let r := IsLocalRing.residue O
  let T' : O := ⟨T, hT⟩
  let N' : O := ⟨N, hN⟩
  let c' : O := ⟨c, h1.le⟩
  have hD' : r T' ^ 2 - 4 * r N' ≠ 0 := fun h => hD.not_lt
    ((res_zero (T' ^ 2 - 4 * N')).1 (by rw [← h]; simp [r, O, map_ofNat]))
  have hc' : r c' ≠ 0 := fun h => h1.not_lt ((res_zero c').1 h)
  obtain ⟨x, y, h⟩ := fin_form (c := r c') hD'
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
  have h0 : Valued.v (x.1 ^ 2 + T * x * y + N * y ^ 2 - c) < 1 :=
    (res_zero (x ^ 2 + T' * x * y + N' * y ^ 2 - c')).1 (by rw [map_sub, ← h]; simp [r, O])
  have un : ∀ z : O, r z ≠ 0 → Valued.v z.1 = 1 := fun z hz =>
    le_antisymm z.2 (not_lt.1 fun h => hz ((res_zero z).2 h))
  by_cases e : r (2 * 1 * x + T' * y) = 0
  · have e' : r (2 * N' * y + T' * x) ≠ 0 := fun e' => by
      simp only [map_add, map_mul, map_ofNat, map_one] at e e'
      have hy : r y = 0 := (mul_eq_zero.1 (by linear_combination r T' * e - 2 * e')).resolve_left hD'
      have hx : r x = 0 := (mul_eq_zero.1 (by linear_combination r T' * e' - 2 * r N' * e)).resolve_left hD'
      apply hc'; rw [← h]; change r x ^ 2 + r T' * r x * r y + r N' * r y ^ 2 = 0; simp [hx, hy]
    obtain ⟨z, hz⟩ := hens hc hcv (b := T * x) (c := x ^ 2 - c) hN y.2 (by convert h0 using 2; ring) (un _ e')
    exact ⟨x, z, by linear_combination hz⟩
  · obtain ⟨z, hz⟩ := hens hc hcv (a := 1) (b := T * y) (c := N * y ^ 2 - c) (by simp) x.2
      (by convert h0 using 2; ring) (un _ e)
    exact ⟨z, y, by linear_combination hz⟩

include hc hcv in
theorem split_form {T N c : k} (hN : Valued.v N < 1) (hD : Valued.v (T ^ 2 - 4 * N) = 1) :
    ∃ x y : k, x ^ 2 + T * x * y + N * y ^ 2 = c := by
  have hT : Valued.v T = 1 := by
    have : Valued.v (T ^ 2) = 1 := by
      rw [← sub_add_cancel (T ^ 2) (4 * N), Valuation.map_add_eq_of_lt_left, hD]
      rw [hD, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right v4 zero_le hN
    rwa [map_pow, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
  obtain ⟨r, hr⟩ := hens hc hcv (a := 1) (b := -T) (c := N) (x₀ := 0) (by simp) (by simp)
    (by simpa using hN) (by simpa using hT)
  have h : T - 2 * r ≠ 0 := fun h => by
    have : T ^ 2 - 4 * N = 0 := by linear_combination (T - 2 * r) * h - 4 * hr
    simp [this] at hD
  obtain ⟨y, hy⟩ : ∃ y, (T - 2 * r) * y = c - 1 := ⟨(c - 1) / (T - 2 * r), by field_simp⟩
  exact ⟨1 - r * y, y, by linear_combination hy + y ^ 2 * hr⟩

end UnitaryTraceComparison.LandherrPencil
end
section

open scoped NumberField TensorProduct ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.LandherrPencil

theorem quad_norm {L R : Type} [CommRing L] [CommRing R] [Algebra L R] (e : Module.Basis (Fin 2) L R)
    {T N : L} (h0 : e 0 = 1) (h1 : e 1 * e 1 = (-N) • e 0 + T • e 1) (x y : L) :
    Algebra.norm L (x • e 0 + y • e 1) = x ^ 2 + T * x * y + N * y ^ 2 := by
  have a : (x • e 0 + y • e 1) * e 0 = x • e 0 + y • e 1 := by rw [h0, mul_one]
  have b : (x • e 0 + y • e 1) * e 1 = (-(N * y)) • e 0 + (x + T * y) • e 1 := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, h1, show e 0 * e 1 = e 1 by rw [h0, one_mul]]
    module
  rw [Algebra.norm_eq_matrix_det e, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, a, b]
  simp; ring

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem v_star (w : Pl E) (x : E) : w.valuation E (star x) = (conjPlace E w).valuation E x := val_cPl w x

theorem theta (C : AdConj E) (w : Pl E) (hu : conjPlace E w = w → IsUnramifiedOverRat w) : ∃ θ : E, w.valuation E θ ≤ 1 ∧
    w.valuation E (star θ) ≤ 1 ∧ w.valuation E (star θ - θ) = 1 ∧
    (conjPlace E w ≠ w → w.valuation E θ < 1) := by
  by_cases hw : conjPlace E w = w
  · let _ := placeCompletionStarRing C hw
    obtain ⟨p, -, hp⟩ := hu hw
    rw [← v_alg, map_natCast] at hp
    have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
    have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
      Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
    obtain ⟨a, ha, ha'⟩ := exists_moved C hw
    obtain ⟨b, hb, hb'⟩ := res_ne hv (star_natCast p) hp hf ha ha'
    obtain ⟨t, ht⟩ := approx_int w b hb
    refine ⟨t, w.valuation_le_one t, by rw [v_star, hw]; exact w.valuation_le_one t, ?_, fun h => (h hw).elim⟩
    rw [← v_alg, map_sub, ← cw_algebraMap_eq_algebraMap_star C hw]
    change Valued.v (star (algebraMap E (Ew E w) t) - _) = 1
    set s := algebraMap E (Ew E w) t
    rw [show star s - s = star b - b + (star (s - b) - (s - b)) by rw [star_sub]; ring,
      Valuation.map_add_eq_of_lt_left, hb']
    rw [hb']
    exact Valuation.map_sub_lt _ (by rwa [hv]) ht
  · obtain ⟨t, h1, h2⟩ : ∃ t ∈ w.asIdeal, t ∉ (conjPlace E w).asIdeal := by
      by_contra! h
      exact hw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le (conjPlace E w).isPrime.ne_top h).symm)
    have a : w.valuation E (t : E) < 1 := (w.valuation_lt_one_iff_mem t).2 h1
    have b : w.valuation E (star (t : E)) = 1 := by
      rw [v_star]
      exact le_antisymm ((conjPlace E w).valuation_le_one t)
        (not_lt.1 fun h => h2 (((conjPlace E w).valuation_lt_one_iff_mem t).1 h))
    exact ⟨t, a.le, b.le, by rw [Valuation.map_sub_eq_of_lt_left _ (b ▸ a), b], fun _ => a⟩

theorem under (K : Type) {M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (u : Pl K) (U : Pl M) (h : U.asIdeal.LiesOver u.asIdeal) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x, U.valuation M (algebraMap K M x) = u.valuation K x ^ e :=
  ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver U.asIdeal u.ne_bot,
    fun x => (HeightOneSpectrum.valuation_liesOver M u U x).symm⟩

variable {M : Type} [Field M] [NumberField M] [StarRing M]
variable (M) in
def fx : Subfield M where
  carrier := {x | star x = x}
  one_mem' := star_one M
  zero_mem' := star_zero M
  mul_mem' {x y} (a : star x = x) (b : star y = y) := show star _ = _ by rw [star_mul', a, b]
  add_mem' {x y} (a : star x = x) (b : star y = y) := show star _ = _ by rw [star_add, a, b]
  neg_mem' {x} (a : star x = x) := show star _ = _ by rw [star_neg, a]
  inv_mem' x (a : star x = x) := show star _ = _ by rw [star_inv₀, a]

def tr (θ : M) : fx M := ⟨θ + star θ, show star _ = _ by simp [add_comm]⟩
def nm (θ : M) : fx M := ⟨θ * star θ, show star _ = _ by simp [mul_comm]⟩

theorem bas {θ : M} (h : star θ - θ ≠ 0) : ∃ e : Module.Basis (Fin 2) (fx M) M, e 0 = 1 ∧ e 1 = θ := by
  refine ⟨Module.Basis.mk (v := ![1, θ]) (LinearIndependent.pair_iff.2 fun s t e => ?_) fun m _ => ?_,
    by simp, by simp⟩
  · have e' := congrArg star e
    simp only [Subfield.smul_def, smul_eq_mul, star_add, star_mul', star_one, star_zero,
      show star (s : M) = s from s.2, show star (t : M) = t from t.2] at e e'
    have ht : (t : M) = 0 := (mul_eq_zero.1 (by linear_combination e' - e)).resolve_right h
    exact ⟨Subtype.ext (by simpa [ht] using e), Subtype.ext ht⟩
  · have h' : θ - star θ ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
      Submodule.mem_span_pair]
    refine ⟨⟨(m * star θ - star m * θ) / (star θ - θ), show star _ = _ from ?_⟩,
      ⟨(star m - m) / (star θ - θ), show star _ = _ from ?_⟩, ?_⟩
    · simp only [star_div₀, star_sub, star_mul', star_star]; field_simp; ring
    · simp only [star_div₀, star_sub, star_star]; field_simp; ring
    · simp only [Subfield.smul_def, smul_eq_mul]; field_simp; ring

theorem bas_mul {θ : M} {e : Module.Basis (Fin 2) (fx M) M} (h0 : e 0 = 1) (h1 : e 1 = θ) :
    e 1 * e 1 = (-nm θ) • e 0 + tr θ • e 1 := by
  simp only [h0, h1, Subfield.smul_def, smul_eq_mul, nm, tr, Subfield.coe_neg]; ring

theorem norm_represented_by_binaryForm {θ : M} (h : star θ - θ ≠ 0) (β : M) :
    (∃ x y : fx M, x ^ 2 + tr θ * x * y + nm θ * y ^ 2 = nm β) ∧ Algebra.norm (fx M) β = nm β := by
  obtain ⟨e, h0, h1⟩ := bas h
  have := e.sum_repr β
  rw [Fin.sum_univ_two] at this
  generalize e.repr β 0 = x at this
  generalize e.repr β 1 = y at this
  have a : x ^ 2 + tr θ * x * y + nm θ * y ^ 2 = nm β := Subtype.ext (by
    rw [← this]
    simp [h0, h1, Subfield.smul_def, nm, tr, show star (x : M) = x from x.2, show star (y : M) = y from y.2]
    ring)
  exact ⟨⟨x, y, a⟩, by rw [← a, ← this, quad_norm e h0 (bas_mul h0 h1)]⟩

theorem exists_norm_tensor_eq_binaryForm {θ : M} (h : star θ - θ ≠ 0) (L : Type) [Field L] [Algebra (fx M) L] (x y : L) :
    ∃ z : L ⊗[fx M] M, Algebra.norm L z =
      x ^ 2 + algebraMap _ L (tr θ) * x * y + algebraMap _ L (nm θ) * y ^ 2 := by
  obtain ⟨e, h0, h1⟩ := bas h
  refine ⟨_, quad_norm (e.baseChange L) (by simp [h0, Algebra.TensorProduct.one_def]) ?_ x y⟩
  simp only [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, bas_mul h0 h1, mul_one,
    TensorProduct.tmul_add, TensorProduct.tmul_smul, ← map_neg, algebraMap_smul]

theorem hasse2 [Algebra E M] [StarModule E M] (C : AdConj E) (unr : ∀ w : Pl E, conjPlace E w = w → IsUnramifiedOverRat w)
    {a : M} (ha : star a = a) (h0 : a ≠ 0) (hpos : ∀ φ : M →+* ℂ, 0 < φ a)
    (hval : ∀ (w : Pl E) (V : Valuation M ℤᵐ⁰) (e : ℕ), e ≠ 0 → conjPlace E w = w →
      (∀ x, V (algebraMap E M x) = w.valuation E x ^ e) → ∃ β : M, V a = V (β * star β)) :
    ∃ y : M, a = star y * y := by
  have hs : ∀ x, algebraMap E M (star x) = star (algebraMap E M x) := algebraMap_star_comm
  obtain ⟨δ, hδ⟩ : ∃ δ : M, star δ - δ ≠ 0 := by
    by_contra! h
    refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => (algebraMap E M).injective ?_)
    exact (hs e).trans (sub_eq_zero.1 (h _))
  obtain ⟨e, -, -⟩ := bas hδ
  have : Algebra.IsQuadraticExtension (fx M) M := ⟨by simpa using Module.finrank_eq_card_basis e⟩
  have : NumberField (fx M) := inferInstance
  refine (ClassFieldsTheory.hasseNorm (fx M) M inferInstance ⟨a, ha⟩ (fun h => h0 (congrArg Subtype.val h))
    (fun u => ?_) fun φ => ?_).elim fun y hy => ?_
  rotate_right
  · rw [(norm_represented_by_binaryForm hδ y).2] at hy
    exact ⟨y, by rw [mul_comm]; exact (congrArg Subtype.val hy).symm⟩
  · have := u.isMaximal
    obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) u.asIdeal
    let U : Pl M := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot P⟩
    obtain ⟨e₁, n₁, k₁⟩ := under (fx M) u U hl
    obtain ⟨e₂, n₂, k₂⟩ := under E (U.under (𝓞 E)) U ⟨rfl⟩
    set w := U.under (𝓞 E)
    set V := U.valuation M
    obtain ⟨t, t1, t2, t3, t4⟩ := theta C w (unr w)
    set θ := algebraMap E M t with hθ
    have a1 : V θ ≤ 1 := by rw [k₂]; exact pow_le_one' t1 _
    have a2 : V (star θ) ≤ 1 := by rw [← hs, k₂]; exact pow_le_one' t2 _
    have a3 : V (star θ - θ) = 1 := by rw [← hs, ← map_sub, k₂, t3, one_pow]
    have a4 : star θ - θ ≠ 0 := fun h => by simp [h] at a3
    have le : ∀ x : fx M, V x ≤ 1 → Valued.v (algebraMap _ (Ew (fx M) u) x) ≤ 1 := fun x h => by
      rw [v_alg, ← pow_le_one_iff n₁, ← k₁]; exact h
    have eq : ∀ x : fx M, V x = 1 → Valued.v (algebraMap _ (Ew (fx M) u) x) = 1 := fun x h => by
      rw [v_alg, ← pow_eq_one_iff_of_nonneg zero_le n₁, ← k₁]; exact h
    have hD := eq (tr θ ^ 2 - 4 * nm θ) (by
      rw [show ((tr θ ^ 2 - 4 * nm θ : fx M) : M) = (star θ - θ) ^ 2 by
        change (θ + star θ) ^ 2 - 4 * (θ * star θ) = _; ring, map_pow, a3, one_pow])
    rw [map_sub, map_pow, map_mul, map_ofNat] at hD
    have hcv := Valued.continuous_valuation_of_surjective (u.valuedAdicCompletion_surjective (fx M))
    suffices h : ∃ x y : Ew (fx M) u, x ^ 2 + algebraMap _ _ (tr θ) * x * y + algebraMap _ _ (nm θ) * y ^ 2 =
        algebraMap (fx M) _ ⟨a, ha⟩ by
      obtain ⟨x, y, h⟩ := h
      exact h ▸ exists_norm_tensor_eq_binaryForm a4 _ x y
    by_cases hw : conjPlace E w = w
    · obtain ⟨β, hβ⟩ := hval w V e₂ n₂ hw k₂
      have b0 : V (β * star β) ≠ 0 := by rw [← hβ]; simpa using h0
      have b1 : nm β ≠ 0 := fun h => b0 (by rw [show β * star β = 0 from congrArg Subtype.val h, map_zero])
      obtain ⟨x, y, h⟩ := unit_form (int_cpt u) hcv
        (Nat.finite_of_card_ne_zero ((card_res u).trans_ne (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)))
        (le (tr θ) (Valuation.map_add_le _ a1 a2)) (le (nm θ) (by
          change V (_ * _) ≤ 1; rw [map_mul]; exact mul_le_one' a1 a2)) hD
        (eq (⟨a, ha⟩ / nm β) (by change V (a / (β * star β)) = 1; rw [map_div₀, hβ, div_self b0]))
      obtain ⟨x', y', h'⟩ := (norm_represented_by_binaryForm a4 β).1
      have h'' := congrArg (algebraMap _ (Ew (fx M) u)) h'
      simp only [map_add, map_mul, map_pow] at h''
      rw [← div_mul_cancel₀ (⟨a, ha⟩ : fx M) b1, map_mul, ← h, ← h'']
      generalize algebraMap _ (Ew (fx M) u) x' = x'
      generalize algebraMap _ (Ew (fx M) u) y' = y'
      exact ⟨x * x' - algebraMap _ _ (nm θ) * y * y', x * y' + y * x' + algebraMap _ _ (tr θ) * y * y', by ring⟩
    · refine split_form (int_cpt u) hcv ?_ hD
      rw [v_alg, ← pow_lt_one_iff n₁, ← k₁]
      change V (_ * _) < 1
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (by rw [k₂]; exact pow_lt_one' (t4 hw) n₂) a2
  · let _ := φ.toAlgebra
    let _ := (Complex.ofRealHom.comp φ).toAlgebra
    let χ : M →ₐ[fx M] ℂ := IsAlgClosed.lift
    have h := hpos χ
    have e : (χ : M →+* ℂ) a = (φ ⟨a, ha⟩ : ℂ) := χ.commutes ⟨a, ha⟩
    rw [e, Complex.zero_lt_real] at h
    obtain ⟨z, hz⟩ := exists_norm_tensor_eq_binaryForm hδ ℝ √(φ ⟨a, ha⟩) 0
    exact ⟨z, by rw [hz]; simp [Real.sq_sqrt h.le]⟩

end UnitaryTraceComparison.LandherrPencil
end
