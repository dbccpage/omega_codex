import Gln.ForMathlib.CommutativeAlgebra.Localization.HomOn
import Gln.ForMathlib.Curve.FunctionField
later_mathlib

open IntermediateField Module Polynomial WithZero

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace Place

variable (P : Place k K)

variable {f g : K}

instance : P.1.IsTrivialOn k where
  eq_one := P.2.2

theorem mem_ring_iff : f ∈ P.ring ↔ P.1 f ≤ 1 := Iff.rfl

theorem valuation_intCast_le_one (n : ℤ) : P.1 (n : K) ≤ 1 :=
  P.mem_ring_iff.mp (intCast_mem _ n)

theorem valuation_eq_exp_neg_ord (hf : f ≠ 0) : P.1 f = exp (-P.ord f) :=
  P.1.apply_eq_exp_neg_ord hf

theorem ord_eq_neg_of_valuation_eq_exp {n : ℤ} (hf : P.1 f = exp n) : P.ord f = -n := by
  rw [ord, Valuation.ord, hf, log_exp]

theorem ne_zero_of_valuation_eq {n : ℤ} (hf : P.1 f = exp n) : f ≠ 0 :=
  P.1.ne_zero_iff.1 (hf.trans_ne exp_ne_zero)

theorem valuation_le_exp_iff (hf : f ≠ 0) {n : ℤ} : P.1 f ≤ exp n ↔ -n ≤ P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, exp_le_exp, neg_le]

theorem valuation_le_one_iff : P.1 f ≤ 1 ↔ 0 ≤ P.ord f := P.1.ord_nonneg_iff.symm

theorem valuation_lt_one_iff (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.ord f := (P.1.ord_pos_iff hf).symm

theorem one_lt_valuation_iff : 1 < P.1 f ↔ P.ord f < 0 := by
  simpa only [not_le] using P.valuation_le_one_iff.not

theorem valuation_eq_one_iff (hf : f ≠ 0) : P.1 f = 1 ↔ P.ord f = 0 := (P.1.ord_eq_zero_iff hf).symm

@[simp] theorem ord_zero : P.ord 0 = 0 := P.1.ord_zero

@[simp] theorem ord_one : P.ord 1 = 0 := P.1.ord_one

@[simp] theorem ord_algebraMap (a : k) : P.ord (algebraMap k K a) = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · exact (P.valuation_eq_one_iff (by simpa)).mp (P.2.2 a ha)

theorem ord_mul (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f * g) = P.ord f + P.ord g := P.1.ord_mul hf hg

@[simp] theorem ord_inv (f : K) : P.ord f⁻¹ = -P.ord f := P.1.ord_inv f

theorem ord_div (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f / g) = P.ord f - P.ord g := P.1.ord_div hf hg

@[simp] theorem ord_pow (f : K) (n : ℕ) : P.ord (f ^ n) = n * P.ord f := P.1.ord_pow f n

@[simp] theorem ord_zpow (f : K) (n : ℤ) : P.ord (f ^ n) = n * P.ord f := P.1.ord_zpow f n

theorem valuation_smul_le (a : k) (f : K) : P.1 (a • f) ≤ P.1 f := by
  grw [Algebra.smul_def, map_mul, P.mem_ring_iff.1 (P.algebraMap_mem_ring a), one_mul]

theorem ord_smul {a : k} (ha : a ≠ 0) (f : K) : P.ord (a • f) = P.ord f := by
  simp only [ord, Valuation.ord, Algebra.smul_def, map_mul, P.2.2 a ha, one_mul]

@[simp] theorem valuation_uniformizer : P.1 P.uniformizer = exp (-1) :=
  (P.2.1 (exp (-1))).choose_spec

@[simp] theorem ord_uniformizer : P.ord P.uniformizer = 1 :=
  P.ord_eq_neg_of_valuation_eq_exp P.valuation_uniformizer

theorem uniformizer_ne_zero : P.uniformizer ≠ 0 := P.ne_zero_of_valuation_eq P.valuation_uniformizer

theorem ord_sub_algebraMap_of_ord_neg (hf : P.ord f < 0) (a : k) :
    P.ord (f - algebraMap k K a) = P.ord f := by
  have dominant : P.1 (algebraMap k K a) < P.1 f :=
    lt_of_le_of_lt (P.algebraMap_mem_ring a) (P.one_lt_valuation_iff.2 hf)
  simp only [ord, Valuation.ord, P.1.map_sub_eq_of_lt_left dominant]

theorem valuation_sub_eq_one_of_ne {c c' : k} (hc : P.1 (f - algebraMap k K c) < 1) (ne : c ≠ c') :
    P.1 (f - algebraMap k K c') = 1 := by
  have unit : P.1 (algebraMap k K (c - c')) = 1 :=
    Valuation.IsTrivialOn.eq_one _ (sub_ne_zero.2 ne)
  have := P.1.map_add_eq_of_lt_right (hc.trans_eq unit.symm)
  rwa [unit, map_sub, sub_add_sub_cancel] at this

theorem valuation_mul_le_exp_iff (hg : g ≠ 0) {n : ℤ} :
    P.1 (f * g) ≤ exp n ↔ P.1 f ≤ exp (P.ord g + n) := by
  rw [map_mul, P.valuation_eq_exp_neg_ord hg, exp_neg, mul_inv_le_iff₀' exp_pos, exp_add]

theorem ord_eq_one_of_valuation_mul_eq (hf : P.1 f < 1) (hg : P.1 g ≤ 1)
    (hfg : P.1 (f * g) = exp (-1)) : P.ord f = 1 := by
  obtain ⟨hf0, hg0⟩ := mul_ne_zero_iff.mp (P.ne_zero_of_valuation_eq hfg)
  have sum_eq : P.ord f + P.ord g = 1 := P.ord_mul hf0 hg0 ▸ P.ord_eq_neg_of_valuation_eq_exp hfg
  rw [P.valuation_lt_one_iff hf0] at hf
  rw [P.valuation_le_one_iff] at hg
  omega

theorem ord_eq_zero_of_isAlgebraic (hf : IsAlgebraic k f) : P.ord f = 0 := by
  obtain rfl | hf₀ := eq_or_ne f 0
  · exact P.ord_zero
  rw [← P.valuation_eq_one_iff hf₀]
  by_contra ne_one
  exact P.1.transcendental_of_ne_one k f hf₀ ne_one hf

theorem transcendental_of_ord_ne_zero (hf : P.ord f ≠ 0) : Transcendental k f :=
  mt P.ord_eq_zero_of_isAlgebraic hf

theorem valuation_aeval_le_one (hf : P.1 f ≤ 1) (p : k[X]) : P.1 (aeval f p) ≤ 1 :=
  aeval_algebraMap_apply K (⟨f, hf⟩ : P.ring) p ▸ (aeval (⟨f, hf⟩ : P.ring) p).2

theorem valuation_eq_exp_neg_one_of_ord_eq_one {u : K} (hu : P.ord u = 1) : P.1 u = exp (-1) := by
  have hu0 : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hu
  rw [P.valuation_eq_exp_neg_ord hu0, hu]

theorem valuation_le_exp_neg_one (hf : P.1 f < 1) : P.1 f ≤ exp (-1) :=
  (lt_mul_exp_iff_le exp_ne_zero).mp (by rwa [← exp_add, neg_add_cancel, exp_zero])

theorem valuation_div_le_one_of_ord_eq_one {u : K} (hu : P.ord u = 1) (hf : P.1 f < 1) :
    P.1 (f / u) ≤ 1 := by
  rw [map_div₀, P.valuation_eq_exp_neg_one_of_ord_eq_one hu]
  exact div_le_one_of_le₀ (P.valuation_le_exp_neg_one hf) zero_le

theorem valuation_aeval_of_one_lt (hf : 1 < P.1 f) {p : k[X]} (hp : p ≠ 0) :
    P.1 (aeval f p) = P.1 f ^ p.natDegree :=
  valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X f hf hp

instance : P.1.IsNontrivial := ⟨P.uniformizer, by simp, by simp⟩

theorem ring_ne_top : P.ring ≠ ⊤ := P.1.valuationSubring_eq_top_iff.not_left.2 inferInstance

instance : IsDiscreteValuationRing P.ring := P.1.valuationSubring_isDiscreteValuationRing

theorem eq_of_ring_le {P Q : Place k K} (hPQ : P.ring ≤ Q.ring) : P = Q := by
  have equiv : P.1.IsEquiv Q.1 := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (ValuationSubring.eq_of_le_of_ne_top P.ring hPQ Q.ring_ne_top)
  exact Subtype.ext (equiv.eq_of_ord_eq_one P.ord_uniformizer Q.ord_uniformizer)

theorem maximalIdeal_eq_span {u : P.ring} (hu : P.ord u = 1) :
    IsLocalRing.maximalIdeal P.ring = Ideal.span {u} :=
  Valuation.IsUniformizer.is_generator (v := P.1) <| by
    simp [Valuation.IsUniformizer.iff, P.valuation_eq_exp_neg_one_of_ord_eq_one hu,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective P.2.1]

theorem residue_eq_zero_iff (f : P.ring) : IsLocalRing.residue P.ring f = 0 ↔ P.1 f < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact P.1.mem_maximalIdeal_iff

theorem algebraMap_eq_residue_iff (a : k) (f : P.ring) :
    algebraMap k P.ResidueField a = IsLocalRing.residue P.ring f ↔
      P.1 (f - algebraMap k K a) < 1 := by
  rw [eq_comm, ← sub_eq_zero]
  exact P.residue_eq_zero_iff (f - algebraMap k P.ring a)

theorem deg_eq_one_iff : P.deg = 1 ↔ ∀ f, P.1 f ≤ 1 → ∃ a, P.1 (f - algebraMap k K a) < 1 := by
  rw [deg, Algebra.finrank_eq_one_iff_bijective_algebraMap, Function.Bijective,
    and_iff_right (algebraMap k P.ResidueField).injective, Function.Surjective,
    IsLocalRing.residue_surjective.forall]
  simp only [algebraMap_eq_residue_iff, Subtype.forall, mem_ring_iff]

@[simp] theorem mem_polesLE {P : Place k K} {n : ℤ} : f ∈ P.polesLE n ↔ P.1 f ≤ exp n := .rfl

theorem value_eq_of_valuation_sub_lt_one {a : k} (ha : P.1 (f - algebraMap k K a) < 1) :
    P.value f = a := by
  let π := (P.polesLE (-1)).mkQ
  have injective : (π ∘ₗ Algebra.linearMap k K).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c zero ↦ ?_
    by_contra ne
    simp [π, P.2.2 c ne] at zero
  have same : π f = π (algebraMap k K a) :=
    (Submodule.Quotient.eq _).2 (P.valuation_le_exp_neg_one ha)
  rw [value, LinearMap.comp_apply, same]
  exact LinearMap.leftInverse_apply_of_inj injective a

theorem valuation_lt_one_iff_of_valuation_sub_lt_one {a : k}
    (ha : P.1 (f - algebraMap k K a) < 1) : P.1 f < 1 ↔ a = 0 := by
  refine ⟨fun hf ↦ by_contra fun ne ↦ hf.ne ?_, fun a_eq_zero ↦ by simpa [a_eq_zero] using ha⟩
  simpa using P.valuation_sub_eq_one_of_ne ha ne

@[simp] theorem value_algebraMap (a : k) : P.value (algebraMap k K a) = a :=
  P.value_eq_of_valuation_sub_lt_one (by simp)

variable (hP : P.deg = 1)
include hP

theorem isIntegrallyClosedIn_of_deg_eq_one : IsIntegrallyClosedIn k K := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k K).injective, fun {f} hf ↦ ?_⟩
  have regular : P.1 f ≤ 1 :=
    P.valuation_le_one_iff.mpr (P.ord_eq_zero_of_isAlgebraic hf.isAlgebraic).ge
  obtain ⟨a, vanishes⟩ := P.deg_eq_one_iff.mp hP f regular
  have ord_eq : P.ord (f - algebraMap k K a) = 0 :=
    P.ord_eq_zero_of_isAlgebraic (hf.sub isIntegral_algebraMap).isAlgebraic
  refine ⟨a, ?_⟩
  by_contra! hne
  exact ((P.valuation_lt_one_iff (sub_ne_zero.mpr hne.symm)).mp vanishes).ne' ord_eq

theorem valuation_sub_value_lt_one (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k K (P.value f)) < 1 := by
  obtain ⟨a, vanishes⟩ := P.deg_eq_one_iff.mp hP f hf
  rwa [P.value_eq_of_valuation_sub_lt_one vanishes]

theorem value_eq_zero_iff (hf : P.1 f ≤ 1) : P.value f = 0 ↔ P.1 f < 1 :=
  (P.valuation_lt_one_iff_of_valuation_sub_lt_one (P.valuation_sub_value_lt_one hP hf)).symm

theorem isAlgHomOn_value : IsAlgHomOn k P.value P.ring := by
  let e : k ≃ₐ[k] P.ResidueField :=
    .ofBijective (Algebra.ofId k _) (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hP)
  have value_eq (f : P.ring) : P.value f = e.symm (IsLocalRing.residue P.ring f) :=
    P.value_eq_of_valuation_sub_lt_one ((P.algebraMap_eq_residue_iff _ f).1 (e.apply_symm_apply _))
  exact ⟨.of_ringHom (e.symm.toRingHom.comp (IsLocalRing.residue P.ring)) value_eq,
    P.algebraMap_mem_ring, P.value_algebraMap⟩

theorem value_mul (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) : P.value (f * g) = P.value f * P.value g :=
  (P.isAlgHomOn_value hP).map_mul hf hg

theorem value_ne_zero (hf : P.1 f = 1) : P.value f ≠ 0 :=
  (P.value_eq_zero_iff hP hf.le).not.2 hf.not_lt

end Place

theorem mem_regularOn {S : Set (Place k K)} {f : K} : f ∈ regularOn k S ↔ ∀ P ∈ S, P.1 f ≤ 1 :=
  Iff.rfl

end Curve
