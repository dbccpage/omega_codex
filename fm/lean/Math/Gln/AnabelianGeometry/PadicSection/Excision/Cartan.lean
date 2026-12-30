import Gln.AnabelianGeometry.PadicSection.Excision.Connected
import Gln.AnabelianGeometry.PadicSection.Excision.Laurent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

namespace Cartan
variable {r : ℝ≥0} {t : X.Ω} [Algebra ℚ_[p] X.Ω] [IsScalarTower ℚ_[p] X.k X.Ω]

def point (v : Extension p X.Ω) : BerkovichPoint X where
  toFun f := v.1 f
  map_padic a := by rw [← IsScalarTower.algebraMap_apply, v.2]; rfl
  map_inv h := by rw [map_inv₀, ENNReal.coe_inv (v.1.ne_zero_iff.2 h)]
  map_add_le f g := by exact_mod_cast v.1.map_add f g
  map_mul _ _ := by simp

@[simp] theorem point_apply (v : Extension p X.Ω) (f : X.Ω) : point v f = v.1 f := rfl

theorem exists_extension (x : BerkovichPoint X) {L : Type} [Field L] [Algebra ℚ_[p] L]
    (φ : L →ₐ[ℚ_[p]] X.Ω) (h : ∀ f, x (φ f) ≠ ∞) : ∃ v : Extension p L, ∀ f, v.1 f = x (φ f) := by
  choose v hv using fun f => show ∃ c : ℝ≥0, c = x (φ f) from ⟨_, ENNReal.coe_toNNReal (h f)⟩
  refine ⟨⟨{
    toFun := v
    map_zero' := by simpa using hv 0
    map_one' := by simpa using hv 1
    map_mul' f g := ENNReal.coe_injective (by simp [hv, x.map_mul (h f) (h g)])
    map_add_le_max' f g := ENNReal.coe_le_coe.1 (by simpa [hv] using x.map_add_le (φ f) (φ g)) },
    fun c => ENNReal.coe_injective ((hv _).trans ?_)⟩, hv⟩
  rw [φ.commutes, IsScalarTower.algebraMap_apply ℚ_[p] X.k, x.map_padic]
  rfl

theorem exists_point_eq (hr : IsIrrationalRadius p r) {x : BerkovichPoint X} (hx : x t = r) :
    ∃ v, point v = x := by
  suffices h : ∀ f, x f ≠ ∞ from
    (exists_extension x (.id _ _) h).imp fun v hv => BerkovichPoint.ext (funext hv)
  intro f hf
  let w : ValuationSubring X.Ω := x.ring.ofLE
    { carrier := {f | x f ≠ ∞}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by simp
      add_mem' hf hg := ne_top_of_le_ne_top (max_ne_top hf hg) (x.map_add_le _ _)
      mul_mem' hf hg := (x.map_mul hf hg).trans_ne (ENNReal.mul_ne_top hf hg) }
    fun _ h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hw : IsPlace X.k w := ⟨fun h => (show f ∈ w from h ▸ ValuationSubring.mem_top f) hf,
    fun a => x.ne_top_of_isAlgebraic (isAlgebraic_algebraMap a)⟩
  obtain ⟨a, ha, h⟩ := exists_value hw (f := t) (hx.trans_ne ENNReal.coe_ne_top)
  have zero : x (t - a) = 0 := by
    by_cases h0 : t - a = 0
    · simp [h0]
    · exact ENNReal.inv_eq_top.1 <| (x.map_inv h0).symm.trans <|
        not_not.1 ((w.mem_nonunits_iff_or.1 h).resolve_left h0)
  have size : x a = r := by
    rw [← add_sub_cancel t a, x.map_add_eq_of_lt, hx]
    simpa [x.map_sub_comm a, zero, hx] using hr.1.pos
  obtain ⟨v, hv⟩ := exists_extension x (algebraicClosure ℚ_[p] X.Ω).val fun c =>
    x.ne_top_of_isAlgebraic ((mem_algebraicClosure_iff.1 c.2).tower_top X.k)
  exact transcendental_of_irrational hr (v := v) (ENNReal.coe_injective
    ((hv ⟨a, mem_algebraicClosure_iff.2 (ha.restrictScalars ℚ_[p])⟩).trans size))
    (Algebra.IsAlgebraic.isAlgebraic _)

theorem eq_zero_of_forall_extension (v₀ : Extension p X.Ω) (Φ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (f g : X.Ω)
    (hΦ : Continuous fun x : BerkovichPoint X => Φ (x f) (x g))
    (h : ∀ v : Extension p X.Ω, Φ (v.1 f) (v.1 g) = 0) (x : BerkovichPoint X) : Φ (x f) (x g) = 0 := by
  let S : Set ℝ≥0∞ := insert ∞ ((↑) '' insert 0
    (Set.range fun q : ℕ × ℤ => ((p : ℝ≥0) ^ q.2) ^ (q.1 : ℝ)⁻¹))
  have hS : S.Countable := (((Set.countable_range _).insert _).image _).insert _
  have mem {y : BerkovichPoint X} (hy : ¬ ∃ v, point v = y) (f : X.Ω) : y f ∈ S := by
    cases e : y f with
    | top => exact .inl rfl
    | coe r =>
      refine .inr ⟨r, by_contra fun hr => hy (exists_point_eq ⟨fun h => hr (.inl h), ?_⟩ e), rfl⟩
      exact fun n m hn h => hr (.inr ⟨(n, m), by simp only [← h, NNReal.pow_rpow_inv_natCast _ hn]⟩)
  let _ := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  refine (((hS.image2 hS Φ).insert 0).isTotallyDisconnected _ (Set.range_subset_iff.2 fun y => ?_)
    (isPreconnected_range hΦ) ⟨x, rfl⟩ ⟨point v₀, h v₀⟩)
  by_cases hy : ∃ v, point v = y
  · obtain ⟨v, rfl⟩ := hy
    exact .inl (h v)
  · exact .inr (Set.mem_image2_of_mem (mem hy f) (mem hy g))

theorem le_inside (hr : IsIrrationalRadius p r) (v₀ : Extension p X.Ω) {f : X.Ω} {δ : ℝ≥0}
    (h : ∀ v : Extension p X.Ω, v.1 t ≤ r → v.1 f ≤ δ) {x : BerkovichPoint X} (hx : x t ≤ r) : x f ≤ δ := by
  obtain lt | e := hx.lt_or_eq
  · simpa [tsub_eq_zero_iff_le, lt.not_ge] using
      eq_zero_of_forall_extension v₀ (fun a b => min (r - a) (b - δ)) t f
        ((ENNReal.continuous_nnreal_sub.comp (BerkovichPoint.continuous_apply t)).min
          ((ENNReal.continuous_sub_right _).comp (BerkovichPoint.continuous_apply f)))
        (fun v => by simpa [tsub_eq_zero_iff_le] using (le_total r (v.1 t)).imp_right (h v)) x
  · obtain ⟨v, rfl⟩ := exists_point_eq hr e
    exact ENNReal.coe_le_coe.2 (h v (ENNReal.coe_le_coe.1 hx))

theorem le_outside (hr : IsIrrationalRadius p r) (v₀ : Extension p X.Ω) {f : X.Ω} {δ : ℝ≥0}
    (h : ∀ v : Extension p X.Ω, r ≤ v.1 t → v.1 f ≤ δ) {x : BerkovichPoint X} (hx : r ≤ x t) : x f ≤ δ := by
  obtain lt | e := hx.lt_or_eq
  · simpa [tsub_eq_zero_iff_le, lt.not_ge] using
      eq_zero_of_forall_extension v₀ (fun a b => min (a - r) (b - δ)) t f
        (((ENNReal.continuous_sub_right _).comp (BerkovichPoint.continuous_apply t)).min
          ((ENNReal.continuous_sub_right _).comp (BerkovichPoint.continuous_apply f)))
        (fun v => by simpa [tsub_eq_zero_iff_le] using (le_total (v.1 t) r).imp_right (h v)) x
  · obtain ⟨v, rfl⟩ := exists_point_eq hr e.symm
    exact ENNReal.coe_le_coe.2 (h v (ENNReal.coe_le_coe.1 hx))

theorem exists_max (hr : IsIrrationalRadius p r) {v₀ : Extension p X.Ω} (h₀ : v₀.1 t = r) (f : X.Ω) :
    ∃ w : Extension p X.Ω, w.1 t = r ∧ ∀ v : Extension p X.Ω, v.1 t = r → v.1 f ≤ w.1 f := by
  obtain ⟨x, hx, max⟩ := (isClosed_eq (BerkovichPoint.continuous_apply t) continuous_const).isCompact
    |>.exists_isMaxOn ⟨point v₀, ENNReal.coe_inj.2 h₀⟩ (BerkovichPoint.continuous_apply f).continuousOn
  obtain ⟨w, rfl⟩ := exists_point_eq hr hx
  exact ⟨w, ENNReal.coe_inj.1 hx, fun v hv =>
    ENNReal.coe_le_coe.1 (isMaxOn_iff.1 max (point v) (ENNReal.coe_inj.2 hv))⟩

theorem isGalois_adjoin (ht : Transcendental ℚ_[p] t) : IsGalois ℚ_[p]⟮t⟯ X.Ω := by
  obtain ⟨u, -, hu⟩ := X.isCurve.finite
  have : Algebra.IsAlgebraic (Algebra.adjoin X.k {u}) X.F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have free : AlgebraicIndependent ℚ_[p] fun _ : Unit => t := algebraicIndependent_unique_type_iff.2 ht
  have algebraic := (free.isTranscendenceBasis_of_trdeg_le_of_finite (by
    rw [← trdeg_add_eq ℚ_[p] X.k, ← trdeg_add_eq X.k X.F, trdeg_eq_zero (R := X.F), trdeg_eq_zero]
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk X.k {u})).isAlgebraic_field
  rw [Set.range_const] at algebraic
  have : IsAlgClosure ℚ_[p]⟮t⟯ X.Ω := ⟨inferInstance, algebraic⟩
  infer_instance

theorem exists_factors (hr : IsIrrationalRadius p r) {v₀ : Extension p X.Ω} (h₀ : v₀.1 t = r) {n : ℕ}
    (hn : ¬ p ∣ n) {ρ : X.Ω} (hρ : ∀ v : Extension p X.Ω, v.1 t = r → v.1 (ρ ^ n - 1) < 1) :
    ∃ a b : X.Ω, ∀ v : Extension p X.Ω, (v.1 t ≤ r → v.1 (a ^ n - 1) ≤ 2⁻¹) ∧
      (r ≤ v.1 t → v.1 (b ^ n - 1) ≤ 2⁻¹) ∧ (v.1 t = r → v.1 (a - ρ * b) < 1) := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have half : (2⁻¹ : ℝ≥0) < 1 := inv_lt_one_of_one_lt₀ one_lt_two
  have mul {v : Valuation X.Ω ℝ≥0} {f g} (hf : v (f - 1) < 1) (hg : v (g - 1) < 1) : v (f * g - 1) < 1 :=
    (near_mul (max_lt hf hg).le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt hf hg)
  have := isGalois_adjoin (transcendental_of_irrational hr h₀)
  obtain ⟨A, S, u, mem, hu⟩ := exists_splitting hr h₀ ρ
  obtain ⟨ε, hε, solve⟩ := S.exists_solution hn h₀
  obtain ⟨w, hw, max⟩ := exists_max hr h₀ ((ρ * u) ^ n - 1)
  have lt : w.1 ((ρ * u) ^ n - 1) < 1 :=
    mul_pow ρ u n ▸ mul (hρ w hw) ((near_pow (hu w hw).le le_rfl n).trans_lt (hu w hw))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε lt
  obtain ⟨y, yA, hy⟩ := exists_accurate_root hn mem lt k
  obtain ⟨β, z, h⟩ := solve _ (pow_mem (mul_mem mem yA) n) fun v hv =>
    (hy v (max v hv)).2.trans ((pow_le_pow_right_of_le_one' lt.le k.le_succ).trans hk.le)
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq β n0.pos
  refine ⟨ρ * u * y * z * b, b, fun v => ⟨by simpa only [mul_pow] using (h v).1, (h v).2.1, fun hv => ?_⟩⟩
  rw [show ρ * u * y * z * b - ρ * b = (u * y * z - 1) * ρ * b by ring, map_mul, map_mul,
    eq_one_of_pow_near n0 (hρ v hv), eq_one_of_pow_near n0 (((h v).2.1 hv.ge).trans_lt half),
    mul_one, mul_one]
  exact mul (mul (hu v hv) ((hy v (max v hv)).1.trans_lt lt)) (((h v).2.2 hv).trans_lt half)

end Cartan

open Cartan in
theorem exists_factorisation {r : ℝ≥0} (hr : IsIrrationalRadius p r) {n : ℕ} (hn : ¬ p ∣ n)
    (t ρ : X.Ω) (hρ : ∀ x : BerkovichPoint X, x t = r → x (ρ ^ n - 1) < 1) :
    ∃ a b : X.Ω, ∀ x : BerkovichPoint X, (x t ≤ r → x (a ^ n - 1) < 1) ∧ (r ≤ x t → x (b ^ n - 1) < 1) ∧
      (x t = r → x (a - ρ * b) < 1) := by
  let _ := ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.Ω := .of_algebraMap_eq' rfl
  obtain empty | ⟨x₀, h₀⟩ := forall_or_exists_not fun x : BerkovichPoint X => x t ≠ r
  · exact ⟨1, 1, fun x => by simp [empty x]⟩
  obtain ⟨v₀, rfl⟩ := exists_point_eq hr (not_not.1 h₀)
  obtain ⟨a, b, h⟩ := exists_factors hr (v₀ := v₀) (t := t) (by simpa using h₀) hn (ρ := ρ)
    fun v => by simpa using hρ (point v)
  refine ⟨a, b, fun x => ⟨fun hx => (le_inside hr v₀ (fun v => (h v).1) hx).trans_lt (by simp),
    fun hx => (le_outside hr v₀ (fun v => (h v).2.1) hx).trans_lt (by simp), fun hx => ?_⟩⟩
  obtain ⟨v, rfl⟩ := exists_point_eq hr hx
  simpa using (h v).2.2 (by simpa using hx)

end MainClauses.AnabelianReciprocity.PadicSection.Excision
