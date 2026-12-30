import Gln.AnabelianGeometry.PadicSection.Excision.Berkovich
import Gln.AnabelianGeometry.PadicSection.Excision.MayerVietoris

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {r : ℝ≥0}

namespace Circle

theorem exists_relation (t f : X.Ω) : ∃ P : MvPolynomial (Fin 2) ℚ_[p], P ≠ 0 ∧
    P.eval₂ ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)) ![t, f] = 0 := by
  let _ := ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.Ω := .of_algebraMap_eq' rfl
  by_contra! h
  have free : AlgebraicIndependent ℚ_[p] ![t, f] :=
    algebraicIndependent_iff.2 fun P => not_imp_not.1 (h P)
  have two := (free.extendScalars X.k).cardinalMk_le_trdeg
  obtain ⟨u, -, hu⟩ := X.isCurve.finite
  have : Algebra.IsAlgebraic (Algebra.adjoin X.k {u}) X.F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  rw [← trdeg_add_eq X.k X.F, trdeg_eq_zero (R := X.F), add_zero] at two
  simpa using two.trans (Algebra.IsAlgebraic.trdeg_le_cardinalMk X.k {u})

theorem exists_map_sum_eq (x : BerkovichPoint X) {ι : Type} {s : Finset ι} (hs : s.Nonempty) {a : ι → X.Ω}
    (h : Set.InjOn (fun i => x (a i)) s) : ∃ i ∈ s, x (∑ j ∈ s, a j) = x (a i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    obtain ⟨j, hj, e⟩ := ih (h.mono (by simp))
    rw [Finset.sum_cons]
    obtain lt | lt := (h.ne (x := j) (y := i) (by simp [hj]) (by simp) (by grind)).lt_or_gt
    · exact ⟨i, by simp, x.map_add_eq_of_lt (e.trans_lt lt)⟩
    · exact ⟨j, by simp [hj], by rw [add_comm, x.map_add_eq_of_lt (lt.trans_eq e.symm), e]⟩

theorem degree_eq (hr : IsIrrationalRadius p r) {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) {i j : ℕ}
    (h : ‖c‖ * (r : ℝ) ^ i = ‖d‖ * (r : ℝ) ^ j) : i = j := by
  wlog hij : i ≤ j
  · exact (this hr hd hc h.symm (by omega)).symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  by_contra hn
  refine hr.2 n (-(c / d).valuation) (by omega) (NNReal.eq ?_)
  push_cast
  rw [← Padic.norm_eq_zpow_neg_valuation (div_ne_zero hc hd), norm_div, eq_div_iff (by simpa)]
  exact mul_right_cancel₀ (pow_ne_zero i (NNReal.coe_ne_zero.2 hr.1)) (by rw [h]; ring)

theorem finite_values (hr : IsIrrationalRadius p r) (t f : X.Ω) :
    ((fun x : BerkovichPoint X => x f) '' {x | x t = r}).Finite := by
  obtain ⟨P, P0, hP⟩ := exists_relation t f
  let term (m : Fin 2 →₀ ℕ) := Polynomial.monomial (m 1) (‖P.coeff m‖ * (r : ℝ) ^ m 0)
  have ne_zero {m} (hm : m ∈ P.support) : term m ≠ 0 := by simpa [term, hr.1] using hm
  have generic : ∀ᶠ a : ℝ in cofinite, ∀ m ∈ P.support, (term m).eval a ≠ 0 ∧
      ∀ m' ∈ P.support, (term m).eval a = (term m').eval a → m = m' := by
    refine (eventually_all_finset _).2 fun m hm =>
      (Polynomial.eventually_cofinite_not_isRoot (ne_zero hm)).and
        ((eventually_all_finset _).2 fun m' hm' => ?_)
    by_cases e : term m = term m'
    · rw [MvPolynomial.mem_support_iff] at hm hm'
      obtain ⟨e₁, e₀⟩ := (Polynomial.monomial_eq_monomial_iff.1 e).resolve_right (by simp [hm, hr.1])
      exact .of_forall fun _ _ => Finsupp.ext (Fin.forall_fin_two.2 ⟨degree_eq hr hm hm' e₀, e₁⟩)
    · filter_upwards [Polynomial.eventually_cofinite_not_isRoot (sub_ne_zero.2 e)] with a ha h
      exact (ha (by rw [Polynomial.IsRoot, Polynomial.eval_sub, h, sub_self])).elim
  refine (((eventually_cofinite.1 generic).image ENNReal.ofReal).insert ∞).subset ?_
  rintro _ ⟨x, hx : x t = r, rfl⟩
  refine or_iff_not_imp_left.2 fun hf : x f ≠ ∞ => ⟨_, fun h => ?_, ENNReal.ofReal_toReal hf⟩
  let a (m : Fin 2 →₀ ℕ) := algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k (P.coeff m)) * (t ^ m 0 * f ^ m 1)
  have size {m} (hm : m ∈ P.support) : (term m).eval (x f).toReal = (x (a m)).toReal := by
    rw [x.map_mul_of_ne (by simpa [x.map_padic] using hm) (by simp [x.map_padic]),
      x.map_mul (by simp [x.map_pow, hx]) (by simp [x.map_pow, hf])]
    simp [term, x.map_padic, x.map_pow, hx, mul_assoc]
  obtain ⟨m, hm, e⟩ := exists_map_sum_eq x (MvPolynomial.support_nonempty.2 P0) (a := a)
    fun m hm m' hm' e => (h m hm).2 m' hm' (by rw [size hm, size hm']; exact congrArg _ e)
  have sum : ∑ m ∈ P.support, a m = 0 := by simpa [MvPolynomial.eval₂_eq', a] using hP
  exact (h m hm).1 (by simp [size hm, ← e, sum])

theorem exists_separating {x y : BerkovichPoint X} (h : x ≠ y) : ∃ f, x f ≤ 1 ∧ 1 < y f := by
  by_contra! hf
  exact h (x.eq_of_le y le_rfl hf)

theorem exists_separating_ne_one (hr : IsIrrationalRadius p r) (t : X.Ω) {x y : BerkovichPoint X}
    (h : x ≠ y) : ∃ g, x g < 1 ∧ 1 < y g ∧ ∀ z : BerkovichPoint X, z t = r → z g ≠ 1 := by
  obtain ⟨f, hx, hy⟩ := exists_separating h
  have hp : p.Prime := Fact.out
  have size (z : BerkovichPoint X) (N : ℕ) : z (p * f ^ N) = (p : ℝ≥0∞)⁻¹ * z f ^ N := by
    rw [z.map_mul_of_ne (by simp [z.map_prime]) (by simp [z.map_prime, hp.ne_zero]), z.map_prime,
      z.map_pow]
  have small {a : ℝ≥0∞} (ha : a ≤ 1) (N : ℕ) : (p : ℝ≥0∞)⁻¹ * a ^ N < 1 :=
    (mul_le_of_le_one_right' (pow_le_one' ha N)).trans_lt (by simpa using hp.one_lt)
  have large {a : ℝ≥0∞} (ha : 1 < a) : ∀ᶠ N : ℕ in atTop, 1 < (p : ℝ≥0∞)⁻¹ * a ^ N :=
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_top_iff.2 ha)
      (.inl ENNReal.top_ne_zero)).eventually_const_lt (by simp)
  have ne (a : ℝ≥0∞) : ∀ᶠ N : ℕ in atTop, (p : ℝ≥0∞)⁻¹ * a ^ N ≠ 1 := (le_or_gt a 1).elim
    (fun ha => .of_forall fun N => (small ha N).ne) fun ha => (large ha).mono fun _ h => h.ne'
  obtain ⟨N, h₁, h₂⟩ := ((large hy).and ((finite_values hr t f).eventually_all.2 fun a _ => ne a)).exists
  exact ⟨p * f ^ N, size x N ▸ small hx N, size y N ▸ h₁, fun z hz => size z N ▸ h₂ _ ⟨z, hz, rfl⟩⟩

theorem mean_sub_lt (x : BerkovichPoint X) {a b c g : X.Ω} (hg : x g < 1) (ha : x (a - c) < 1)
    (hb : b - c ∈ x.ring) : x ((a + g * b) / (1 + g) - c) < 1 := by
  rw [← x.valuation_lt_one_iff] at *
  have unit := Valuation.map_one_add_of_lt _ hg
  have ne : 1 + g ≠ 0 := fun h => by simp [h] at unit
  rw [show (a + g * b) / (1 + g) - c = (a - c + g * (b - c)) / (1 + g) by field_simp; ring, map_div₀,
    unit, div_one]
  refine Valuation.map_add_lt _ ha ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((x.ring.valuation_le_one_iff _).2 hb)).trans_lt hg

theorem exists_reduction_eq (hr : IsIrrationalRadius p r) (t : X.Ω) {ι : Type} [Inhabited ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {c : ι → X.Ω} (hc : ∀ (x : BerkovichPoint X) i, c i ∈ x.ring)
    {K : Set (BerkovichPoint X)} (hK : IsClosed K) {φ : BerkovichPoint X → ι} (hφ : ContinuousOn φ K) :
    ∃ ρ, ∀ x : BerkovichPoint X, x t = r → ∃ i, x (ρ - c i) < 1 ∧ (x ∈ K → φ x = i) := by
  suffices ∀ L : Set (BerkovichPoint X), ∃ ρ, ∀ x : BerkovichPoint X, x t = r →
      ∃ i, x (ρ - c i) < 1 ∧ (x ∈ L → x ∈ K → φ x = i) by simpa using this .univ
  refine cut_induction ⟨c default, fun _ _ => ⟨default, by simp⟩⟩ (fun x => ?_) fun x y hxy => ?_
  · exact ⟨_, eventually_eq_of_continuousOn hK hφ x, fun L hL =>
      ⟨c (φ x), fun _ _ => ⟨φ x, by simp, fun h => hL h⟩⟩⟩
  obtain ⟨g, hx, hy, hg⟩ := exists_separating_ne_one hr t hxy
  have g0 : g ≠ 0 := fun h => by simp [h] at hy
  refine ⟨{z | z g ≤ 1}, {z | 1 ≤ z g}, isClosed_Iic.preimage (BerkovichPoint.continuous_apply g),
    isClosed_Ici.preimage (BerkovichPoint.continuous_apply g), hy.not_ge, hx.not_ge,
    fun L ⟨a, ha⟩ ⟨b, hb⟩ => ⟨(a + g * b) / (1 + g), fun z hz => ?_⟩⟩
  obtain ⟨i, hi, ei⟩ := ha z hz
  obtain ⟨j, hj, ej⟩ := hb z hz
  have mem {a : X.Ω} {i : ι} (h : z (a - c i) < 1) (j : ι) : a - c j ∈ z.ring :=
    sub_add_sub_cancel a (c i) (c j) ▸ add_mem (z.mem_ring.2 h.le) (sub_mem (hc z i) (hc z j))
  obtain lt | lt := (hg z hz).lt_or_gt
  · exact ⟨i, mean_sub_lt z lt hi (mem hj i), fun h => ei ⟨h, lt.le⟩⟩
  · refine ⟨j, ?_, fun h => ej ⟨h, lt.le⟩⟩
    rw [← mul_div_mul_left _ _ (inv_ne_zero g0)]
    convert mean_sub_lt z (g := g⁻¹) (by simpa [z.map_inv g0]) hj (mem hi j) using 4 <;>
      simp [mul_add, g0, add_comm]

omit [Fact p.Prime] in
variable (p) in
theorem exists_irrational_between {a b : ℝ≥0∞} (h : a < b) :
    ∃ r, IsIrrationalRadius p r ∧ a < r ∧ r < b := by
  obtain ⟨a', ha, h⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨b', h, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨r, hr, h₁, h₂⟩ := ((Set.countable_range fun q : ℕ × ℤ =>
    ((p : ℝ) ^ q.2) ^ (q.1 : ℝ)⁻¹).dense_compl ℝ).exists_between (show (a' : ℝ) < b' from mod_cast h)
  lift r to ℝ≥0 using a'.2.trans h₁.le
  refine ⟨r, ⟨(NNReal.coe_lt_coe.1 h₁).ne_bot, fun n m hn e => hr ⟨(n, m), ?_⟩⟩,
    ha.trans (mod_cast h₁), lt_trans (mod_cast h₂) hb⟩
  have e' : (r : ℝ) ^ n = (p : ℝ) ^ m := by simpa using congrArg NNReal.toReal e
  simpa only [← e'] using Real.pow_rpow_inv_natCast r.coe_nonneg hn

end Circle

end MainClauses.AnabelianReciprocity.PadicSection.Excision
