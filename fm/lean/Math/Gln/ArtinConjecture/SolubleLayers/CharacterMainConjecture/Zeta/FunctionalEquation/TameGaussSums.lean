import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Bracket
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
noncomputable section
namespace ArtinSoluble.C.Zeta.FunctionalEquation₂
open WeilDeligneTheory.F NumberField TateFactors ClassFieldsTheory.H WithZero Z

section
variable {K : Type} [Field K] [NumberField K] (v : Pl K)

theorem lt_one_iff {a : ℤᵐ⁰} : a < 1 ↔ a ≤ exp (-1) := by
  rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add]; rfl

theorem val_q : v.valuation K (v.asIdeal.absNorm : K) ≤ exp (-1) := by
  rw [← lt_one_iff, ← map_natCast (algebraMap (𝓞 K) K)]; exact (v.valuation_lt_one_iff_mem _).2 (Ideal.absNorm_mem _)

theorem card_tame : Nat.card (_ ⧸ HeckeSeries₂.cong v (exp (-1))) + 1 = v.asIdeal.absNorm := by
  let _ := Ideal.Quotient.field v.asIdeal
  have (c : (𝓞 K ⧸ v.asIdeal)ˣ) : ∃ (a : 𝓞 K) (y : UnitsAt {v}), Ideal.Quotient.mk _ a = c.1 ∧ (y.1 : K) = algebraMap _ K a := by
    obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective c.1
    have : v.valuation K (algebraMap _ K a) = 1 := (v.valuation_le_one a).eq_of_not_lt fun h =>
      c.ne_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ((v.valuation_lt_one_iff_mem _).1 h)))
    exact ⟨a, ⟨.mk0 _ ((v.valuation K).ne_zero_iff.1 (this.trans_ne one_ne_zero)), fun _ h => h ▸ this⟩, e, rfl⟩
  choose a y ha hy using this
  refine Eq.trans (congrArg (· + 1) (Nat.card_eq_of_bijective (fun c => (y c : _ ⧸ HeckeSeries₂.cong v (exp (-1)))) ⟨fun c d e => ?_, ?_⟩).symm)
    (Nat.card_eq_card_units_add_one (𝓞 K ⧸ v.asIdeal)).symm
  · have e := (HeckeSeries₂.cong_eq v).1 e
    rw [← lt_one_iff, hy, hy, ← map_sub] at e
    exact Units.ext (by rw [← ha, ← ha]; exact Ideal.Quotient.eq.2 ((v.valuation_lt_one_iff_mem _).1 e))
  refine QuotientGroup.mk_surjective.forall.2 fun z => ?_
  obtain ⟨b, hb : v.valuation K (algebraMap (𝓞 K) K b - z.1) < 1⟩ := v.exists_valuation_sub_lt_of_integer (HeckeSeries₂.val_unit v z).le 1
  have b0 : Ideal.Quotient.mk v.asIdeal b ≠ 0 := fun e => by
    simpa using (v.valuation K).map_sub_lt ((v.valuation_lt_one_iff_mem b).2 (Ideal.Quotient.eq_zero_iff_mem.1 e)) hb
  refine ⟨.mk0 _ b0, (HeckeSeries₂.cong_eq v).2 (lt_one_iff.1 ?_)⟩
  rw [hy, ← sub_add_sub_cancel _ (algebraMap _ K b), ← map_sub]
  exact Valuation.map_add_lt _ ((v.valuation_lt_one_iff_mem _).2 (Ideal.Quotient.eq.1 (ha (.mk0 _ b0)))) hb

omit [NumberField K] in
theorem pow_near (w : Valuation K ℤᵐ⁰) {q : ℕ} {u : K} {r} (h : w u = 1) (a : w (u - 1) ≤ r) (b : w q ≤ r) (n : ℕ) :
    w (u ^ q ^ n - 1) ≤ r ^ n := by
  have le (m : ℕ) : w (u ^ m - 1) ≤ r := by
    rw [← geom_sum_mul, map_mul]; exact mul_le_of_le_one_of_le (w.map_sum_le (by simp [h])) a
  induction n with
  | zero => exact w.map_sub_le (by simp [h]) (by simp)
  | succ n ih =>
  rw [pow_succ, pow_mul, ← geom_sum_mul, map_mul, pow_succ']
  refine mul_le_mul' ?_ ih
  simpa [pow_mul] using w.map_add_le (w.map_sum_le (s := .range q) fun i _ => le (q ^ n * i)) b
end

variable (x : WeilDeligneTheory.Pt)

theorem val_up (a : x.k) : Valued.v (algebraMap x.k x.K a) = x.v.valuation x.k a := x.v.valuedAdicCompletion_eq_valuation' a

theorem exists_gauss : ∃ (Q : Type) (_ : Fintype Q) (u : Q → x.Kˣ) (ζ : Q → ℂ) (n : ℕ), (∀ i, ζ i ^ x.v.asIdeal.absNorm ^ n = 1) ∧
    ∀ χ, Tr χ 1 → HeckeSeries₂.gauss x.v (res x χ) (-(1 + dif x)) = ∑ i, (dx x).real x.O / x.v.asIdeal.absNorm * ζ i * χ (u i) := by
  have := HeckeSeries₂.finite_cong x.v (exp_ne_zero (a := -1))
  let _ := Fintype.ofFinite (_ ⧸ HeckeSeries₂.cong x.v (exp (-1)))
  unfold HeckeSeries₂.gauss
  have hz := (HeckeSeries₂.ord_surj x.v (-(1 + dif x))).choose_spec
  generalize (HeckeSeries₂.ord_surj x.v (-(1 + dif x))).choose = z at hz
  have one {a : x.k} (h : x.v.valuation x.k a ≤ exp (-1)) : Zeta.psi {x.v} (z * a) = 1 := by
    rw [TateFactors.psi_eq, psi_one (psi_good x)]; · rfl
    rw [Valuation.map_neg, val_up, map_mul, ← exp_log ((x.v.valuation x.k).ne_zero_iff.2 z.ne_zero), neg_injective hz]
    exact (mul_le_mul' le_rfl h).trans (by rw [← exp_add, add_neg_cancel_comm])
  refine ⟨_ ⧸ HeckeSeries₂.cong x.v (exp (-1)), ‹_›, fun c => TateFactors.up x (z / c.out), fun c => Zeta.psi {x.v} (z / c.out.1), 1, fun c => ?_, fun χ t => ?_⟩
  · rw [← one (a := x.v.asIdeal.absNorm / c.out.1) (by rw [map_div₀, HeckeSeries₂.val_unit, div_one]; exact val_q _)]
    simp only [TateFactors.psi_eq, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, map_mul, map_div₀, map_natCast, nsmul_eq_mul, pow_one]
    congr 2; ring
  rw [HeckeSeries₂.mean_eq_quot (H := HeckeSeries₂.cong x.v (exp (-1))), Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.mul_sum, vol_eq, ClassFieldsTheory.H.q_eq]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [← card_tame, Nat.card_eq_fintype_card, HeckeSeries₂.gaussIntegrand]
    have := Fintype.card_ne_zero (α := _ ⧸ HeckeSeries₂.cong x.v (exp (-1)))
    generalize Fintype.card (_ ⧸ HeckeSeries₂.cong x.v (exp (-1))) = N at this
    have := Nat.cast_add_one_ne_zero (R := ℂ) N
    simp only [res, MonoidHom.comp_apply, Units.coeHom_apply]; push_cast; field_simp; ring
  · intro h hh g
    have r : res x χ h = 1 := congrArg Units.val (t (TateFactors.up x h) ((val_up x _).trans (HeckeSeries₂.val_unit _ h))
      (by rw [up_val, ← map_one (algebraMap x.k x.K), ← map_sub, val_up]; exact hh))
    have e := one ((HeckeSeries₂.val_inv_sub x.v (g * h) g).trans_le ((HeckeSeries₂.cong_eq _).1 (QuotientGroup.mk_mul_of_mem g hh)))
    refine congrArg₂ (· * · : ℂ → ℂ → ℂ) (by simp only [Subgroup.coe_mul, map_div, map_mul, r, mul_one]) ?_
    rw [← mul_one (Zeta.psi _ (z / g.1 : x.k)), ← e, ← HeckeSeries₂.psi_add (Set.finite_singleton _)]; congr 1; ring

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def UnramifiedUnits : Submonoid ℂ_[p] where
  carrier := {z | z ∈ WittSubring p ∧ z⁻¹ ∈ WittSubring p ∧ ‖z‖ = 1}
  one_mem' := by simp
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [mul_inv]; exact mul_mem a.2.1 b.2.1, by rw [norm_mul, a.2.2, b.2.2, mul_one]⟩

variable {z : ℂ_[p]} {n : ℕ}

theorem UnramifiedUnits.inv (h : z ∈ UnramifiedUnits p) : z⁻¹ ∈ UnramifiedUnits p := ⟨h.2.1, (inv_inv z).symm ▸ h.1, by rw [norm_inv, h.2.2, inv_one]⟩

theorem UnramifiedUnits.root (h : ¬ p ∣ n) (e : z ^ n = 1) : z ∈ UnramifiedUnits p :=
  ⟨subset_closure (Subring.subset_closure ⟨n, h, e⟩), subset_closure (Subring.subset_closure ⟨n, h, by simp [e]⟩),
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (fun k : n = 0 => h (by simp [k]))).1 (by rw [← norm_pow, e, norm_one])⟩

theorem UnramifiedUnits.zp {u : ℤ_[p]} (h : ‖u‖ = 1) : algebraMap ℚ_[p] ℂ_[p] u ∈ UnramifiedUnits p :=
  ⟨algebraMap_mem_wittSubring u, map_inv₀ (algebraMap ℚ_[p] ℂ_[p]) _ ▸ algebraMap_mem_wittSubring ⟨(u : ℚ_[p])⁻¹, by simp [h]⟩, (norm_algebraMap' _ _).trans h⟩

theorem UnramifiedUnits.nat (h : ¬ p ∣ n) : (n : ℂ_[p]) ∈ UnramifiedUnits p := by
  simpa using UnramifiedUnits.zp (PadicInt.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 h))

theorem UnramifiedUnits.sqrt (odd : p ≠ 2) (h : ¬ p ∣ n) (e : z ^ 2 = n) : z ∈ UnramifiedUnits p := by
  have := hp.1.two_le
  have k := hp.1.not_dvd_mul (Nat.not_dvd_of_pos_of_lt two_pos (by omega)) (Nat.not_dvd_of_pos_of_lt (n := p - 1) (by omega) (by omega))
  have e : z ^ (2 * (p - 1)) = n ^ (p - 1) := by rw [pow_mul, e]
  generalize 2 * (p - 1) = m at k e
  have one {n} (h : ¬ p ∣ n) := PadicInt.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 h)
  obtain ⟨u, hu, -⟩ := hensels_lemma (p := p) (F := (Polynomial.X ^ m - Polynomial.C (n ^ (p - 1) : ℤ_[p]))) (a := 1) (by
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X_pow]
    simpa [one k] using (PadicInt.norm_int_lt_one_iff_dvd _).2 (Nat.ModEq.pow_card_sub_one_eq_one hp.1 (hp.1.coprime_iff_not_dvd.2 h).symm).dvd)
  have hu : u ^ m = n ^ (p - 1) := by simpa [sub_eq_zero] using hu
  have w := UnramifiedUnits.zp ((pow_eq_one_iff_of_nonneg (norm_nonneg u) (fun z : m = 0 => k (by simp [z]))).1 (by rw [← norm_pow, hu, norm_pow, one h, one_pow]))
  have u0 := norm_ne_zero_iff.1 (w.2.2.trans_ne one_ne_zero)
  rw [← div_mul_cancel₀ z u0]
  exact mul_mem (UnramifiedUnits.root k (by rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ u0), ← map_pow, ← PadicInt.coe_pow, hu, e]; simp)) w

variable {x} (ι : ℂ →+* ℂ_[p]) (h : ¬ p ∣ x.v.asIdeal.absNorm)
include h

theorem UnramifiedUnits.vol (odd : p ≠ 2) : ι ((dx x).real x.O) ∈ UnramifiedUnits p := by
  rw [vol_O, dif_eq, ClassFieldsTheory.H.q_eq, zpow_natCast, ← Nat.cast_pow, Complex.ofReal_inv, map_inv₀]
  generalize multiplicity x.v.asIdeal _ = m
  exact UnramifiedUnits.inv (UnramifiedUnits.sqrt odd (mt (hp.1.dvd_of_dvd_pow (n := m)) h)
    (by rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast, map_natCast]))

theorem tame {χ : x.Kˣ →* ℂˣ} (c : Continuous χ) (k : ∀ u : x.Kˣ, Valued.v u.1 = 1 → ‖ι (χ u) - 1‖ < 1) : Tr χ 1 := by
  intro u a b
  have e := congrArg (ι ·.1) (tr_cond c (u ^ x.v.asIdeal.absNorm ^ WeilDeligneTheory.cond x χ) (by simp [a])
    ((pow_near Valued.v a b (by rw [← map_natCast (algebraMap x.k x.K), val_up]; exact val_q _) _).trans (by rw [← exp_nsmul]; simp)))
  have n := (UnramifiedUnits.nat (mt (hp.1.dvd_of_dvd_pow (n := WeilDeligneTheory.cond x χ)) h)).2.2
  simp only [map_pow, Units.val_pow_eq_pow_val, Units.val_one, map_one] at e
  have z1 := (UnramifiedUnits.root (mt hp.1.dvd_of_dvd_pow h) e).2.2
  have k := k u a
  refine Units.ext (ι.injective (Eq.trans ?_ ι.map_one.symm))
  generalize ι (χ u) = z at *
  generalize x.v.asIdeal.absNorm ^ _ = m at e n
  by_contra ne
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .range m) (f := fun i => z ^ i - 1) (norm_nonneg (z - 1)) fun i _ => by
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (by simp [z1]))
  simp [geom_sum_eq ne, e, n, k.not_ge] at this

end ArtinSoluble.C.Zeta.FunctionalEquation₂
