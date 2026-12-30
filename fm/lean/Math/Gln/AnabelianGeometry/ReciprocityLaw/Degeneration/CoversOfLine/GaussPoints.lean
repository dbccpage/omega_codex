import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Valuations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise Polynomial IntermediateField

section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t f : Ω} {W W' : ValuationSubring Ω}

theorem valuation_const (h : ∀ c, algebraMap k Ω c ∈ W) {c : k} (hc : c ≠ 0) :
    W.valuation (algebraMap k Ω c) = 1 :=
  (W.valuation_eq_one_iff _).1 (hc.isUnit.map ((algebraMap k Ω).codRestrict W h))

theorem exists_isPlace (ht : Transcendental k t) :
    ∃ W : ValuationSubring Ω, IsPlace k W ∧ W.valuation t < 1 := by
  have := RingHom.ker_isPrime (evalRingHom (0 : k))
  obtain ⟨W, hW⟩ := exists_valuationSubring (aeval t).toRingHom (RingHom.ker (evalRingHom (0 : k)))
    fun p hp => by simp [transcendental_iff.1 ht p hp]
  have h : W.valuation t < 1 := by simpa using (hW X).2
  refine ⟨W, ⟨?_, fun c => by simpa using (hW (C c)).1⟩, h⟩
  rintro rfl
  exact ((ValuationSubring.mem_nonunits_iff_or _).1 h).elim (fun e => ht (e ▸ isAlgebraic_zero))
    (· trivial)

variable [IsAlgClosed k]

theorem transcendental_iff_ne : Transcendental k t ↔ ∀ c, t ≠ algebraMap k Ω c := by
  refine ⟨fun h c e => h (e ▸ isAlgebraic_algebraMap c), fun h ht => ?_⟩
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ht.isIntegral))
  exact h c hc.symm

theorem polynomial_induction {p : k[X] → Prop} (const : ∀ c, p (C c)) (linear : ∀ a, p (X - C a))
    (mul : ∀ f g, p f → p g → p (f * g)) (f : k[X]) : p f := by
  rw [(IsAlgClosed.splits f).eq_prod_roots]
  exact mul _ _ (const _) (Multiset.prod_induction p _ mul (by simpa using const 1)
    (Multiset.forall_mem_map_iff.2 fun a _ => linear a))

@[elab_as_elim]
theorem rational_induction {p : Ω → Prop} (hf : f ∈ adjoin k {t}) (const : ∀ c, p (algebraMap k Ω c))
    (linear : ∀ a, p (t - algebraMap k Ω a)) (mul : ∀ f g, p f → p g → p (f * g))
    (inv : ∀ f, p f → p f⁻¹) : p f := by
  have H : ∀ r : k[X], p (aeval t r) := polynomial_induction (by simpa using const)
    (by simpa using linear) fun f g => by simpa using mul _ _
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k f).1 hf
  exact div_eq_mul_inv (aeval t r) _ ▸ mul _ _ (H r) (inv _ (H s))

theorem exists_monomial (S : ValuationSubring Ω → Prop) (ht : t ≠ 0) (hf : f ∈ adjoin k {t})
    (h : ∀ a, (∀ V, S V → V.valuation (algebraMap k Ω a) < V.valuation t) ∨
      ∀ V, S V → V.valuation t < V.valuation (algebraMap k Ω a)) :
    ∃ (c : k) (m : ℤ), ∀ V, S V → V.valuation f = V.valuation (algebraMap k Ω c) * V.valuation t ^ m := by
  refine rational_induction hf (fun c => ⟨c, 0, by simp⟩) (fun a => ?_) ?_ ?_
  · rcases h a with h | h
    · exact ⟨1, 1, fun V hV => by simp [V.valuation.map_sub_eq_of_lt_left (h V hV)]⟩
    · exact ⟨a, 0, fun V hV => by simp [V.valuation.map_sub_eq_of_lt_right (h V hV)]⟩
  · rintro f g ⟨c, m, h⟩ ⟨d, n, h'⟩
    refine ⟨c * d, m + n, fun V hV => ?_⟩
    simp only [map_mul, h V hV, h' V hV, zpow_add₀ (V.valuation.ne_zero_iff.2 ht)]
    ac_rfl
  · rintro f ⟨c, m, h⟩
    exact ⟨c⁻¹, -m, fun V hV => by simp [h V hV, mul_comm]⟩

theorem mem_iff_of_isPlace (ht : t ≠ 0) (hW : IsPlace k W ∧ W.valuation t < 1)
    (hW' : IsPlace k W' ∧ W'.valuation t < 1) (hf : f ∈ adjoin k {t}) : f ∈ W ↔ f ∈ W' := by
  obtain ⟨c, m, h⟩ := exists_monomial (fun W => IsPlace k W ∧ W.valuation t < 1) ht hf fun a =>
    (eq_or_ne a 0).imp (fun e V _ => by simp [e, zero_lt_iff, ht])
      fun e V hV => hV.2.trans_eq (valuation_const hV.1.2 e).symm
  simp only [← ValuationSubring.valuation_le_one_iff, h W hW, h W' hW']
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_const hW.1.2 hc, valuation_const hW'.1.2 hc, one_mul, one_mul,
    zpow_le_one_iff_right_of_lt_one₀ (W.valuation.pos_iff.2 ht) hW.2,
    zpow_le_one_iff_right_of_lt_one₀ (W'.valuation.pos_iff.2 ht) hW'.2]

theorem exists_valuation_eq_const (h : ∀ a, ∃ c, W.valuation (t - algebraMap k Ω a) =
    W.valuation (algebraMap k Ω c)) (hf : IsAlgebraic (adjoin k {t}) f) :
    ∃ c, W.valuation f = W.valuation (algebraMap k Ω c) := by
  obtain ⟨n, hn, ⟨r, hr⟩, e⟩ := exists_valuation_pow_eq W hf
  obtain ⟨c, hc⟩ : ∃ c, W.valuation r = W.valuation (algebraMap k Ω c) :=
    rational_induction hr (fun c => ⟨c, rfl⟩) h
      (fun f g ⟨c, h⟩ ⟨d, h'⟩ => ⟨c * d, by simp [h, h']⟩) fun f ⟨c, h⟩ => ⟨c⁻¹, by simp [h]⟩
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn.bot_lt
  exact ⟨c, (pow_left_inj₀ zero_le zero_le hn).1 (by simpa using e.trans hc)⟩

theorem exists_value (hΩ : Algebra.IsAlgebraic (adjoin k {t}) Ω) (hW : IsPlace k W) (ht : t ∈ W) :
    ∃ a, W.valuation (t - algebraMap k Ω a) < 1 := by
  by_contra! H
  refine hW.1 (eq_top_iff.2 fun f _ => ?_)
  obtain ⟨c, hc⟩ := exists_valuation_eq_const (W := W) (fun a => ⟨1, by
    simpa using ((W.valuation_le_one_iff _).2 (sub_mem ht (hW.2 a))).antisymm (H a)⟩) (hΩ.1 f)
  exact W.mem_of_valuation_le_one _ (hc ▸ (W.valuation_le_one_iff _).2 (hW.2 c))

end

variable {q : ℕ} [Fact q.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl q) Ω] {t s f : Ω}
  {V V' R R' W W' : ValuationSubring Ω} {a c d : PadicAlgCl q}

variable (q) in
def integers : ValuationSubring (PadicAlgCl q) := (NormedField.valuation).valuationSubring

@[simp] theorem mem_integers : c ∈ integers q ↔ ‖c‖ ≤ 1 := NNReal.coe_le_one.symm

theorem mem_maximalIdeal_integers {c : integers q} :
    c ∈ IsLocalRing.maximalIdeal (integers q) ↔ ‖c.1‖ < 1 :=
  (Valuation.mem_maximalIdeal_iff _ NormedField.valuation).trans NNReal.coe_lt_one.symm

namespace Extends

theorem of_mem (h : ∀ c : PadicAlgCl q, ‖c‖ ≤ 1 → algebraMap _ Ω c ∈ V)
    (h' : ∀ c : PadicAlgCl q, ‖c‖ < 1 → V.valuation (algebraMap _ Ω c) < 1) : Extends q V := by
  refine fun c => ⟨fun hc => le_of_not_gt fun big => ?_, h c⟩
  have : c = 0 := by
    simpa [hc] using V.mem_nonunits_iff_or.1 (h' c⁻¹ (by simpa using inv_lt_one_of_one_lt₀ big))
  norm_num [this] at big

variable (h : Extends q V)
include h

theorem le_iff : V.valuation (algebraMap _ Ω c) ≤ V.valuation (algebraMap _ Ω d) ↔ ‖c‖ ≤ ‖d‖ := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rw [valuation_le_iff_div_mem (by simpa), ← map_div₀, h, norm_div, div_le_one (by simpa)]

theorem lt_iff : V.valuation (algebraMap _ Ω c) < V.valuation (algebraMap _ Ω d) ↔ ‖c‖ < ‖d‖ := by
  simp only [← not_le, h.le_iff]

theorem le_one : V.valuation (algebraMap _ Ω c) ≤ 1 ↔ ‖c‖ ≤ 1 := by simpa using h.le_iff (d := 1)

theorem lt_one : V.valuation (algebraMap _ Ω c) < 1 ↔ ‖c‖ < 1 := by simpa using h.lt_iff (d := 1)

theorem one_lt : 1 < V.valuation (algebraMap _ Ω c) ↔ 1 < ‖c‖ := by simpa using h.lt_iff (c := 1)

theorem one_le : 1 ≤ V.valuation (algebraMap _ Ω c) ↔ 1 ≤ ‖c‖ := by simpa using h.le_iff (c := 1)

theorem eq_one : V.valuation (algebraMap _ Ω c) = 1 ↔ ‖c‖ = 1 := by
  simp only [le_antisymm_iff, h.le_one, h.one_le]

theorem natCast {n : ℕ} (hn : ¬ q ∣ n) : V.valuation (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap (PadicAlgCl q) Ω), h.eq_one,
    ← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hn

end Extends

theorem exists_extends_le (hW : IsPlace (PadicAlgCl q) W) : ∃ V ≤ W, Extends q V := by
  obtain ⟨V, le, h⟩ := exists_valuationSubring_le ((algebraMap _ Ω).comp (integers q).subtype)
    (IsLocalRing.maximalIdeal _) (fun a => hW.2 a) fun a ha => by
      have : a.1 = 0 := by_contra fun e => ha.ne (valuation_const hW.2 e)
      exact mem_maximalIdeal_integers.2 (by simp [this])
  exact ⟨V, le, .of_mem (fun c hc => (h ⟨c, mem_integers.2 hc⟩).1)
    fun c hc => (h ⟨c, mem_integers.2 hc.le⟩).2.2 (mem_maximalIdeal_integers.2 hc)⟩

theorem exists_isGauss (ht : Transcendental (PadicAlgCl q) t) : ∃ R, IsGauss q t R := by
  have := RingHom.ker_isPrime (mapRingHom (IsLocalRing.residue (integers q)))
  obtain ⟨R, h⟩ := exists_valuationSubring
    ((aeval t).toRingHom.comp (mapRingHom (integers q).subtype))
    (RingHom.ker (mapRingHom (IsLocalRing.residue (integers q)))) fun p hp => by
      simp [(Polynomial.map_eq_zero_iff (integers q).subtype_injective).1 (transcendental_iff.1 ht _ hp)]
  refine ⟨R, .of_mem (fun c hc => ?_) fun c hc => ?_, fun c hc => ?_⟩
  · simpa using (h (C ⟨c, mem_integers.2 hc⟩)).1
  · simpa using (h (C ⟨c, mem_integers.2 hc.le⟩)).2.2 (by
      simpa using (mem_maximalIdeal_integers (c := ⟨c, mem_integers.2 hc.le⟩)).2 hc)
  · obtain ⟨h₁, h₂⟩ := h (X - C ⟨c, mem_integers.2 hc⟩)
    exact le_antisymm (by simpa [R.valuation_le_one_iff] using h₁) (by simpa [X_sub_C_ne_zero] using h₂)

namespace IsGauss
variable (h : IsGauss q t R)
include h

theorem eq_one : R.valuation t = 1 := by simpa using h.unit 0 (by simp)

theorem mem : t ∈ R := R.mem_of_valuation_le_one _ h.eq_one.le

theorem ne_zero : t ≠ 0 := R.valuation.ne_zero_iff.1 (by simp [h.eq_one])

theorem valuation_sub (a : PadicAlgCl q) :
    R.valuation (t - algebraMap _ Ω a) = R.valuation (algebraMap _ Ω (if ‖a‖ ≤ 1 then 1 else a)) := by
  split_ifs with ha
  · simpa using h.unit a ha
  · exact R.valuation.map_sub_eq_of_lt_right (h.eq_one ▸ h.constants.one_lt.2 (not_le.1 ha))

theorem sub (ha : ‖a‖ ≤ 1) : IsGauss q (t - algebraMap _ Ω a) R :=
  ⟨h.constants, fun c hc => by
    simpa [sub_sub] using h.unit (a + c) ((IsUltrametricDist.norm_add_le_max a c).trans (max_le ha hc))⟩

theorem inv : IsGauss q t⁻¹ R := by
  refine ⟨h.constants, fun c hc => ?_⟩
  rcases hc.lt_or_eq with hc | hc
  · rw [R.valuation.map_sub_eq_of_lt_left] <;> simp [h.eq_one, h.constants.lt_one, hc]
  have hc0 : algebraMap _ Ω c ≠ 0 := by simpa using norm_ne_zero_iff.1 (hc.trans_ne one_ne_zero)
  have := h.ne_zero
  rw [show t⁻¹ - algebraMap _ Ω c = -(algebraMap _ Ω c / t * (t - algebraMap _ Ω c⁻¹)) by
    rw [map_inv₀]; field_simp; ring, Valuation.map_neg, map_mul, h.unit _ (by simp [hc])]
  simp [h.eq_one, h.constants.eq_one.2 hc]

theorem exists_valuation_eq (hf : IsAlgebraic (adjoin (PadicAlgCl q) {t}) f) :
    ∃ c : PadicAlgCl q, R.valuation f = R.valuation (algebraMap _ Ω c) :=
  exists_valuation_eq_const (fun a => ⟨_, h.valuation_sub a⟩) hf

theorem mem_iff (h' : IsGauss q t R') (hf : f ∈ adjoin (PadicAlgCl q) {t}) : f ∈ R ↔ f ∈ R' := by
  obtain ⟨c, e, e'⟩ : ∃ c : PadicAlgCl q, R.valuation f = R.valuation (algebraMap _ Ω c) ∧
      R'.valuation f = R'.valuation (algebraMap _ Ω c) :=
    rational_induction hf (fun c => ⟨c, rfl, rfl⟩) (fun a => ⟨_, h.valuation_sub a, h'.valuation_sub a⟩)
      (fun f g ⟨c, h⟩ ⟨d, h'⟩ => ⟨c * d, by simp [h, h']⟩) fun f ⟨c, h⟩ => ⟨c⁻¹, by simp [h]⟩
  simp only [← ValuationSubring.valuation_le_one_iff, e, e', h.constants.le_one, h'.constants.le_one]

theorem eq_of_le (hΩ : Algebra.IsAlgebraic (adjoin (PadicAlgCl q) {t}) Ω) (h' : Extends q R')
    (le : R ≤ R') : R = R' := by
  refine le.antisymm fun f hf => ?_
  obtain ⟨c, hc⟩ := h.exists_valuation_eq (hΩ.1 f)
  rw [← R.valuation_le_one_iff, hc, h.constants.le_one, ← h'.le_one]
  exact (valuation_le_of_le le hc.ge).trans ((R'.valuation_le_one_iff f).2 hf)

theorem eq_of_ge (hΩ : Algebra.IsAlgebraic (adjoin (PadicAlgCl q) {t}) Ω) (h' : IsGauss q t R')
    (le : V ≤ R) (le' : V ≤ R') : R = R' :=
  (le_total (⟨R, le⟩ : {S // V ≤ S}) ⟨R', le'⟩).elim (h.eq_of_le hΩ h'.constants)
    fun k => (h'.eq_of_le hΩ h.constants k).symm

theorem isEnd (le : V ≤ R) (hV : Extends q V) (ht : V.valuation t < 1) : IsEnd q t V :=
  ⟨hV, ht, fun _ hc => valuation_lt_of_le le (h.eq_one ▸ h.constants.lt_one.2 hc)⟩

theorem isEnd_of_lt (hΩ : Algebra.IsAlgebraic (adjoin (PadicAlgCl q) {t}) Ω) (lt : V < R)
    (hV : Extends q V) :
    IsEnd q t⁻¹ V ∨ ∃ a : PadicAlgCl q, ‖a‖ ≤ 1 ∧ IsEnd q (t - algebraMap _ Ω a) V := by
  by_cases ht : t ∈ V
  · refine .inr (by_contra fun H => lt.ne (eq_of_le ⟨hV, fun a ha => ?_⟩ hΩ h.constants lt.le))
    exact ((V.valuation_le_one_iff _).2 (sub_mem ht ((hV a).2 ha))).eq_of_not_lt
      fun e => H ⟨a, ha, (h.sub ha).isEnd lt.le hV e⟩
  · exact .inl (h.inv.isEnd lt.le hV (V.inv_mem_nonunits_iff.2 (.inr ht)))

theorem exists_isEnd : ∃ V ≤ R, IsEnd q t V := by
  have bound : ∀ p : (PadicAlgCl q)[X], R.valuation (algebraMap _ Ω (p.coeff 0)) ≤ R.valuation (aeval t p) := by
    refine polynomial_induction (by simp) (fun a => ?_) fun f g hf hg => by simpa using mul_le_mul' hf hg
    have : ‖a‖ ≤ ‖if ‖a‖ ≤ 1 then 1 else a‖ := by split_ifs with ha <;> simp [ha]
    simpa [h.valuation_sub] using h.constants.le_iff.2 this
  obtain ⟨V, le, H⟩ := exists_valuationSubring_le (R := R)
    ((aeval t).toRingHom.comp (mapRingHom (integers q).subtype))
    ((IsLocalRing.maximalIdeal _).comap constantCoeff) (fun p => by
      induction p using Polynomial.induction_on' with
      | add p r hp hr => rw [map_add]; exact add_mem hp hr
      | monomial n a => simpa using mul_mem ((h.constants a).2 (mem_integers.1 a.2)) (pow_mem h.mem n))
    fun p hp => mem_maximalIdeal_integers.2 (by simpa using h.constants.lt_one.1 ((bound _).trans_lt hp))
  exact ⟨V, le, h.isEnd le (.of_mem (fun c hc => by simpa using (H (C ⟨c, mem_integers.2 hc⟩)).1)
    fun c hc => valuation_lt_one_of_le le (h.constants.lt_one.2 hc)) (by simpa using (H X).2)⟩

theorem smul_eq_self {G : Type} [Group G] [MulSemiringAction G Ω] {g : G} {n : ℕ}
    (hΩ : Algebra.IsAlgebraic (adjoin (PadicAlgCl q) {t}) Ω)
    (const : ∀ c : PadicAlgCl q, g • algebraMap _ Ω c = algebraMap _ Ω c)
    (hg : ∀ z ∈ R, R.valuation (g • z - z) < 1) (hn : ¬ q ∣ n) (hf : g ^ n • f = f) : g • f = f := by
  by_contra ne
  obtain ⟨c, hc⟩ := h.exists_valuation_eq (hΩ.1 (g • f - f))
  set y := (g • f - f) / algebraMap _ Ω c with hy
  have one : R.valuation y = 1 := by rw [hy, map_div₀, ← hc, div_self (by simpa [sub_eq_zero])]
  have near (i : ℕ) : R.valuation (g ^ i • y - y) < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_smul, ← sub_add_sub_cancel _ (g ^ i • y)]
      exact R.valuation.map_add_lt (hg _ (R.mem_of_valuation_le_one _
        ((R.valuation.map_eq_of_sub_lt (one ▸ ih)).trans one).le)) ih
  have sum : ∑ i ∈ Finset.range n, g ^ i • y = 0 := by
    have (i : ℕ) : g ^ i • algebraMap _ Ω c = algebraMap _ Ω c :=
      (MulAction.stabilizer G _).pow_mem (const c) i
    simp only [hy, smul_div₀', this, smul_sub, ← mul_smul, ← pow_succ, ← Finset.sum_div]
    simp [Finset.sum_range_sub (g ^ · • f), hf, -Finset.sum_sub_distrib]
  have := R.valuation.map_sum_lt (s := Finset.range n) one_ne_zero fun i _ => near i
  simp [sum, h.constants.natCast hn, one] at this

end IsGauss

namespace IsEnd
variable (h : IsEnd q t V)
include h

theorem ne_zero : t ≠ 0 := fun e => by simpa [e] using h.lt 0

theorem sub (ha : ‖a‖ < 1) : IsEnd q (t - algebraMap _ Ω a) V := by
  have e := V.valuation.map_sub_eq_of_lt_left (h.lt a ha)
  exact ⟨h.constants, e ▸ h.lt_one, e ▸ h.lt⟩

theorem lt_zpow (hc : ‖c‖ < 1) (m : ℤ) : V.valuation (algebraMap _ Ω c) < V.valuation t ^ m := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c m.toNat.succ_pos
  rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (by simp)] at hc
  rw [map_pow, map_pow]
  refine (pow_lt_pow_left₀ (h.lt c hc) zero_le (by simp)).trans_le ?_
  rw [← zpow_natCast]
  exact zpow_le_zpow_right_of_le_one₀ (V.valuation.pos_iff.2 h.ne_zero) h.lt_one.le (by omega)

theorem monomial_le_one (m : ℤ) :
    V.valuation (algebraMap _ Ω c) * V.valuation t ^ m ≤ 1 ↔ ‖c‖ < 1 ∨ ‖c‖ = 1 ∧ 0 ≤ m := by
  have pos := V.valuation.pos_iff.2 h.ne_zero
  rcases lt_trichotomy ‖c‖ 1 with hc | hc | hc
  · refine iff_of_true ((le_div_iff₀ (zpow_pos pos m)).1 ?_) (.inl hc)
    simpa using (h.lt_zpow hc (-m)).le
  · simp [hc, h.constants.eq_one.2 hc, zpow_le_one_iff_right_of_lt_one₀ pos h.lt_one]
  · refine iff_of_false (not_le.2 ?_) (by simp [hc.ne', hc.le])
    rw [← inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans (h.constants.one_lt.2 hc))]
    simpa using h.lt_zpow (c := c⁻¹) (by simpa using inv_lt_one_of_one_lt₀ hc) m

theorem mem_iff (h' : IsEnd q t V') (hf : f ∈ adjoin (PadicAlgCl q) {t}) : f ∈ V ↔ f ∈ V' := by
  obtain ⟨c, m, e⟩ := exists_monomial (IsEnd q t) h.ne_zero hf fun a => (lt_or_ge ‖a‖ 1).imp
    (fun ha V hV => hV.lt a ha) fun ha V hV => hV.lt_one.trans_le (hV.constants.one_le.2 ha)
  simp only [← ValuationSubring.valuation_le_one_iff, e V h, e V' h', h.monomial_le_one,
    h'.monomial_le_one]

end IsEnd

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
