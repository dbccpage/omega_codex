import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.BoundedParameterFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace FactorsLc
open BoundedParameterInverseRoots
variable {φ φ' θ : CompletionLanglandsSubgroup t → ℂ} {β β' b : Multiset ℂ} {P P' E : ℂ → ℂ} (hp : PlaceOf t v)
include hp

theorem sums {θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)} {b : ℝ → Multiset ℂ} {E : ℝ → ℂ → ℂ} (h : ∀ x, Bounded v ε (θ x) (b x) (E x)) {s : Finset ℝ} (e : θ.support ⊆ s) :
    (θ.sum fun x f => nu x * f) = ∑ x ∈ s, nu x * θ x ∧ (θ.sum fun x _ => (b x).map (· * qs v x)) = ∑ x ∈ s, (b x).map (· * qs v x) ∧
      (fun z => θ.prod fun x _ => E x (z + x)) = ∏ x ∈ s, fun z => E x (z + x) := by
  have k x (i : x ∉ θ.support) : b x = 0 ∧ E x = 1 := (h x).unique hp (Finsupp.notMem_support_iff.1 i ▸ Bounded.zero)
  refine ⟨Finset.sum_subset e fun x _ i => by simp [Finsupp.notMem_support_iff.1 i], Finset.sum_subset e fun x _ i => by simp [(k x i).1], funext fun z => ?_⟩
  rw [Finset.prod_apply]
  exact Finset.prod_subset e fun x _ i => by simp [(k x i).2]
omit hp in
theorem zero : Factors v ε (0 : CompletionLanglandsSubgroup t → ℂ) 0 1 := ⟨0, 0, 1, fun _ => Bounded.zero, by simp, by simp, by simp [Pi.one_def]⟩
theorem single (h : Bounded v ε θ b E) (x : ℝ) : Factors v ε (nu x * θ) (b.map (· * qs v x)) fun s => E (s + x) := by
  have k y : Bounded v ε (Finsupp.single x θ y) (if x = y then b else 0) (if x = y then E else 1) := by
    rw [Finsupp.single_apply]; split_ifs; exacts [h, .zero]
  obtain ⟨c, d, e⟩ := sums hp k Finsupp.support_single_subset
  exact ⟨_, _, _, k, by simp, by rw [d]; simp, by rw [e]; simp⟩
theorem add : Factors v ε φ β P → Factors v ε φ' β' P' → Factors v ε (φ + φ') (β + β') (P * P') := by
  rintro ⟨θ, b, E, h, rfl, rfl, rfl⟩ ⟨θ', b', E', h', rfl, rfl, rfl⟩
  have k x : Bounded v ε ((θ + θ') x) (b x + b' x) (E x * E' x) := Bounded.add (h x) (h' x)
  obtain ⟨c, d, e⟩ := sums hp h (Finset.subset_union_left (s₂ := θ'.support))
  obtain ⟨c', d', e'⟩ := sums hp h' (Finset.subset_union_right (s₁ := θ.support))
  obtain ⟨c'', d'', e''⟩ := sums hp k Finsupp.support_add
  refine ⟨_, _, _, k, ?_, ?_, ?_⟩
  · simp [c, c', c'', mul_add, Finset.sum_add_distrib]
  · rw [d, d', d'', ← Finset.sum_add_distrib]; simp
  · rw [e, e', e'', ← Finset.prod_mul_distrib]; rfl
theorem induction {Q : (CompletionLanglandsSubgroup t → ℂ) → Multiset ℂ → (ℂ → ℂ) → Prop} (h : Factors v ε φ β P) (zero : Q 0 0 1)
    (single : ∀ θ b E (x : ℝ), Bounded v ε θ b E → Q (nu x * θ) (b.map (· * qs v x)) fun s => E (s + x))
    (add : ∀ φ φ' β β' P P', Q φ β P → Q φ' β' P' → Q (φ + φ') (β + β') (P * P')) : Q φ β P := by
  obtain ⟨θ, b, E, h, rfl, rfl, rfl⟩ := h
  obtain ⟨c, d, e⟩ := sums hp h subset_rfl
  rw [c, d, e]
  generalize θ.support = s
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons x s i k => rw [Finset.sum_cons, Finset.sum_cons, Finset.prod_cons]; exact add _ _ _ _ _ _ (single _ _ _ x (h x)) k
theorem unique : Factors v ε φ β P → Factors v ε φ β' P' → β = β' ∧ P = P' := by
  rintro ⟨θ, b, E, h, rfl, rfl, rfl⟩ ⟨θ', b', E', h', e, rfl, rfl⟩
  obtain rfl := (s_slopes hp).2 (fun x => (h x).1) (fun x => (h' x).1) e
  have k x := Bounded.unique hp (h x) (h' x)
  rw [funext fun x => (k x).1, funext fun x => (k x).2]
  exact ⟨rfl, rfl⟩
theorem shift (h : Factors v ε φ β P) (z : ℂ) : Factors v ε (nu z * φ) (β.map (· * qs v z)) fun s => P (s + z) := by
  refine induction hp (Q := fun φ β P => Factors v ε (nu z * φ) (β.map (· * qs v z)) fun s => P (s + z)) h (by rw [mul_zero]; exact zero) (fun θ b E x h => ?_) fun _ _ _ _ _ _ h h' => ?_
  · have e : (x + z.re : ℝ) + z.im * I = z + x := by rw [ofReal_add, add_assoc, re_add_im, add_comm]
    convert single hp (h.twist hp z.im) (x + z.re) using 1
    · rw [← mul_assoc, ← mul_assoc, ← nu_add, ← nu_add, e]
    · simp only [Multiset.map_map, Function.comp_def, mul_assoc, ← Deligne.ShellInnerProducts.residueCpow_add]
      rw [add_comm (_ * I), e, add_comm]
    · simp only [add_assoc, e]
  · rw [mul_add, Multiset.map_add]; exact add hp h h'
theorem of_bounded (h : Bounded v ε θ b E) : Factors v ε θ b E := by simpa [nu_zero, qs] using single hp h 0
omit hp
omit [AdeleTopologyProperties K] in
theorem small (h : Bounded v ε θ b E) (x : ℝ) : ∀ z ∈ b.map (· * qs v x), z ≠ 0 ∧ ‖z‖ ≤ q v ^ (-x) := fun z i => by
  obtain ⟨w, j, rfl⟩ := Multiset.mem_map.1 i
  obtain ⟨n, e⟩ := h.2.1.1 w j
  have := one_lt_q v
  rw [← norm_pos_iff, norm_mul, e, qs, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, ofReal_re]
  exact ⟨by positivity, mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos this.le (by linarith [n.cast_nonneg (α := ℝ)]))⟩
theorem ex (H : Ctx L R a ε par) {S} (h : Slopes φ S) : ∃ β P, Factors v ε φ β P ∧ ∀ z ∈ β, ∃ x ∈ S, ‖z‖ ≤ q v ^ (-x) :=
  BijectionDeterminantsTwists.slopes_induction (P := fun φ => ∃ β P, Factors v ε φ β P ∧ ∀ z ∈ β, ∃ x ∈ S, ‖z‖ ≤ q v ^ (-x)) h ⟨0, 1, zero, by simp⟩
    (fun x i _ c => have ⟨_, _, d⟩ := Bounded.ex H c; ⟨_, _, single H.set.place d x, fun z j => ⟨x, i, (small d x z j).2⟩⟩)
    fun _ _ ⟨_, _, c, d⟩ ⟨_, _, c', d'⟩ => ⟨_, _, add H.set.place c c', fun z j => (Multiset.mem_add.1 j).elim (d z) (d' z)⟩
omit [NumberField K] [AdeleTopologyProperties K] in
theorem slopes_mul (h : Slopes φ Set.univ) (h' : Slopes φ' Set.univ) : Slopes (φ * φ') Set.univ :=
  BijectionDeterminantsTwists.slopes_induction (P := fun φ => Slopes (φ * φ') Set.univ) h (by simpa using ParameterSlopeDecomposition.slopes_zero)
    (fun x _ θ c => BijectionDeterminantsTwists.slopes_induction (P := fun φ' => Slopes (nu x * θ * φ') Set.univ) h' (by simpa using ParameterSlopeDecomposition.slopes_zero)
      (fun y _ θ' c' => by rw [mul_mul_mul_comm, ← nu_add, ← ofReal_add]; exact ParameterSlopeDecomposition.slopes_single trivial (c.mul c')) fun _ _ b c => by rw [mul_add]; exact ParameterSlopeDecomposition.slopes_add b c)
    fun _ _ b c => by rw [add_mul]; exact ParameterSlopeDecomposition.slopes_add b c
omit [NumberField K] [AdeleTopologyProperties K] in
theorem dual_eq (h : Eff φ) : dual φ = star φ := funext fun g => h.choose_spec.map_inv g
end FactorsLc

open FactorsLc in
theorem c_factors [Footing] (H : Ctx L R a ε par) : St_factors v t ε := by
  have hp := H.set.place
  have S := (s_slopes hp).1
  refine ⟨fun n m φ φ' h h' => ?_, fun n φ h => ?_, fun _ _ _ _ _ => unique hp, fun _ _ _ _ _ _ => add hp, zero, fun _ _ _ z h => shift hp h z, fun φ β P h => ⟨fun k => ?_, fun k => of_bounded hp ⟨h, k⟩⟩,
    fun φ β h => ?_, fun φ β P x h z i => ⟨?_, fun k => ?_⟩, fun φ β P h => ?_⟩
  · simp only [S] at h h' ⊢
    exact ⟨⟨by rw [dual, inv_one, h.1], ContragredientDual.slopes_inv h.2 fun _ _ => trivial⟩, by simp [h.1, h'.1], slopes_mul h.2 h'.2⟩
  · obtain ⟨β, P, k, -⟩ := ex H ((S n φ).1 h).2
    exact ⟨(β, P), k, fun y k' => Prod.ext (unique hp k' k).1 (unique hp k' k).2⟩
  · obtain ⟨b, E, c⟩ := Bounded.ex H h
    obtain ⟨rfl, rfl⟩ := unique hp k (of_bounded hp c)
    exact c.2
  · rw [dual_eq h]; exact ⟨rfl, h.star, roots_star⟩
  · exact induction hp (Q := fun _ β _ => ∀ z ∈ β, z ≠ 0) h (by simp) (fun _ _ _ x c z j => (small c x z j).1) (fun _ _ _ _ _ _ d d' z j => (Multiset.mem_add.1 j).elim (d z) (d' z)) z i
  · obtain ⟨β', P', c, d⟩ := ex H k
    obtain ⟨y, e, f⟩ := d z ((unique hp h c).1 ▸ i)
    exact f.trans (Real.rpow_le_rpow_of_exponent_le (BoundedParameterInverseRoots.one_lt_q v).le (neg_le_neg e))
  · have z := Pairs.Equation.residueCardCpow_ne (v := v)
    refine induction hp (Q := fun _ _ P => ∃ (k : ℤ) (c : ℂ), c ≠ 0 ∧ ∀ s, P s = c * qs v s ^ k) h ⟨0, 1, one_ne_zero, by simp⟩ (fun _ _ _ x c => ?_)
      fun _ _ _ _ _ _ ⟨k, c, d, e⟩ ⟨k', c', d', e'⟩ => ⟨k + k', c * c', mul_ne_zero d d', fun s => by rw [Pi.mul_apply, e, e', zpow_add₀ (z _)]; ring⟩
    obtain ⟨k, c, d, e⟩ := c.monomial hp H.loc.constants
    exact ⟨k, c * qs v x ^ k, mul_ne_zero d (zpow_ne_zero _ (z _)), fun s => (e _).trans (by rw [Deligne.ShellInnerProducts.residueCpow_add, mul_zpow]; ring)⟩

end GeneralLinearForms.LocalBijection
