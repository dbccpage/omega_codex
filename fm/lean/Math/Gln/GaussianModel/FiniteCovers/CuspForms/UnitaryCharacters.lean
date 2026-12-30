import Gln.GaussianModel.FiniteCovers.CuspForms.GammaDifferenceEquation
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace FiniteCoverTheory.Forms
open Filter Polynomial Complex
open Automorphic (IsChar)
open scoped ComplexConjugate

def unitaryExpCharacter (p z : ℂ) : ℂ := exp (p * z - conj (p * z))

def unitExp (z : ℂ) : ℂˣ := .mk0 (exp z) (exp_ne_zero z)

def waves (z : ℂ) : Multiset ℂ →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (unitaryExpCharacter · z))

theorem waves_apply (z ν) : waves z ν = (ν.map (unitaryExpCharacter · z)).sum := rfl

theorem unitaryExpCharacter_add (p q z) : unitaryExpCharacter (p + q) z = unitaryExpCharacter p z * unitaryExpCharacter q z := by simp only [unitaryExpCharacter, ← exp_add, map_mul, map_add]; ring_nf

theorem unitaryExpCharacter_pow (p z) (k : ℕ) : unitaryExpCharacter (k * p) z = unitaryExpCharacter p z ^ k := by simp only [unitaryExpCharacter, ← exp_nat_mul, map_mul, map_natCast]; ring_nf

theorem waves_shift (z q ν) : waves z (Multiset.map (· + q) ν) = waves z ν * unitaryExpCharacter q z := by
  simp [waves_apply, unitaryExpCharacter_add, Multiset.sum_map_mul_right]

theorem exponentialCharacter_injective : unitaryExpCharacter.Injective := fun p q e => by
  have h (p z) : HasDerivAt (fun t : ℝ => unitaryExpCharacter p (t * z)) (p * z - conj (p * z)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (p * z - conj (p * z))).cexp using 1
    · ext t; simp [unitaryExpCharacter]; ring_nf
    · simp
  have k (z) := (h p z).unique (e ▸ h q z)
  have a := k 1; have b := k I
  simp only [map_mul, conj_I, mul_one] at a b
  linear_combination a / 2 - I * b / 2 + (p + conj p - q - conj q) / 2 * I_sq

theorem eq_of_waves {ν ν' : Multiset ℂ} (h : ∀ z, waves z ν = waves z ν') : ν = ν' := by
  let χ (p) : Multiplicative ℂ →* ℂ := ⟨⟨fun z => unitaryExpCharacter p z.toAdd, by simp [unitaryExpCharacter]⟩, fun _ _ => by simp [unitaryExpCharacter, ← exp_add]; ring_nf⟩
  have i := ((linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp χ fun p q e =>
    exponentialCharacter_injective (_root_.funext fun z => congr($e (.ofAdd z)))).restrict_scalars' ℕ
  have e (ν : Multiset ℂ) (z) : Finsupp.linearCombination ℕ ((fun f : Multiplicative ℂ →* ℂ => ⇑f) ∘ χ) ν.toFinsupp z = waves z.toAdd ν := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, waves_apply, Finset.sum_multiset_map_count, χ]
  exact Multiset.toFinsupp.injective (i (_root_.funext fun z => by rw [e, e, h]))

theorem exists_waves {d f} (h : IsChar (G := ℂˣ) d f) : ∃ ν : Multiset ℂ, ν.card = d ∧ ∀ z, f (unitExp z) = waves z ν := by
  refine Automorphic.Curve.char_induction (P := fun d f => ∃ ν : Multiset ℂ, ν.card = d ∧ ∀ z, f (unitExp z) = waves z ν) h ⟨0, by simp⟩
    (fun _ _ ⟨ν, a, b⟩ ⟨ν', a', b'⟩ => ⟨ν + ν', by simp [*]⟩) fun {d} ρ c u irr => ?_
  choose χ e using fun g => irr (ρ g) fun h => (Commute.all g h).map ρ
  have entry (g) : χ g = ρ g 0 0 := by simp [e]
  have mul (g h) : χ (g * h) = χ g * χ h := by rw [entry, map_mul, e, e]; simp [mul_comm]
  have one : χ 1 = 1 := by simp [entry]
  have unit (g) : ‖χ g‖ = 1 := by
    have := mul g g⁻¹
    rw [mul_inv_cancel, one, entry g⁻¹, u, Matrix.star_apply, ← entry, star_def, mul_conj'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast this.symm)
  let ψ : AddChar ℂ Circle := ⟨fun z => ⟨χ (unitExp z), mem_sphere_zero_iff_norm.2 (unit _)⟩, Circle.ext (by simpa [unitExp]),
    fun a b => Circle.ext (.trans (congrArg χ (Units.ext (by exact exp_add a b))) (mul (unitExp a) (unitExp b)))⟩
  obtain ⟨l, k⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear ψ <| .subtype_mk (by
    simp only [entry]; exact (c.matrix_elem 0 0).comp (Units.isEmbedding_val₀.continuous_iff.2 continuous_exp)) _
  refine ⟨.replicate (d + 1) ⟨l I / 2, l 1 / 2⟩, by simp, fun z => ?_⟩
  have : χ (unitExp z) = unitaryExpCharacter ⟨l I / 2, l 1 / 2⟩ z := (congrArg Subtype.val (k z)).trans <| congrArg exp <| by
    have : l z = z.re * l 1 + z.im * l I := by
      conv_lhs => rw [show z = z.re • 1 + z.im • I by simp, map_add, map_smul, map_smul]
      rfl
    apply Complex.ext <;> simp [this]; ring
  simp only [e, this, waves_apply, Multiset.map_replicate, Multiset.sum_replicate]; simp [mul_comm]

def stepPoly (ν : Multiset ℂ) : ℂ[X] := (ν.map fun p => (X - C (p + 1)) * (X - C (p + 2))).prod

theorem monic_stepPoly (ν) : (stepPoly ν).Monic := monic_multiset_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).mul (monic_X_sub_C _)

theorem stepPoly_add (ν ν') : stepPoly (ν + ν') = stepPoly ν * stepPoly ν' := by simp only [stepPoly, Multiset.map_add, Multiset.prod_add]

theorem stepPoly_sum {ι : Type} (s : Finset ι) (ν : ι → Multiset ℂ) : stepPoly (∑ i ∈ s, ν i) = ∏ i ∈ s, stepPoly (ν i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, stepPoly_add, ih]

theorem stepPoly_injective : stepPoly.Injective := fun ν ν' e => by
  have count (ν : Multiset ℂ) (x) : (stepPoly ν).roots.count (x + 2) = ν.count (x + 1) + ν.count x := by
    have : stepPoly ν = ((ν.map (· + 1) + ν.map (· + 2)).map fun a => X - C a).prod := by simp [stepPoly]
    rw [this, roots_multiset_prod_X_sub_C, Multiset.count_add, Multiset.count_map_eq_count' _ _ (add_left_injective 2),
      show x + 2 = x + 1 + 1 by ring, Multiset.count_map_eq_count' _ _ (add_left_injective 1)]
  have down (n : ℕ) (x : ℂ) (h : ν.count (x + n) = ν'.count (x + n)) : ν.count x = ν'.count x := by
    induction n with
    | zero => simpa using h
    | succ n ih => exact ih (by have := count ν (x + n); rw [e, count] at this; push_cast [← add_assoc] at h; omega)
  ext x
  obtain ⟨n, h⟩ := ((Nat.cast_injective (R := ℂ)).tendsto_cofinite.eventually
    ((add_right_injective x).tendsto_cofinite.eventually (ν + ν').toFinset.eventually_cofinite_notMem)).exists
  simp only [Multiset.mem_toFinset, Multiset.mem_add, not_or] at h
  exact down n x (by simp [h])

open QuaternionForms.WeilReal in
theorem _root_.FiniteCoverTheory.HasShifts.exists_waves {χ μ} (h : HasShifts χ μ) :
    ∃ ν, (∀ z, χ (toWeil (unitExp z)) = waves z ν) ∧ (μ.map gammaPoly).prod = stepPoly ν := by
  have val (z) : (toWeil (unitExp z)).1.1 = (exp z : Quaternion ℝ) := rfl
  have size (z : ℂ) : ‖(z : Quaternion ℝ)‖ = ‖z‖ := by
    rw [← mul_self_inj (norm_nonneg _) (norm_nonneg _), ← Quaternion.normSq_eq_norm_mul_self, norm_mul_self_eq_normSq, Quaternion.normSq_def']
    simp [normSq_apply, sq]
  have a (z) : pos (toWeil (unitExp z)) = 2 * z.re := by simp [pos, val, size, norm_exp]
  have b (z) : phase (toWeil (unitExp z)) = exp (z.im * I) := by
    simp only [phase, val, size, norm_exp, Quaternion.re_coeComplex, Quaternion.imI_coeComplex, re_add_im, ofReal_exp, ← exp_sub]
    congr 1; apply Complex.ext <;> simp
  have w (x β : ℝ) (z) : unitaryExpCharacter (x + β * I) z = exp (β * (2 * z.re : ℝ) * I) * exp (2 * x * z.im * I) := by
    rw [unitaryExpCharacter, ← exp_add]; congr 1; apply Complex.ext <;> simp; ring
  induction h with
  | one β => exact ⟨{(0 : ℝ) + β * I}, fun z => by simp [waves_apply, w, a, -ofReal_zero]; simp, by simp [gammaPoly, stepPoly]; ring⟩
  | sign β =>
    exact ⟨{(0 : ℝ) + β * I}, fun z => by simp [waves_apply, w, a, b, -ofReal_zero]; simp, by simp [gammaPoly, stepPoly, map_ofNat]; ring⟩
  | @induced β n _ =>
    refine ⟨{(n / 2 : ℝ) + β * I, (-n / 2 : ℝ) + β * I}, fun z => ?_, Polynomial.funext fun s => by simp [gammaPoly, stepPoly, map_ofNat]; ring⟩
    simp only [waves_apply, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, w, a, b]
    rw [re_eq_add_conj, ← exp_nat_mul, ← exp_conj]; simp; ring_nf
  | zero => exact ⟨0, by simp, rfl⟩
  | add _ _ h k =>
    obtain ⟨ν, h⟩ := h; obtain ⟨ν', k⟩ := k
    exact ⟨ν + ν', by simp [h, k], by simp [stepPoly_add, h, k]⟩

theorem eventually_separates (x y : ℂ × ℂ) : ∀ᶠ k : ℕ in atTop, x.1 + k * x.2 = y.1 + k * y.2 → x = y := by
  filter_upwards [Nat.cofinite_eq_atTop ▸ (Nat.cast_injective (R := ℂ)).tendsto_cofinite.eventually
    (eventually_cofinite_ne ((y.1 - x.1) / (x.2 - y.2)))] with k n e
  have : x.2 = y.2 := by_contra fun d => n (eq_div_of_mul_eq (sub_ne_zero.2 d) (by linear_combination e))
  exact Prod.ext (by simpa [this] using e) this

theorem eq_of_lines {s t : Multiset (ℂ × ℂ)}
    (h : ∃ᶠ k : ℕ in atTop, s.map (fun x : ℂ × ℂ => x.1 + k * x.2) = t.map fun x : ℂ × ℂ => x.1 + k * x.2) : s = t := by
  obtain ⟨k, e, i⟩ := (h.and_eventually ((s + t).toFinset.eventually_all.2 fun x _ =>
    (s + t).toFinset.eventually_all.2 fun y _ => eventually_separates x y)).exists
  obtain ⟨g, inv⟩ : ∃ g, Set.LeftInvOn g (fun x : ℂ × ℂ => x.1 + k * x.2) (s + t).toFinset := ⟨_, Set.InjOn.leftInvOn_invFunOn i⟩
  have (u) (l : u ≤ s + t) : (u.map fun x : ℂ × ℂ => x.1 + k * x.2).map g = u := by
    rw [Multiset.map_map]; exact (Multiset.map_congr rfl fun x m => by exact inv (Multiset.mem_toFinset.2 (Multiset.mem_of_le l m))).trans u.map_id
  rw [← this s le_self_add, e, this t le_add_self]

end FiniteCoverTheory.Forms
