import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
import Gln.AnabelianGeometry.Foundations.Curves.Residues.BoundedPoleProjection
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.LeadingCoefficient
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RankOneTwistsPart01
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ BoundedPoleProjection LogarithmicDerivative LeadingCoefficient
section I
variable {ka K R : Type} [Field ka] [Field K] [Algebra ka K] [CommMonoid R] {f D : B.HDiv ka K} {ch : Ide ka K →* Rˣ} {a : K}
theorem d0 {w : B.HPlace ka K} {t : K} (ht : B.IsUnif w t) {n : ℤ} (h : 1 = w.1.valuation t ^ n) : n = 0 :=
  (zpow_eq_one_iff_right₀ zero_le ht.1.ne).1 h.symm
theorem v1 {w : B.HPlace ka K} (hu : ∃ t, B.IsUnif w t) {x : K} {n : ℤ} (hn : 1 ≤ n) (hx : w.1.valuation x = 1) (h : Og w (a - x) n) :
    w.1.valuation a = 1 := by
  rw [← hx]; exact Valuation.map_eq_of_sub_lt _ (hx ▸ lt hu (mono h hn))
theorem sup (h : 0 ≤ f) {w} (hw : w ∈ f.support) : 1 ≤ f w := by
  have : 0 ≤ f w := h w
  have := Finsupp.mem_support_iff.1 hw
  omega
variable (hB : FunctionFieldBasicProperties ka K) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
include hB hpi
theorem heckeCharacter_principal_divisor_mul_eq_one (h : IsHeckeCharacterModDivisor f ch) (a0 : a ≠ 0) (hD : B.IsDivOf ka K a D) {x : Ide ka K} (hx : IsUnitAtAllPlaces x)
    (ha : ∀ w ∈ f.support, Og w (a - ideleComponentFamily x w) (f w)) : ch (piE pi D) * ch x = 1 := by
  have h1 := h.2.2.1 (principalIdeleOfUnit hB (Units.mk0 a a0)) ⟨_, fun _ => rfl⟩
  have e : ∀ w, ideleComponentFamily (piE pi D * x * (principalIdeleOfUnit hB (Units.mk0 a a0))⁻¹) w = pi w ^ D w * ideleComponentFamily x w * a⁻¹ := fun w => by
    simp [ideleComponentFamily, piE_apply₂, principalIdeleOfUnit]
  have u : ∀ w : B.HPlace ka K, w.1.valuation ((pi w : K) ^ D w * ideleComponentFamily x w * a⁻¹) = 1 := fun w => by
    rw [map_mul, map_mul, map_zpow₀, ← hD w _ (hpi w), show w.1.valuation (ideleComponentFamily x w) = 1 from hx w, map_inv₀, mul_one,
      mul_inv_cancel₀ (by simpa using a0)]
  have := h.2.2.2 _ (Subgroup.subset_closure ⟨fun w => (congrArg _ (e w)).trans (u w), fun w => ?_⟩)
  · simpa [h1] using this
  rw [e]
  by_cases hw : w ∈ f.support
  · have h2 := v1 (hB.1 w) (sup h.1 hw) (hx w) (ha w hw)
    rw [d0 (hpi w) (h2.symm.trans (hD w _ (hpi w)))]
    have := mul (neg (ha w hw)) (of_mem (x := a⁻¹) ((w.1.valuation_le_one_iff _).1 (by simp [h2])))
    convert this using 1
    · field_simp; ring
    · simp
  · rw [Finsupp.notMem_support_iff.1 hw]
    exact of_mem (sub_mem ((w.1.valuation_le_one_iff _).1 (u w).le) (one_mem _))
theorem cond (h : PrD f ch) (M : Finset (B.HPlace ka K)) (v : B.HPlace ka K) (n N : ℕ) (hn : 1 ≤ n)
    (H : ∀ a D, a ≠ 0 → B.IsDivOf ka K a D → (∀ w ∈ M, Og w (a - 1) (if w = v then n else N)) → (∀ w ∈ M, D w = 0) → ch (piE pi D) = 1) :
    f v ≤ n := by
  have := h.2 (f.update v n) ⟨fun w => ?_, h.1.2.1, h.1.2.2.1, fun x hx => ((Subgroup.closure_le ch.ker).2 ?_ hx :)⟩ v
  · simpa using this
  · have : 0 ≤ f w := h.1.1 w
    by_cases e : w = v <;> simp [Finsupp.update_apply, e, this]
  rintro x ⟨hx, hx'⟩
  obtain ⟨b, hb⟩ := f.finite_range.bddAbove
  have hb' : ∀ w, f w ≤ b := fun w => hb ⟨w, rfl⟩
  have b0 : 0 ≤ b := (h.1.1 v).trans (hb' v)
  obtain ⟨a, ha⟩ := hB.2.2.2.2.2.2.2.1 (insert v (M ∪ f.support)) (fun w => if w = v then ideleComponentFamily x w else 1) _ (b + n + N) fun w _ => hpi w
  have o : ∀ w ∈ insert v (M ∪ f.support), Og w (a - if w = v then ideleComponentFamily x w else 1) (b + n + N) := fun w hw t ht =>
    valuation_eq_of_isUnif₁₆ w (hpi w) ht ▸ ha w hw
  have u : ∀ w ∈ insert v (M ∪ f.support), w.1.valuation a = 1 := fun w hw =>
    v1 (hB.1 w) (by omega) (by split_ifs; exacts [hx w, map_one _]) (o w hw)
  have a0 : a ≠ 0 := fun e => by simpa [e] using u v (by simp)
  obtain ⟨D, hD⟩ := hB.2.2.2.2.1 a a0
  have := heckeCharacter_principal_divisor_mul_eq_one hB hpi h.1 a0 hD hx fun w hw => ?_
  · rwa [H a D a0 hD (fun w hw => ?_) fun w hw => d0 (hpi w) ((u w (by simp [hw])).symm.trans (hD w _ (hpi w))), one_mul] at this
    have o1 := o w (by simp [hw])
    have o2 := hx' w
    by_cases e : w = v <;> simp only [Finsupp.update_apply, e, if_true, if_false] at o1 o2 ⊢
    · simpa using add (mono o1 (by omega)) o2
    · exact mono o1 (by omega)
  · have o1 := o w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
    have o2 := hx' w
    have := hb' w
    by_cases e : w = v <;> simp only [Finsupp.update_apply, e, if_true, if_false] at o1 o2 this ⊢
    · exact mono o1 (by omega)
    · simpa using sub (mono o1 (by omega)) o2
end I
variable {k : Type} [Field k]
theorem tm1 (r : ℕ) (hr : 1 ≤ r) (b : k) (hb : b ≠ 0) : Tm (expand k r (1 - C b * X)) r (-b) := by
  have := tm_expand_charpolyRev !![b] (by simpa using hb) r hr
  have e : (!![b]).charpolyRev = 1 - C b * X := by rw [mul_comm]; simp [Matrix.charpolyRev]
  rw [e, Fintype.card_fin, one_mul, Matrix.det_unique] at this
  exact this
theorem tm0 : Tm (1 : k[X]) 0 1 := ⟨by simp, by simp, isUnit_one⟩
theorem ms (r : ℕ) (hr : 1 ≤ r) (B : Multiset k) (hB : ∀ b ∈ B, b ≠ 0) :
    ∃ P, IsNegLogDerivative P (sr r (ps B)) ∧ Tm P (r * B.card) ((-1) ^ B.card * B.prod) := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨1, by convert isNegLogDerivative_one; ext; simp [sr, ps], by simpa using tm0⟩
  | cons a B ih =>
    obtain ⟨P, h, h'⟩ := ih fun b hb => hB b (by simp [hb])
    refine ⟨_, by convert (isNegLogDerivative_expand_linear r hr a).mul h using 1; ext j; simp only [sr, ps, map_add, PowerSeries.coeff_mk, Multiset.map_cons, Multiset.sum_cons]; split_ifs <;> ring, ?_⟩
    convert (tm1 r hr a (hB a (by simp))).mul h' using 1 <;> simp <;> ring
theorem eul [CharZero k] {ι : Type} (S T : Finset ι) (hS : S ⊆ T) (dg : ι → ℕ) (β : ι → k) (hβ : ∀ x, β x ≠ 0) (r : ℕ) (hr : 1 ≤ r) (h0 : ∀ x, 1 ≤ dg x)
    (hf : ∀ n, {x | r * dg x < n}.Finite) (B : Multiset k) (hB : ∀ b ∈ B, b ≠ 0)
    (h : ∀ m, 1 ≤ m → ∑ᶠ (x : ι) (_ : x ∉ S ∧ dg x ∣ m), (dg x : k) * β x ^ (m / dg x) = -ps B m) (d : ℕ) :
    ∃ P, Tm P (d * (r * B.card + ∑ x ∈ T \ S, r * dg x)) (((-1) ^ B.card * B.prod * ∏ x ∈ T \ S, -β x) ^ d) ∧
      ∀ n, X ^ n ∣ P * (∏ᶠ (x : ι) (_ : x ∉ T ∧ r * dg x < n), expand k (r * dg x) ((1 - C (β x) * X) ^ d)) - 1 := by
  obtain ⟨P, a, b⟩ := ms r hr B hB
  have h1 : ∀ x, 1 ≤ r * dg x := fun x => Nat.mul_pos hr (h0 x)
  have c : ∀ U : Finset ι, Tm (∏ x ∈ U, expand k (r * dg x) (1 - C (β x) * X)) (∑ x ∈ U, r * dg x) (∏ x ∈ U, -β x) := fun U => by
    induction U using Finset.induction_on with
    | empty => exact tm0
    | insert x U hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]; exact (tm1 _ (h1 x) _ (hβ x)).mul ih
  have c' := b.mul (c (T \ S))
  refine ⟨_ ^ d, ⟨by rw [natDegree_pow, c'.1], by rw [leadingCoeff_pow, c'.2.1], c'.2.2.pow d⟩, fun n => ?_⟩
  have e : ∀ x, (x ∉ T ∧ r * dg x < n) ↔ x ∈ (hf n).toFinset \ T := fun x => by simp [and_comm]
  simp only [e, map_pow]
  rw [finprod_mem_finset_eq_prod, Finset.prod_pow, ← mul_pow]
  refine Dvd.dvd.trans ?_ (sub_one_dvd_pow_sub_one _ d)
  rw [mul_assoc, ← Finset.prod_union (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset)]
  refine (a.mul (isNegLogDerivative_prod _ _ _ fun x _ => isNegLogDerivative_expand_linear _ (h1 x) (β x))).uq isNegLogDerivative_one n fun j hj j1 => ?_
  have j0 : j ≠ 0 := by omega
  simp only [map_add, map_sum, sr, PowerSeries.coeff_mk, j0, ne_eq, not_false_iff, and_true, map_zero]
  by_cases hrj : r ∣ j
  · obtain ⟨j, rfl⟩ := hrj
    have j2 := Nat.pos_of_ne_zero fun e : j = 0 => j0 (by simp [e])
    have := h j j2
    have e : ∀ x, (x ∉ S ∧ dg x ∣ j) ↔ x ∈ (T \ S ∪ (hf n).toFinset \ T).filter fun x => dg x ∣ j := fun x => by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Set.Finite.mem_toFinset]
      refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.elim (·.2) fun u v => u.2 (hS v), h.2⟩⟩
      by_cases t : x ∈ T
      · exact Or.inl ⟨t, h.1⟩
      · exact Or.inr ⟨(Nat.mul_le_mul_left r (Nat.le_of_dvd j2 h.2)).trans_lt hj, t⟩
    simp only [e] at this
    rw [finsum_mem_finset_eq_sum, Finset.sum_filter] at this
    simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hr, Nat.mul_dvd_mul_iff_left hr, Nat.mul_div_mul_left _ _ hr]
    rw [← neg_neg (ps B j), ← this, mul_neg, Finset.mul_sum, neg_add_eq_zero]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [mul_assoc]
  · simp only [hrj, if_false, zero_add]
    exact Finset.sum_eq_zero fun o _ => if_neg fun h => hrj ((dvd_mul_right _ _).trans h)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RankOneTwistsPart01
