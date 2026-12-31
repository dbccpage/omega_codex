import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Roots
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.PowerSums
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.MultisetOfRthRoots
open PowerSums₂
variable {l r : ℕ} [Fact l.Prime] {A B : Multiset (PadicAlgClosure₃ l)}
def rt (r : ℕ) (A : Multiset (PadicAlgClosure₃ l)) : Multiset (PadicAlgClosure₃ l) := A.bind (nthRoots r)
theorem nz (h : 0 ∉ A) : ∀ x ∈ A, x ≠ 0 := fun _ hx e => h (e ▸ hx)
theorem inj (hA : 0 ∉ A) (hB : 0 ∉ B) (h : ∀ n, 1 ≤ n → psm A n = psm B n) : A = B := FunctionFieldLFunctionRoots.multiset_eq_of_forall_powerSum_eq _ _ (nz hA) (nz hB) h
theorem psm_add_eq (n : ℕ) : psm (A + B) n = psm A n + psm B n := by simp [psm]
theorem psm_map_mul₂ (c : PadicAlgClosure₃ l) (n : ℕ) : psm (A.map (c * ·)) n = c ^ n * psm A n := by
  simp [psm, mul_pow, Multiset.sum_map_mul_left]
theorem reciprocalPoly_add : pp (A + B) = pp A * pp B := by simp [pp]
theorem reciprocalPoly_ne_zero (h : 0 ∉ A) : pp A ≠ 0 := (ex1 A (nz h)).ne
theorem roots_reciprocalPoly (h : 0 ∉ A) : (pp A).roots = A.map (·⁻¹) := inj (fun e => by
  have := isRoot_of_mem_roots e
  rw [IsRoot, (ex1 A (nz h)).1] at this; exact one_ne_zero this) (by simpa using h) (ex1 A (nz h)).2
theorem le_of_reciprocalPoly_dvd (hA : 0 ∉ A) (hB : 0 ∉ B) (h : pp A ∣ pp B) : A ≤ B := by
  have := roots.le_of_dvd (reciprocalPoly_ne_zero hB) h
  rwa [roots_reciprocalPoly hA, roots_reciprocalPoly hB, Multiset.map_le_map_iff inv_injective] at this
variable (hr : 1 ≤ r)
include hr
theorem prim : ∃ z : PadicAlgClosure₃ l, IsPrimitiveRoot z r :=
  have : NeZero r := ⟨by omega⟩
  HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgClosure₃ l) r
theorem mem_rootMultiset_iff {b : PadicAlgClosure₃ l} : b ∈ rt r A ↔ b ^ r ∈ A := by simp [rt, mem_nthRoots hr]
theorem zero_not_mem_rt (h : 0 ∉ A) : 0 ∉ rt r A := by rwa [mem_rootMultiset_iff hr, zero_pow (by omega)]
theorem card_rootMultiset : (rt r A).card = r * A.card := by
  obtain ⟨z, hz⟩ := prim (l := l) hr
  have : ∀ a : PadicAlgClosure₃ l, (nthRoots r a).card = r := fun a => by rw [hz.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq a hr)]
  simp [rt, Multiset.card_bind, this, mul_comm]
theorem ps1 {a : PadicAlgClosure₃ l} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) : psm (nthRoots r a) n = if r ∣ n then (r : PadicAlgClosure₃ l) * a ^ (n / r) else 0 := by
  have e1 : expand _ r (1 - C a⁻¹ * X) = C (-a⁻¹) * (X ^ r - C a) := by
    rw [mul_sub, ← C_mul]; simp [ha]; ring
  have := (lin (inv_ne_zero ha) hr).2 n hn
  rwa [e1, roots_C_mul _ (neg_ne_zero.2 (inv_ne_zero ha)), inv_inv] at this
theorem powerSum_rootMultiset (h : 0 ∉ A) (n : ℕ) : psm (rt r A) n = if r ∣ n then r * psm A (n / r) else 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [psm, card_rootMultiset hr]
  induction A using Multiset.induction_on with
  | empty => simp [rt, psm]
  | cons a A ih =>
    rw [Multiset.mem_cons, not_or] at h
    rw [rt, Multiset.cons_bind, psm_add_eq, ps1 hr (Ne.symm h.1) hn, ← rt, ih h.2]
    split_ifs <;> simp [psm, mul_add]
theorem rootMultiset_map_div (h : 0 ∉ A) {c : PadicAlgClosure₃ l} (hc : c ≠ 0) : rt r (A.map (c ^ r / ·)) = (rt r A).map (c / ·) := by
  obtain ⟨z, hz⟩ := prim (l := l) hr
  rw [rt, rt, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a ha => ?_
  have := nz h a ha
  refine (Multiset.Nodup.ext (hz.nthRoots_nodup (div_ne_zero (pow_ne_zero _ hc) this))
    ((hz.nthRoots_nodup this).map fun x y e => inv_injective (mul_left_cancel₀ hc (by simpa [div_eq_mul_inv] using e)))).2 fun x => ?_
  simp only [Multiset.mem_map, mem_nthRoots hr]
  refine ⟨fun e => ⟨c / x, ?_, ?_⟩, ?_⟩
  · rw [div_pow, e, div_div_cancel₀ (pow_ne_zero _ hc)]
  · rw [div_div_cancel₀ hc]
  · rintro ⟨y, rfl, rfl⟩; rw [div_pow]
theorem reciprocalPoly_rootMultiset_eq_expand (h : 0 ∉ A) : pp (rt r A) = expand _ r (pp A) := ((ex1 _ (nz (zero_not_mem_rt hr h))).iff (ex A (nz h) hr)).2 fun n _ => by
  have := rootMultiset_map_div hr h one_ne_zero
  simp only [one_pow, one_div] at this
  rw [← this, powerSum_rootMultiset hr (by simpa using h)]
theorem back (h : 0 ∉ B) (e : ∀ n, ¬ r ∣ n → psm B n = 0) : ∃ A, 0 ∉ A ∧ B = rt r A := by
  obtain ⟨z, hz⟩ := prim (l := l) hr
  induction B using Multiset.strongInductionOn with
  | ih B ih =>
  by_cases q : B = 0
  · exact ⟨0, by simp, q⟩
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero q
  have b0 := nz h b hb
  have b1 := pow_ne_zero r b0
  obtain ⟨B', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (t := B) (hz.nthRoots_nodup b1)).2 fun x hx => by
    rw [mem_nthRoots hr] at hx
    have x0 : x / b ≠ 0 := div_ne_zero (fun e => b1 (by rw [← hx, e, zero_pow (by omega)])) b0
    rw [← inj (A := B.map (x / b * ·)) (by simpa [x0] using h) h fun n _ => ?_]
    · exact Multiset.mem_map.2 ⟨b, hb, div_mul_cancel₀ _ b0⟩
    rw [psm_map_mul₂]
    by_cases k : r ∣ n
    · obtain ⟨k, rfl⟩ := k
      rw [pow_mul, div_pow, hx, div_self b1, one_pow, one_mul]
    · rw [e n k, mul_zero])
  obtain ⟨A, a1, a2⟩ := ih B' (lt_add_of_pos_left _ (pos_iff_ne_zero.2 fun e => by
    have := (mem_nthRoots hr).2 (rfl : b ^ r = _); simp [e] at this)) (fun k => h (Multiset.mem_add.2 (.inr k))) fun n k => by
      have := e n k
      rwa [psm_add_eq, ps1 hr b1 (n := n) (Nat.pos_of_ne_zero fun z => k (z ▸ dvd_zero r)), if_neg k, zero_add] at this
  exact ⟨b ^ r ::ₘ A, by simp [a1, b1.symm], by rw [rt, Multiset.cons_bind, a2, rt]⟩
omit hr in
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.f0_holds₂ : F0 := by
  intro l r _ hr
  refine ⟨fun A h => ⟨_, zero_not_mem_rt hr h, reciprocalPoly_rootMultiset_eq_expand hr h⟩, fun B h e => ?_, fun A B hA hB e => ?_⟩
  · obtain ⟨A, a, rfl⟩ := back hr h e
    exact ⟨A, a, reciprocalPoly_rootMultiset_eq_expand hr a⟩
  rw [← reciprocalPoly_rootMultiset_eq_expand hr hA] at e
  obtain rfl : B = rt r A := le_antisymm (le_of_reciprocalPoly_dvd hB (zero_not_mem_rt hr hA) e.dvd) (le_of_reciprocalPoly_dvd (zero_not_mem_rt hr hA) hB e.symm.dvd)
  refine ⟨card_rootMultiset hr, fun _ => mem_rootMultiset_iff hr, powerSum_rootMultiset hr hA, fun c => ?_⟩
  by_cases hc : c = 0
  · simp [hc, pp, zero_pow (show r ≠ 0 by omega)]
  · rw [← rootMultiset_map_div hr hA hc, reciprocalPoly_rootMultiset_eq_expand hr fun k => dv0 A (nz hA) (pow_ne_zero r hc) 0 k rfl]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.MultisetOfRthRoots
