import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.PositiveSemidefiniteForms
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.GenericMaps.AlgebraicRelations
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.VandermondeAlternant
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.Wall
open Finset Filter ChamberAlternants
variable {n : ℕ}
def lv (v : WeightLattice n) (θ : ℤ) : WeightLattice n →+ ℤ := ∑ x with θ ≤ v x, Pi.evalAddMonoidHom (fun _ => ℤ) x
theorem lv_eq_sum_ite₂ (v : WeightLattice n) (θ : ℤ) (μ : WeightLattice n) : lv v θ μ = ∑ x, if θ ≤ v x then μ x else 0 := by rw [← sum_filter]; simp [lv]
theorem level_unitVector_mem_unit_interval (v : WeightLattice n) (θ : ℤ) (i) : 0 ≤ lv v θ (e1 i) ∧ lv v θ (e1 i) ≤ 1 := by
  rw [lv_eq_sum_ite₂, sum_eq_single i (fun x _ h => by simp [e1, h]) (by simp)]; split_ifs <;> simp [e1]
theorem lv_comp_eq_or_lv_comp_self_lt (v : WeightLattice n) (θ : ℤ) (w : CoordinatePermutations n) : (∀ μ : WeightLattice n, lv v θ (μ ∘ w) = lv v θ μ) ∨ lv v θ (v ∘ w) < lv v θ v := by
  by_cases c : ∀ x, θ ≤ v x ↔ θ ≤ v (w x)
  · exact .inl fun μ => by rw [lv_eq_sum_ite₂, lv_eq_sum_ite₂, ← Equiv.sum_comp w fun x => if θ ≤ v x then μ x else 0]; simp only [← c, Function.comp]
  · obtain ⟨x, hx⟩ := not_forall.1 c
    have e : ∀ μ : WeightLattice n, ∑ x, (if θ ≤ v x then 2 * μ x + (1 - 2 * θ) else 0) = 2 * lv v θ μ + lv v θ fun _ => 1 - 2 * θ := fun μ => by
      rw [lv_eq_sum_ite₂, lv_eq_sum_ite₂, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
    have : ∑ x, (if θ ≤ v x then 2 * (v ∘ w) x + (1 - 2 * θ) else 0) < ∑ x, (if θ ≤ v (w x) then 2 * v (w x) + (1 - 2 * θ) else 0) :=
      sum_lt_sum (fun x _ => by simp only [Function.comp]; split_ifs <;> omega) ⟨x, mem_univ _, by simp only [Function.comp]; split_ifs <;> omega⟩
    rw [Equiv.sum_comp w fun x => if θ ≤ v x then 2 * v x + (1 - 2 * θ) else 0, e, e] at this
    exact .inr (by omega)
def HasLinearFormDegree (l : WeightLattice n →+ ℤ) (f : WeightLaurentPolynomials n) (d : ℤ) : Prop := (∃ ν, f.coeff ν ≠ 0 ∧ l ν = d) ∧ ∀ ν, f.coeff ν ≠ 0 → l ν ≤ d
variable {l : WeightLattice n →+ ℤ} {f g : WeightLaurentPolynomials n} {d e : ℤ}
theorem HasLinearFormDegree.uq (p : HasLinearFormDegree l f d) (q : HasLinearFormDegree l f e) : d = e := let ⟨_, a, b⟩ := p.1; let ⟨_, a', b'⟩ := q.1; le_antisymm (b ▸ q.2 _ a) (b' ▸ p.2 _ a')
theorem HasLinearFormDegree.neg (p : HasLinearFormDegree l f d) : HasLinearFormDegree l (-f) d := by simpa [HasLinearFormDegree] using p
theorem exists_hasLinearFormDegree (l : WeightLattice n →+ ℤ) (h : f ≠ 0) : ∃ d, HasLinearFormDegree l f d := by
  obtain ⟨a, m, k⟩ := exists_max_image f.coeff.support l (Finsupp.support_nonempty_iff.2 fun z => h (AddMonoidAlgebra.coeff_injective z))
  exact ⟨_, ⟨a, Finsupp.mem_support_iff.1 m, rfl⟩, fun ν z => k ν (Finsupp.mem_support_iff.2 z)⟩
theorem HasLinearFormDegree.lex (p : HasLinearFormDegree l f d) : ∃ a, f.coeff a ≠ 0 ∧ l a = d ∧ ∀ ν, f.coeff ν ≠ 0 → l ν = d → toLex ν ≤ toLex a := by
  obtain ⟨a, m, k⟩ := exists_max_image {ν ∈ f.coeff.support | l ν = d} toLex (p.1.imp fun _ h => mem_filter.2 ⟨Finsupp.mem_support_iff.2 h.1, h.2⟩)
  exact ⟨a, Finsupp.mem_support_iff.1 (mem_filter.1 m).1, (mem_filter.1 m).2, fun ν x y => k ν (mem_filter.2 ⟨Finsupp.mem_support_iff.2 x, y⟩)⟩
theorem HasLinearFormDegree.mul (p : HasLinearFormDegree l f d) (q : HasLinearFormDegree l g e) : HasLinearFormDegree l (f * g) (d + e) := by
  obtain ⟨a, a0, a1, a2⟩ := p.lex
  obtain ⟨c, c0, c1, c2⟩ := q.lex
  refine ⟨⟨a + c, ?_, by rw [map_add, a1, c1]⟩, fun ν h => ?_⟩
  · rw [G.co_mul, sum_eq_single_of_mem c (Finsupp.mem_support_iff.2 c0) fun b hb o => ?_, add_sub_cancel_right]
    · exact mul_ne_zero c0 a0
    by_contra z
    have x := p.2 _ (right_ne_zero_of_mul z)
    have y := q.2 _ (left_ne_zero_of_mul z)
    have s : l (a + c - b) = d + e - l b := by rw [map_sub, map_add, a1, c1]
    have u : toLex a + toLex c - toLex b ≤ toLex a := a2 (a + c - b) (right_ne_zero_of_mul z) (by omega)
    rw [add_sub_assoc, add_le_iff_nonpos_right, sub_nonpos] at u
    exact o (toLex.injective (le_antisymm (c2 b (left_ne_zero_of_mul z) (by omega)) u))
  · rw [G.co_mul] at h
    obtain ⟨b, -, z⟩ := exists_ne_zero_of_sum_ne_zero h
    have := add_le_add (p.2 _ (right_ne_zero_of_mul z)) (q.2 b (left_ne_zero_of_mul z))
    rwa [← map_add, sub_add_cancel] at this
theorem co_ac (w : CoordinatePermutations n) (f : WeightLaurentPolynomials n) (η) : ((gl n).act w f).coeff η = f.coeff (η ∘ w) := co_act (y := gl n) w f η
theorem top {B : Br} (L : B.Lat n) : ∃ g : ℤ, ∀ (v : WeightLattice n) (θ : ℤ), ∃ (H : B.E → ℤ) (c : ℤ), (∀ u s, B.b.repr (B.x * B.b u) s ≠ 0 → H u ≤ H s ∧ H s ≤ H u + 1) ∧ ∀ σ a, ∀ᶠ t : ℕ in atTop, t • v + a ∈ DeepChamber σ g → ∀ u, (L.Ψ (B.b u) = L.j (tm (t • v + a)) ∨ L.Ψ (B.b u) = -L.j (tm (t • v + a))) → H u = lv v θ (t • v + a) + c := by
  obtain ⟨r, hr⟩ := bdd L.h.coeff.support
  refine ⟨2 * r + 1, fun v θ => ?_⟩
  choose H hH using fun u => exists_hasLinearFormDegree (lv v θ) (L.gn.ne u)
  obtain ⟨dh, ⟨η, η0, η1⟩, hh⟩ := exists_hasLinearFormDegree (lv v θ) L.h0
  obtain ⟨dV, hV⟩ := exists_hasLinearFormDegree (lv v θ) (gl_alt (n := n)).2.1
  have st : ∀ (y : B.A) (ε : Fin n → WeightLattice n) u s, 0 ≤ B.b.repr y → L.Ψ y = ∑ i, tm (ε i) → B.b.repr (y * B.b u) s ≠ 0 → ∃ i, H s ≤ H u + lv v θ (ε i) := fun y ε u s p e m => by
    obtain ⟨ν, ν0, ν1⟩ := (hH s).1
    have := ((L.gn.2.2.1 s ν).lt_of_ne' ν0).trans_le (L.gn.le (B.pos_mul p (B.pos_b u)) m ν)
    rw [map_mul, e, mul_comm, mul_sum, co_sum] at this
    obtain ⟨i, -, z⟩ := exists_ne_zero_of_sum_ne_zero this.ne'
    have := (hH u).2 _ (coeff_mul_monomial_weight _ _ _ ▸ z)
    exact ⟨i, by rw [map_sub, ν1] at this; omega⟩
  refine ⟨H, dh - dV, fun u s m => ⟨?_, ?_⟩, fun σ a => ?_⟩
  · obtain ⟨i, h⟩ := st (B.s B.x) (fun i => -e1 i) s u B.pos_y (by rw [L.gn.2.1, L.gn.1, es1, map_sum]; exact sum_congr rfl fun i _ => K.map_term_addMonoidHom _ _) (B.repr_mul_basis_reciprocity _ _ _ ▸ m)
    rw [map_neg] at h; have := (level_unitVector_mem_unit_interval v θ i).1; omega
  · obtain ⟨i, h⟩ := st B.x e1 u s B.pos_x (L.gn.1.trans es1) m
    have := (level_unitVector_mem_unit_interval v θ i).2; omega
  have up : ∀ᶠ t : ℕ in atTop, ∀ w : CoordinatePermutations n, ∀ κ ∈ L.h.coeff.support, lv v θ ((κ + (t • v + a)) ∘ w) ≤ lv v θ (t • v + a) + dh :=
    eventually_all.2 fun w => (eventually_all_finset _).2 fun κ m => by
      rcases lv_comp_eq_or_lv_comp_self_lt v θ w with c | c
      · exact .of_forall fun t => by rw [c, map_add, add_comm]; exact add_le_add_right (hh κ (Finsupp.mem_support_iff.1 m)) _
      · filter_upwards [eventually_ge_atTop (lv v θ ((κ + a) ∘ w) - lv v θ a - dh).toNat] with t ht
        rw [show (κ + (t • v + a)) ∘ w = t • (v ∘ w) + (κ + a) ∘ w by ext; simp; ring, map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
        have := Int.toNat_le.1 ht
        nlinarith [Int.natCast_nonneg t]
  filter_upwards [up] with t up ch u hu
  generalize t • v + a = μ at *
  have co : ∀ ν, (van n * L.j (tm μ)).coeff ν = ∑ w : L.W, (w.1.sign : ℤ) * L.h.coeff (ν ∘ w.1 - μ) := fun ν => by
    rw [L.hj, co_sum]; exact sum_congr rfl fun w _ => by rw [coeff_zsmul_laurent, co_ac, coeff_mul_monomial_weight]
  have D : HasLinearFormDegree (lv v θ) (van n * L.j (tm μ)) (lv v θ μ + dh) := by
    refine ⟨⟨μ + η, ?_, by rw [map_add, η1]⟩, fun ν h => ?_⟩
    · rw [co, sum_eq_single 1 (fun w _ o => ?_) (by simp)]
      · simpa using η0
      by_contra z
      obtain ⟨x, hx⟩ : ∃ x, w.1 x ≠ x := not_forall.1 fun k => o (Subtype.ext (Equiv.ext k))
      have a1 := abs_le.1 (hr _ (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul z)) x)
      have a2 := abs_le.1 (hr _ (Finsupp.mem_support_iff.2 η0) (w.1 x))
      simp only [Pi.sub_apply, Function.comp, Pi.add_apply] at a1
      rcases lt_or_gt_of_ne (σ.symm.injective.ne hx) with k | k <;> (have := ch _ _ k; simp only [Equiv.apply_symm_apply] at this; omega)
    · rw [co] at h
      obtain ⟨w, -, z⟩ := exists_ne_zero_of_sum_ne_zero h
      have := up w.1.symm _ (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul z))
      rwa [sub_add_cancel, show (ν ∘ w.1) ∘ w.1.symm = ν by ext; simp] at this
  have := hV.mul (hH u)
  rcases hu with e | e <;> rw [e] at this
  · have := this.uq D; omega
  · rw [mul_neg] at this; have := this.uq D.neg; omega
end UnramifiedPlaces.BasedRingRigidity.Wall
