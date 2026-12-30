import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.PositiveSemidefiniteForms
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
namespace Wall
variable {n : ℕ}
variable {p q : Fin n}
def DiffersByRootMultiple (p q : Fin n) (a c : WeightLattice n) : Prop := (∀ j, j ≠ p → j ≠ q → a j = c j) ∧ a p + a q = c p + c q
theorem unitVector_comp_swap (i : Fin n) : e1 i ∘ Equiv.swap p q = e1 (Equiv.swap p q i) := funext fun j => by simp [e1, Pi.single_apply, Equiv.swap_apply_eq_iff]
theorem comp_swap_eq_of_wall {c : WeightLattice n} (h : c p = c q) : c ∘ Equiv.swap p q = c := funext fun j => by simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp [*]
theorem inv (pq : p ≠ q) {G : Type} [AddCommGroup G] {β : WeightLattice n → WeightLattice n → G} {D : ℤ} (sy : ∀ a c, β a c = β c a) (ad : ∀ a c, ∑ i, β (a + e1 i) c = ∑ i, β a (c - e1 i))
    (cl : ∀ a c, ¬DiffersByRootMultiple p q a c → β a c = 0) (z : ∀ a c, D ≤ a p - a q → D ≤ c p - c q → β a c = 0) (κ : WeightLattice n) : ∀ a c, β (a + κ) (c + κ ∘ Equiv.swap p q) = β a c := by
  have c0 : ∀ a c i, ¬DiffersByRootMultiple p q (a + e1 i) c → β (a + e1 i) c - β a (c - e1 i) = 0 := fun a c i h => by
    rw [cl _ _ h, cl _ _ fun k => h ⟨fun j x y => by have := k.1 j x y; simp only [Pi.add_apply, Pi.sub_apply] at *; omega, by have := k.2; simp only [Pi.add_apply, Pi.sub_apply] at *; omega⟩, sub_zero]
  have s0 : ∀ a c, ∑ i, (β (a + e1 i) c - β a (c - e1 i)) = 0 := fun a c => by rw [Finset.sum_sub_distrib, ad, sub_self]
  have h0 : ∀ a c j, j ≠ p → j ≠ q → β (a + e1 j) c - β a (c - e1 j) = 0 := fun a c j x y => by
    by_cases h : DiffersByRootMultiple p q (a + e1 j) c
    · rw [← s0 a c, Finset.sum_eq_single j (fun i _ e => c0 a c i fun k => ?_) (by simp)]
      have := h.1 j x y; have := k.1 j x y; simp [e1, e.symm] at *; omega
    · exact c0 a c j h
  have h1 : ∀ a c, β (a + e1 q) (c + e1 p) - β a c = -(β (c + (e1 p - e1 q) + e1 q) (a + e1 p) - β (c + (e1 p - e1 q)) a) := fun a c => by
    have := s0 a (c + e1 p)
    rw [Finset.sum_eq_add p q pq (fun j _ e => h0 _ _ j e.1 e.2) (by simp) (by simp), add_sub_cancel_right, add_sub_assoc, sy (a + e1 p), sy a (c + _)] at this
    rw [add_assoc c, sub_add_cancel, eq_neg_iff_add_eq_zero, ← this]; abel
  have h2 : ∀ (k : ℕ) a c, D ≤ a p - a q + k - 1 → D ≤ c p - c q + k → β (a + e1 q) (c + e1 p) - β a c = 0 := fun k => by
    induction k with
    | zero => intro a c x y; rw [z, z, sub_zero] <;> simp [e1, pq, pq.symm] at * <;> omega
    | succ k ih => intro a c x y; rw [h1, h1, neg_neg, ih] <;> simp [e1, pq, pq.symm] at * <;> omega
  have h3 : ∀ a c, β (a + e1 q) (c + e1 p) = β a c := fun a c => sub_eq_zero.1 (h2 ((D - (a p - a q)).natAbs + (D - (c p - c q)).natAbs + 1) a c (by omega) (by omega))
  have h4 : ∀ i a c, β (a + e1 i) (c + e1 i ∘ Equiv.swap p q) = β a c := fun i a c => by
    rw [unitVector_comp_swap, Equiv.swap_apply_def]; split_ifs with x y
    · rw [x, sy, h3, sy]
    · rw [y, h3]
    · simpa [sub_eq_zero] using h0 a (c + e1 i) i x y
  refine xn_ind (p := fun κ => ∀ a c, β (a + κ) (c + κ ∘ Equiv.swap p q) = β a c) (by simp) (fun κ i h => ⟨fun a c => ?_, fun a c => ?_⟩) κ
  · rw [Pi.add_comp, ← add_assoc, ← add_assoc, h4, h]
  · rw [← h4 i, ← h a c, Pi.sub_comp]; congr 1 <;> abel
theorem exists_folner_box_on_wall (r : Fin n → Fin n) (rr : ∀ i, r (r i) = r i) (L : ℕ) : ∃ S : Finset (WeightLattice n), S.Nonempty ∧ (∀ c ∈ S, c ∘ r = c) ∧ ∀ j, r j = j → (L * S.card : ℤ) ≤ (L + 1) * (S.filter (· + e1 j ∘ r ∈ S)).card := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (WeightLattice n), ∀ c, c ∈ S ↔ ∀ i, 0 ≤ c i ∧ c i ≤ L ∧ c (r i) = c i :=
    ⟨(Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) L).filter fun c => ∀ i, c (r i) = c i, fun c => by simp [forall_and, and_assoc]⟩
  refine ⟨S, ⟨0, by simp [hS]⟩, fun c m => funext fun i => ((hS c).1 m i).2.2, fun j e => ?_⟩
  have a := Finset.card_filter_add_card_filter_not (s := S) (· + e1 j ∘ r ∈ S)
  have k : ∀ c ∈ S.filter (¬· + e1 j ∘ r ∈ S), c j = L := fun c m => by_contra fun z => by
    simp only [Finset.mem_filter, hS] at m
    refine m.2 fun i => ?_
    have := m.1 i; have := m.1 j
    simp only [e1, Pi.add_apply, Function.comp_apply, Pi.single_apply, rr]; split_ifs with y
    · subst y; omega
    · omega
  have b := Finset.card_le_card_of_injOn (s := S.filter (¬· + e1 j ∘ r ∈ S) ×ˢ Finset.range (L + 1)) (t := S) (fun x => x.1 - (x.2 : ℤ) • e1 j ∘ r) (fun x m => by
    have m := Finset.mem_product.1 m
    have := k _ m.1; have := Finset.mem_range.1 m.2
    refine (hS _).2 fun i => ?_
    have := (hS _).1 (Finset.mem_filter.1 m.1).1 i
    simp only [e1, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Pi.single_apply, rr, smul_eq_mul]; split_ifs with y
    · subst y; omega
    · omega) fun x m y m' z => by
    have : x.2 = y.2 := by have := congrFun z j; simp [e1, e, k _ (Finset.mem_product.1 m).1, k _ (Finset.mem_product.1 m').1] at this; exact this
    exact Prod.ext (by simpa [this] using z) this
  rw [Finset.card_product, Finset.card_range] at b
  zify at a b; nlinarith
theorem exists_folner_set (pq : p ≠ q) (L : ℕ) : ∃ S : Finset (WeightLattice n), S.Nonempty ∧ (∀ c ∈ S, c p = c q) ∧ (L * S.card : ℤ) ≤ (L + 1) * (S.filter (· + (e1 p + e1 q) ∈ S)).card ∧
    ∀ j ∈ (Finset.univ.erase p).erase q, (L * S.card : ℤ) ≤ (L + 1) * (S.filter (· + e1 j ∈ S)).card := by
  obtain ⟨S, ne, w, f⟩ := exists_folner_box_on_wall (fun i => if i = p then q else i) (fun i => by split_ifs <;> simp_all) L
  refine ⟨S, ne, fun c m => by simpa using (congrFun (w c m) p).symm, ?_, fun j m => ?_⟩
  · rw [show e1 p + e1 q = (e1 q ∘ fun i => if i = p then q else i) by ext i; simp only [e1, Function.comp_apply, Pi.add_apply, Pi.single_apply]; split_ifs <;> simp_all]
    exact f q (by simp)
  · simp only [Finset.mem_erase] at m
    rw [show e1 j = (e1 j ∘ fun i => if i = p then q else i) by ext i; simp only [e1, Function.comp_apply, Pi.single_apply]; split_ifs <;> simp_all]
    exact f j (by simp [m])
theorem th0 (pq : p ≠ q) {θ : WeightLaurentPolynomials n →+ ℤ} (cl : ∀ κ, ¬DiffersByRootMultiple p q κ 0 → θ (tm κ) = 0) {Y} (hY : Y = tm (e1 p) + tm (e1 q)) (c : WeightLattice n) (h : c p = c q) (x y z u v : ℕ) :
    θ (tm c * (x * Y + y * bar Y + z * (Y * Y * bar Y) + u + v * (Y * bar Y))) = if c = 0 then u * θ 1 + v * θ (Y * bar Y) else 0 := by
  have od : ∀ κ : WeightLattice n, κ p + κ q ≠ 0 → θ (tm κ) = 0 := fun κ h => cl κ fun k => h (by simpa using k.2)
  have ev : ∀ κ : WeightLattice n, c ≠ 0 → DiffersByRootMultiple p q κ 0 → θ (tm (c + κ)) = 0 := fun κ z k => cl _ fun l => z (funext fun j => by
    have := k.1 j; have := l.1 j; have := k.2; have := l.2
    by_cases x : j = p <;> by_cases y : j = q <;> simp [x, y] at * <;> omega)
  have o : θ (tm c * Y) = 0 ∧ θ (tm c * bar Y) = 0 ∧ θ (tm c * (Y * Y * bar Y)) = 0 := by
    simp only [hY, map_add, bar_monomial₂, mul_add, add_mul, ← monomial_add_weight]
    simp (disch := simp [e1, pq, pq.symm]; omega) only [od, add_zero, and_self]
  rw [← mul_one (u : WeightLaurentPolynomials n)]
  simp only [← nsmul_eq_mul, mul_add, mul_smul_comm, map_add, map_nsmul, o, nsmul_zero, zero_add]
  split_ifs with e
  · rw [e, monomial_zero_weight, one_mul, one_mul]
  · simp only [hY, map_add, bar_monomial₂, mul_add, add_mul, ← monomial_zero_weight, ← monomial_add_weight]
    rw [ev _ e, ev _ e, ev _ e, ev _ e, ev _ e] <;> simp +contextual [DiffersByRootMultiple, e1, pq, pq.symm]
end Wall
end UnramifiedPlaces.BasedRingRigidity
