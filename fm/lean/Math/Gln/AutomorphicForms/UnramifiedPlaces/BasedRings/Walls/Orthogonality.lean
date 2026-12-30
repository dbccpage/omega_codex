import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Walls.LinearFormDegree
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.Wall
open Finset Filter ChamberAlternants
variable {n : ℕ} {p q : Fin n}
theorem dn (D : ℤ) {P : WeightLattice n → Prop} (z : ∀ a, D ≤ a p - a q → P a) (s : ∀ a, (∀ c, a p - a q < c p - c q → P c) → P a) (a) : P a := by
  induction h : (D - (a p - a q)).toNat using Nat.strong_induction_on generalizing a with
  | _ m ih => exact (le_or_gt D (a p - a q)).elim (z a) fun l => s a fun c k => ih _ (by omega) c rfl
theorem ch {v : WeightLattice n} {τ : CoordinatePermutations n} {i k : Fin n} (e : v (τ i) = v (τ k)) (d : ∀ x y, x < y → v (τ y) < v (τ x) ∨ x = i ∧ y = k) {a : WeightLattice n} {g : ℤ} (h : a (τ k) + g ≤ a (τ i)) :
    ∀ᶠ t : ℕ in atTop, t • v + a ∈ DeepChamber τ g := eventually_all.2 fun x => eventually_all.2 fun y => by
  filter_upwards [eventually_ge_atTop (a (τ y) + g - a (τ x)).toNat] with t ht l
  have := Int.toNat_le.1 ht
  show t • v _ + a _ + g ≤ t • v _ + a _
  rw [nsmul_eq_mul, nsmul_eq_mul]
  rcases d x y l with c | ⟨rfl, rfl⟩
  · nlinarith [Int.natCast_nonneg t]
  · rw [e]; omega
theorem geo (σ : CoordinatePermutations n) {i k : Fin n} (e : k.1 = i.1 + 1) : ∃ v : WeightLattice n, v (σ i) = v (σ k) ∧ (∀ a c, (∀ θ, lv v θ a = lv v θ c) → (∀ j, j ≠ σ i → j ≠ σ k → a j = c j) ∧ a (σ i) + a (σ k) = c (σ i) + c (σ k)) ∧ (∀ a g, g ≤ a (σ i) - a (σ k) → ∀ᶠ t : ℕ in atTop, t • v + a ∈ DeepChamber σ g) ∧ ∀ a g, a (σ i) - a (σ k) ≤ -g → ∀ᶠ t : ℕ in atTop, t • v + a ∈ DeepChamber (σ * Equiv.swap i k) g := by
  let y : WeightLattice n := fun x => if k.1 ≤ x.1 then 1 - x.1 else -x.1
  have y0 : y i = y k := by simp only [y]; split_ifs <;> omega
  have y1 : ∀ x z, x < z → y z < y x ∨ x = i ∧ z = k := fun x z l => by
    simp only [y, Fin.ext_iff]; rw [Fin.lt_def] at l; split_ifs <;> omega
  have y2 : ∀ x z, y x = y z → x = z ∨ (x = i ∨ x = k) ∧ (z = i ∨ z = k) := fun x z => by
    simp only [y, Fin.ext_iff]; split_ifs <;> omega
  have y3 : ∀ x, (y ∘ σ.symm) ((σ * Equiv.swap i k) x) = y x := fun x => by
    simp only [Function.comp, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]; exact Equiv.apply_swap_eq_self y0 x
  have ik : i ≠ k := fun h => by rw [h] at e; omega
  refine ⟨y ∘ σ.symm, by simpa using y0, fun a c h => ?_, fun a g h => ch (i := i) (k := k) (by simpa using y0) (by simpa using y1) (by omega),
    fun a g h => ch (i := i) (k := k) (by rw [y3, y3, y0]) (by simpa only [y3] using y1) (by simp; omega)⟩
  have f : ∀ (a : WeightLattice n) θ, ∑ x with y x = θ, a (σ x) = lv (y ∘ σ.symm) θ a - lv (y ∘ σ.symm) (θ + 1) a := fun a θ => by
    rw [lv_eq_sum_ite₂, lv_eq_sum_ite₂, ← sum_sub_distrib, sum_filter, ← Equiv.sum_comp σ.symm]
    exact sum_congr rfl fun x _ => by simp only [Function.comp, Equiv.apply_symm_apply]; split_ifs <;> omega
  have g : ∀ θ, ∑ x with y x = θ, a (σ x) = ∑ x with y x = θ, c (σ x) := fun θ => by rw [f, f, h, h]
  refine ⟨fun j u w => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := σ.surjective j
    have := g (y j)
    rwa [show ({x | y x = y j} : Finset _) = {j} from Finset.ext fun x => by
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => (y2 _ _ h).elim id fun h => h.2.elim (fun h => absurd (congrArg σ h) u) fun h => absurd (congrArg σ h) w, fun h => h ▸ rfl⟩, sum_singleton, sum_singleton] at this
  · have := g (y i)
    rwa [show ({x | y x = y i} : Finset _) = {i, k} from Finset.ext fun x => by
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun h => (y2 _ _ h).elim .inl (·.1), fun h => h.elim (· ▸ rfl) (· ▸ y0.symm)⟩, sum_pair ik, sum_pair ik] at this
theorem blk_mul {B : Br} {x r : B.A} {s} (h : B.b.repr (x * r) s ≠ 0) : ∃ u, B.b.repr r u ≠ 0 ∧ B.b.repr (x * B.b u) s ≠ 0 := by
  rw [B.eq_sum r, mul_sum, map_sum, Finsupp.finset_sum_apply] at h
  obtain ⟨u, m, z⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, Finsupp.mem_support_iff.1 m, fun e => z (by rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, e, smul_zero])⟩
theorem blk_sum {B : Br} {r : B.A} {f : Fin n → B.A} (h : r = ∑ i, f i) {s i} (m : B.b.repr (f i) s ≠ 0) : B.b.repr r s ≠ 0 ∨ ∃ j ≠ i, B.b.repr (f j) s ≠ 0 := by
  by_contra! k
  rw [h, map_sum, Finsupp.finset_sum_apply, sum_eq_single i (fun j _ => k.2 j) (by simp)] at k
  exact m k.1
variable (pq : p ≠ q)
include pq
theorem gx (a : WeightLattice n) : a p - a q < (a - e1 q) p - (a - e1 q) q ∧ ∀ j ≠ q, a p - a q < (a - e1 q + e1 j) p - (a - e1 q + e1 j) q :=
  ⟨by simp [e1, pq], fun j h => by simp only [e1, Pi.add_apply, Pi.sub_apply, Pi.single_apply, pq, h.symm, if_true, if_false]; split_ifs <;> omega⟩
theorem gy (a : WeightLattice n) : a p - a q < (a + e1 p) p - (a + e1 p) q ∧ ∀ j ≠ p, a p - a q < (a + e1 p - e1 j) p - (a + e1 p - e1 j) q :=
  ⟨by simp [e1, pq.symm], fun j h => by simp only [e1, Pi.add_apply, Pi.sub_apply, Pi.single_apply, pq.symm, h.symm, if_true, if_false]; split_ifs <;> omega⟩
def ex {M : Type} [AddCommGroup M] (X : M → M) (D : ℤ) (F : WeightLattice n → M) (a : WeightLattice n) : M :=
  if _h : D ≤ a p - a q ∨ p = q then F a else X (ex X D F (a - e1 q)) - ∑ j : {j // j ≠ q}, ex X D F (a - e1 q + e1 j)
termination_by (D - (a p - a q)).toNat
decreasing_by
  · have := (gx (not_or.1 _h).2 a).1; omega
  · have := (gx (not_or.1 _h).2 a).2 j j.2; omega
theorem ext {M : Type} [AddCommGroup M] (X : M → M) (D : ℤ) (F : WeightLattice n → M) : ∃ J : WeightLattice n → M, (∀ a, D ≤ a p - a q → J a = F a) ∧ ∀ a, a p - a q ≤ D → X (J a) = ∑ i, J (a + e1 i) := by
  refine ⟨ex (p := p) (q := q) X D F, fun a h => by rw [ex, dif_pos (.inl h)], fun a h => ?_⟩
  have := (gx pq (a + e1 q)).1
  rw [Fintype.sum_eq_add_sum_subtype_ne _ q, ex.eq_1 X D F (a + e1 q), dif_neg (not_or.2 ⟨by rw [add_sub_cancel_right] at this; omega, pq⟩), add_sub_cancel_right, sub_add_cancel]
theorem uq {A : Type} [Ring A] {x : A} {E : WeightLattice n → ℕ → A} {D : ℤ} (X : ∀ a, ∀ᶠ t in atTop, x * E a t = ∑ i, E (a + e1 i) t) (z : ∀ a, D ≤ a p - a q → ∀ᶠ t in atTop, E a t = 0) (a) : ∀ᶠ t in atTop, E a t = 0 := by
  refine dn D z (fun a ih => ?_) a
  filter_upwards [X (a - e1 q), ih _ (gx pq a).1, eventually_all.2 fun j : {j // j ≠ q} => ih _ ((gx pq a).2 j j.2)] with t u v w
  rw [v, mul_zero, sum_eq_single q (fun j _ h => w ⟨j, h⟩) (by simp), sub_add_cancel] at u
  exact u.symm
theorem ort {B : Br} {K : WeightLattice n → ℕ → B.A} {D : ℤ} {v : WeightLattice n} {θ : ℤ} (e : v p = v q) {H : B.E → ℤ} (st : ∀ u s, B.b.repr (B.x * B.b u) s ≠ 0 → H u ≤ H s ∧ H s ≤ H u + 1) {c : ℕ → ℤ}
    (X : ∀ a, ∀ᶠ t in atTop, B.x * K a t = ∑ i, K (a + e1 i) t) (Y : ∀ a, ∀ᶠ t in atTop, B.s B.x * K a t = ∑ i, K (a - e1 i) t)
    (z : ∀ a, D ≤ a p - a q → ∀ᶠ t in atTop, ∀ u, B.b.repr (K a t) u ≠ 0 → H u = lv v θ a + c t) (a a') (h : lv v θ a ≠ lv v θ a') : ∀ᶠ t in atTop, B.ip (K a t) (K a' t) = 0 := by
  have d : lv v θ (e1 p) = lv v θ (e1 q) := by
    rw [lv_eq_sum_ite₂, lv_eq_sum_ite₂, sum_eq_single p (fun x _ h => by simp [e1, h]) (by simp), sum_eq_single q (fun x _ h => by simp [e1, h]) (by simp), e]; simp [e1]
  have al := dn D z fun a ih => by
    filter_upwards [X (a - e1 q), Y (a + e1 p), ih _ (gx pq a).1, eventually_all.2 fun j : {j // j ≠ q} => ih _ ((gx pq a).2 j j.2),
      ih _ (gy pq a).1, eventually_all.2 fun j : {j // j ≠ p} => ih _ ((gy pq a).2 j j.2)] with t x y x0 x1 y0 y1 s m
    have lx : lv v θ (a - e1 q) + c t ≤ H s ∧ H s ≤ lv v θ (a - e1 q) + c t + 1 := by
      rcases blk_sum x (i := q) (s := s) (by rwa [sub_add_cancel]) with k | ⟨j, o, k⟩
      · obtain ⟨u, u0, u1⟩ := blk_mul k; exact x0 u u0 ▸ st u s u1
      · have := x1 ⟨j, o⟩ s k; have := level_unitVector_mem_unit_interval v θ j; simp only [map_add] at *; omega
    have ly : H s ≤ lv v θ (a + e1 p) + c t ∧ lv v θ (a + e1 p) + c t ≤ H s + 1 := by
      rcases blk_sum y (i := p) (s := s) (by rwa [add_sub_cancel_right]) with k | ⟨j, o, k⟩
      · obtain ⟨u, u0, u1⟩ := blk_mul k; exact y0 u u0 ▸ st s u (B.repr_mul_basis_reciprocity _ _ _ ▸ u1)
      · have := y1 ⟨j, o⟩ s k; have := level_unitVector_mem_unit_interval v θ j; simp only [map_sub] at *; omega
    have := level_unitVector_mem_unit_interval v θ q
    rw [map_sub] at lx; rw [map_add] at ly; omega
  filter_upwards [al a, al a'] with t x y
  refine (B.trace_mul_star_eq_sum_repr _ _).trans (sum_eq_zero fun u m => ?_)
  by_contra k
  exact h (add_right_cancel ((x u (left_ne_zero_of_mul k)).symm.trans (y u (right_ne_zero_of_mul k))))
end UnramifiedPlaces.BasedRingRigidity.Wall
