import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.GeneralPoints
open Filter Topology Finset
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars
variable {C : Type} [NormedField C]

def dd (v : ℕ → C) (a b : ℕ) : C := v 0 * v (b + a) / (v a * v b)
theorem secondDifference_mul (v w : ℕ → C) (a b) : dd (fun j => v j * w j) a b = dd v a b * dd w a b := by simp only [dd]; ring
theorem secondDifference_inv (v : ℕ → C) (a b) : dd (fun j => (v j)⁻¹) a b = (dd v a b)⁻¹ := by simp only [dd]; ring
theorem secondDifference_pow (v : ℕ → C) (k a b : ℕ) : dd (fun j => v j ^ k) a b = dd v a b ^ k := by simp only [dd, div_pow, mul_pow]

def nr : Filter (ℕ × ℕ) := dv.bind fun N => 𝓟 {q | N ∣ q.1 ∧ N ∣ q.2}

theorem nr_iff {P : ℕ × ℕ → Prop} : (∀ᶠ q in nr, P q) ↔ ∃ N > 0, ∀ m j, N ∣ m → N ∣ j → P (m, j) := by
  simp only [nr, eventually_bind, eventually_principal]
  exact ⟨fun h => (((eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop).and h).exists.imp fun _ h => ⟨h.1, fun m j a b => h.2 _ ⟨a, b⟩⟩,
    fun ⟨N, h, k⟩ => (eventually_dv_dvd h).mono fun _ d q e => k _ _ (d.trans e.1) (d.trans e.2)⟩

def Tame (u : ℕ → ℕ → C) : Prop := ∀ᶠ a in dv, ∀ᶠ b in dv, Tendsto (fun m => dd (u m) a b / dd (u 0) a b) dv (𝓝 1)

namespace Tame
variable {u v : ℕ → ℕ → C}
theorem mul (h : Tame u) (k : Tame v) : Tame fun m j => u m j * v m j := by
  filter_upwards [h, k] with a h k; filter_upwards [h, k] with b h k
  simpa [secondDifference_mul, mul_div_mul_comm] using h.mul k
theorem inv (h : Tame u) : Tame fun m j => (u m j)⁻¹ := by
  filter_upwards [h] with a h; filter_upwards [h] with b h
  simpa only [secondDifference_inv, inv_div', inv_one] using h.inv₀ one_ne_zero
theorem congr (h : Tame u) (e : ∀ᶠ q in nr, u q.1 q.2 = v q.1 q.2) : Tame v := by
  obtain ⟨N, hN, e⟩ := nr_iff.1 e
  dsimp only at e
  filter_upwards [h, eventually_dv_dvd hN] with a h ha; filter_upwards [h, eventually_dv_dvd hN] with b h hb
  exact h.congr' ((eventually_dv_dvd hN).mono fun m hm => by simp only [dd, e, ha, hb, hb.add ha, hm, dvd_zero])
theorem const {c : ℕ → C} (h : ∀ᶠ q in nr, c q.1 ≠ 0) : Tame fun m _ => c m := by
  obtain ⟨N, hN, e⟩ := nr_iff.1 h
  exact .of_forall fun a => .of_forall fun b => tendsto_const_nhds.congr' ((eventually_dv_dvd hN).mono fun m hm => by
    simp [dd, show c m ≠ 0 from e m m hm hm, show c 0 ≠ 0 from e 0 m (dvd_zero _) hm])
theorem prod {κ : Type} (J : Finset κ) {u : κ → ℕ → ℕ → C} (h : ∀ i, Tame (u i)) : Tame fun m j => ∏ i ∈ J, u i m j := by
  induction J using Finset.cons_induction with
  | empty => exact const (c := 1) (by simp)
  | cons a J _ ih => simpa using (h a).mul ih
end Tame

section Div
open Polynomial
variable {t : C} {v w : ℕ → C} {D E : C → ℤ}

def IsDiv (t : C) (v : ℕ → C) (D : C → ℤ) : Prop := ∃ P Q : C[X], P ≠ 0 ∧ Q ≠ 0 ∧ (∀ j, v j = P.eval (t ^ j) / Q.eval (t ^ j)) ∧
  ∀ l, D l = P.rootMultiplicity l - Q.rootMultiplicity l

namespace IsDiv
theorem const {c : C} (h : c ≠ 0) : IsDiv t (fun _ => c) fun _ => 0 := ⟨.C c, .C 1, by simpa, by simp, by simp, by simp [-map_one]⟩
theorem mul (h : IsDiv t v D) (k : IsDiv t w E) : IsDiv t (fun j => v j * w j) fun l => D l + E l := by
  obtain ⟨P, Q, a, b, c, d⟩ := h; obtain ⟨P', Q', a', b', c', d'⟩ := k
  refine ⟨_, _, mul_ne_zero a a', mul_ne_zero b b', by simp [c, c', mul_div_mul_comm], fun l => ?_⟩
  simp only [d, d', rootMultiplicity_mul (mul_ne_zero a a'), rootMultiplicity_mul (mul_ne_zero b b')]; omega
theorem inv (h : IsDiv t v D) : IsDiv t (fun j => (v j)⁻¹) fun l => -D l :=
  let ⟨P, Q, a, b, c, d⟩ := h; ⟨Q, P, b, a, by simp [c], by simp [d]⟩
theorem pow (h : IsDiv t v D) (k : ℕ) : IsDiv t (fun j => v j ^ k) fun l => k * D l := by
  induction k with
  | zero => simpa using const (t := t) one_ne_zero
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul h
theorem zpow (h : IsDiv t v D) (k : ℤ) : IsDiv t (fun j => v j ^ k) fun l => k * D l := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h.pow k
  · simpa using (h.pow k).inv
open Classical in
theorem linear {z : C} (h : z ≠ 0) (q : C) : IsDiv t (fun j => z * t ^ j - q) fun l => if l * z = q then 1 else 0 := by
  have : IsDiv t (fun j => t ^ j - q / z) fun l => if l = q / z then 1 else 0 :=
    ⟨X - .C (q / z), .C 1, X_sub_C_ne_zero _, by simp, by simp, by simp [rootMultiplicity_X_sub_C, -map_one]⟩
  simpa [mul_sub, mul_div_cancel₀ _ h, eq_div_iff h] using (const h).mul this

theorem eq_zero {u : ℕ → ℕ → C} (h : IsDiv t (u 0) D) (ht : Function.Injective fun j : ℕ => t ^ j) (T : Tame u)
    (lim : ∀ a b, Tendsto (fun m => dd (u m) a b) dv (𝓝 1)) {l : C} (hl : l ≠ 0) : D l = 0 := by
  obtain ⟨P, Q, hP, hQ, e, d⟩ := h
  obtain ⟨a, a0, T⟩ := (((eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop).and T).exists
  replace T : ∀ᶠ b in dv, dd (u 0) a b = 1 := T.mono fun b h => by simpa using tendsto_nhds_unique ((lim a b).div_const _) h
  have t0 : t ^ a ≠ 0 := pow_ne_zero _ fun z => by simpa using @ht 1 2 (by simp [z])
  have ne {b} (h : dd (u 0) a b = 1) : (u 0 0 ≠ 0 ∧ u 0 (b + a) ≠ 0) ∧ u 0 a ≠ 0 ∧ u 0 b ≠ 0 := by simpa [dd] using ne_zero_of_eq_one h
  let s : C[X] := .C (t ^ a) * X + .C 0
  have s0 {P : C[X]} (h : P ≠ 0) : P.comp s ≠ 0 := by
    simpa only [s, map_zero, add_zero, ne_eq, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero t0)] using h
  have key : .C (u 0 0) * (P.comp s * Q) = .C (u 0 a) * (Q.comp s * P) := by
    refine eq_of_infinite_eval_eq _ _ (((Nat.frequently_atTop_iff_infinite.1 (T.frequently.filter_mono divisibleFilter_le_atTop)).image ht.injOn).mono ?_)
    rintro _ ⟨b, h, rfl⟩
    obtain ⟨⟨-, x⟩, -, y⟩ := ne h
    have := eq_of_div_eq_one h
    rw [e] at x y
    rw [e b, e (b + a), ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (div_ne_zero_iff.1 x).2 (div_ne_zero_iff.1 y).2,
      add_comm, pow_add] at this
    simp only [Set.mem_setOf_eq, s, eval_mul, eval_comp, eval_add, eval_C, eval_X, add_zero]
    linear_combination this
  obtain ⟨⟨x, -⟩, y, -⟩ := ne T.exists.choose_spec
  have inv (l) : D (t ^ a * l) = D l := by
    have := congrArg (rootMultiplicity l) key
    have i := mul_ne_zero (s0 hP) hQ; have j := mul_ne_zero (s0 hQ) hP
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 x) i), rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 y) j),
      rootMultiplicity_mul i, rootMultiplicity_mul j, rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ t0.isUnit,
      rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ t0.isUnit, rootMultiplicity_C, rootMultiplicity_C, add_zero] at this
    rw [d, d]; omega
  by_contra z
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (t ^ a) ^ n * l) (fun m n h => ?_) (fun n => ?_)
    (finite_setOf_isRoot (mul_ne_zero hP hQ))
  · exact Nat.eq_of_mul_eq_mul_left a0 (ht (by simpa [pow_mul, hl] using h))
  · have : D ((t ^ a) ^ n * l) = D l := by induction n <;> simp only [pow_zero, one_mul, pow_succ', mul_assoc, inv]; assumption
    by_contra r
    rw [Set.mem_setOf_eq, root_mul, not_or] at r
    exact z (by rw [← this, d, rootMultiplicity_eq_zero r.1, rootMultiplicity_eq_zero r.2, sub_self])
end IsDiv
end Div

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] {r : Rad C} {x x' α y : Chars G C} {f g U : Chars G C → C}
include hp

theorem nr_tiny (x α : Chars G C) : Tendsto (fun q : ℕ × ℕ => x ^ q.1 * α ^ q.2) nr (tiny G C) := fun S h => by
  obtain ⟨r, k⟩ := exists_characterBall_forall h
  obtain ⟨N, h, a, b⟩ := (((eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop).and ((eventually_pow_mem_characterBall x r).and (eventually_pow_mem_characterBall α r))).exists
  refine nr_iff.2 ⟨N, h, ?_⟩
  rintro _ _ ⟨m, rfl⟩ ⟨j, rfl⟩
  exact k _ (by simp only [pow_mul]; exact mul_mem (pow_mem a _) (pow_mem b _))

theorem Tame.germ (h : IsVectorFunctionOver (germ G C) U) (ne : U 1 ≠ 0) (x α : Chars G C) : Tame fun m j => U (x ^ m * α ^ j) := by
  have := nonempty_rad p C
  obtain ⟨r, k, z⟩ := (h.small.and (eventually_characterBall_forall (h.tendsto.eventually_ne ne))).exists
  have t {j : ℕ} (h : α ^ j ∈ bl G r) : Tendsto (fun m => U (x ^ m * α ^ j) / U (x ^ 0 * α ^ j)) dv (𝓝 1) := by
    simpa [z _ h] using ((k.right h).toGerm.tendsto.comp (tendsto_pow_dv_tiny x)).div_const (U (α ^ j))
  filter_upwards [eventually_pow_mem_characterBall α r] with a ha; filter_upwards [eventually_pow_mem_characterBall α r] with b hb
  convert ((@t 0 (by simp)).mul (@t (b + a) (pow_add α b a ▸ mul_mem hb ha))).mul (((t ha).mul (t hb)).inv₀ (by simp)) using 2
  · simp only [dd]; ring
  · simp

variable [CompleteSpace C] [IsAlgClosed C] [IsMulTorsionFree G]

variable (r α f) in
def DividesAlphaFree : Prop := IsVectorFunctionOver (hol G r) f ∧ ∃ g W : Chars G C → C, IsVectorFunctionOver (hol G r) g ∧ (∀ χ ∈ bl G r, f χ * g χ = W χ) ∧ (∀ χ, W (χ * α) = W χ) ∧
  ∀ᶠ χ in gen G r, W χ ≠ 0

namespace DividesAlphaFree
theorem one : DividesAlphaFree r α fun _ => 1 := ⟨.const _, _, 1, .const 1, by simp⟩
theorem ne (h : DividesAlphaFree r α f) : ∀ᶠ χ in gen G r, f χ ≠ 0 := by
  obtain ⟨-, g, W, -, e, -, z⟩ := h
  filter_upwards [z, gen_mem G r] with χ z m using left_ne_zero_of_mul (e χ m ▸ z)
theorem mul (h : DividesAlphaFree r α f) (k : DividesAlphaFree r α g) : DividesAlphaFree r α fun χ => f χ * g χ := by
  obtain ⟨a, _, W, b, c, d, e⟩ := h; obtain ⟨a', _, W', b', c', d', e'⟩ := k
  exact ⟨a.mul a', _, fun χ => W χ * W' χ, b.mul b', fun χ m => by rw [mul_mul_mul_comm, c χ m, c' χ m], by simp [d, d'], by simpa using e.and e'⟩
theorem of_dvd (h : DividesAlphaFree r α f) (hg : IsVectorFunctionOver (hol G r) g) (hU : IsVectorFunctionOver (hol G r) U) (k : ∀ χ ∈ bl G r, g χ * U χ = f χ) : DividesAlphaFree r α g :=
  let ⟨_, _, W, b, c, d⟩ := h; ⟨hg, _, W, hU.mul b, fun χ m => by rw [← mul_assoc, k χ m, c χ m], d⟩
theorem right (h : DividesAlphaFree r α f) (m : y ∈ bl G r) : DividesAlphaFree r α fun χ => f (χ * y) :=
  let ⟨a, _, W, b, c, d, e⟩ := h
  ⟨a.right m, _, fun χ => W (χ * y), b.right m, fun _ k => c _ (mul_mem k m), fun χ => by simp only [mul_right_comm χ α, d], gen_right m e⟩

theorem unit (h : DividesAlphaFree r α f) : ∀ᶠ a in dv, ∃ q q' : Chars G C → C, IsVectorFunctionOver (hol G r) q ∧ IsVectorFunctionOver (hol G r) q' ∧
    ∀ χ ∈ bl G r, f (χ * α ^ a) = f χ * q χ ∧ q χ * q' χ = 1 := by
  have ne := h.ne
  obtain ⟨hf, g, W, hg, e, inv, z⟩ := h
  replace inv (χ) (n : ℕ) : W (χ * α ^ n) = W χ := by induction n <;> simp [pow_succ, ← mul_assoc, *]
  obtain ⟨M, M0, m⟩ := (((eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop).and (eventually_pow_mem_characterBall α r)).exists
  let F (n : ℕ) := Tate.res (hf.right (pow_mem m n)).approx
  have dvd (n) : F n ∣ Tate.res (hf.mul hg).approx := ⟨Tate.res (hg.right (pow_mem m n)).approx, Subtype.ext (funext fun χ =>
    (e _ χ.2).trans (Eq.trans (by rw [← pow_mul, inv]) (e _ (mul_mem χ.2 (pow_mem m n))).symm))⟩
  have w0 : Tate.res (hf.mul hg).approx ≠ 0 := fun k =>
    let ⟨χ, z, m⟩ := (z.and (gen_mem G r)).exists; z ((e χ m).symm.trans congr($(k).1 ⟨χ, m⟩))
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (Associates.mk_ne_zero.2 w0)
  obtain ⟨i, j, ij, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n => Associates.mk (F n))
    (t := {x | x ∣ Associates.mk (Tate.res (hf.mul hg).approx)}) (fun n => Associates.mk_dvd_mk.2 (dvd n)) this.finite
  let S : Submonoid (Chars G C) :=
    { carrier := {y | y ∈ bl G r ∧ ∃ q : Chars G C → C, IsVectorFunctionOver (hol G r) q ∧ ∀ χ ∈ bl G r, f (χ * y) = f χ * q χ}
      one_mem' := ⟨one_mem _, _, .const 1, by simp⟩
      mul_mem' := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨mul_mem a a', _, b.mul (b'.right a), fun χ m => by
        rw [← mul_assoc, c' _ (mul_mem m a), c χ m, mul_assoc]⟩ }
  have mem {i j} (h : F i ∣ F j) : ((α ^ M) ^ i)⁻¹ * (α ^ M) ^ j ∈ S := by
    obtain ⟨q, hq, k⟩ := Tate.of_dvd (affinoid_ball r.2.lt) h
    have n := inv_mem (pow_mem m i)
    exact ⟨mul_mem n (pow_mem m j), _, (IsVectorFunctionOver.of_mem (A := hol G r) hq).right n, fun χ m => by simpa [mul_assoc] using k _ ((bl G r).mul_mem m n)⟩
  replace k := Associates.mk_eq_mk_iff_associated.1 k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij.le
  filter_upwards [eventually_dv_dvd (Nat.mul_pos M0 (show 0 < d by omega))] with a ⟨n, ha⟩
  obtain ⟨b, q, hq, c⟩ : α ^ a ∈ S := by simpa [ha, pow_add, pow_mul] using pow_mem (mem k.dvd) n
  obtain ⟨-, q', hq', c'⟩ : (α ^ a)⁻¹ ∈ S := by simpa [ha, pow_add, pow_mul] using pow_mem (mem k.symm.dvd) n
  refine ⟨q, _, hq, hq'.right b, fun χ m => ⟨c χ m, sub_eq_zero.1 (((hq.mul (hq'.right b)).sub (.const 1)).eq_zero
    ((ne.and (gen_mem G r)).frequently.mono fun χ h => sub_eq_zero.2 (mul_left_cancel₀ h.1 ?_)) m)⟩⟩
  rw [← mul_assoc, ← c χ h.2, ← c' _ (mul_mem h.2 b)]; simp
end DividesAlphaFree

theorem unif_ratio (hf : IsVectorFunctionOver (hol G r) f) (hg : IsVectorFunctionOver (hol G r) g) (e : ∀ χ ∈ bl G r, f χ * g χ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in tiny G C, ∀ χ ∈ bl G r, ‖(f χ)⁻¹ * f (χ * η) - 1‖ ≤ ε := by
  obtain ⟨M, h⟩ := (Tate.main G C r.1).2.2 (Tate.res hf.approx)
  obtain ⟨B, k⟩ := hg.approx.unif.bdd (affinoid_ball r.2.lt).unif
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt hε (B * M)
  filter_upwards [tiny_mem r, tiny_basis.mem_of_mem hδ] with η a b χ m
  rw [inv_eq_of_mul_eq_one_right (e χ m), ← e χ m, mul_comm (f χ), ← mul_sub]
  exact (norm_mul_le_of_le (k χ m) (h δ hδ ⟨χ, m⟩ ⟨χ * η, (bl G r).mul_mem m a⟩ η b rfl)).trans (by linarith)

omit hp [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] in
theorem prod_near {u v : ℕ → C} (u0 : ∀ l, u l ≠ 0) (v0 : ∀ l, v l ≠ 0) {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε < 1) {A k : ℕ}
    (hu : ∀ l, ‖(u l)⁻¹ * u (l + A) - 1‖ ≤ ε) (hv : ∀ l, ‖(v l)⁻¹ * v (l + A) - 1‖ ≤ ε) (tor : ∀ l, ‖((u l)⁻¹ * v l) ^ k - 1‖ ≤ ε) (t) :
    ‖∏ l ∈ range (A * (k * t)), (u l)⁻¹ * v l - 1‖ ≤ ε := by
  obtain ⟨H, _, π, h⟩ : ∃ (H : Type) (_ : CommGroup H) (π : Cˣ →* H), ∀ u, π u = 1 ↔ ‖(u : C) - 1‖ ≤ ε :=
    ⟨_, inferInstance, QuotientGroup.mk' (Pow.nearOne C ε0 ε1), fun u => (QuotientGroup.eq_one_iff u).trans Pow.mem_nearOne⟩
  lift u to ℕ → Cˣ using fun l => (u0 l).isUnit
  lift v to ℕ → Cˣ using fun l => (v0 l).isUnit
  have e (a b : Cˣ) : (a : C)⁻¹ * b = ↑(a⁻¹ * b) := by simp
  have e' (a : Cˣ) : (a : C) ^ k = ↑(a ^ k) := by simp
  simp only [e, e', ← Units.coe_prod, ← h, map_mul, map_inv, map_pow, map_prod, inv_mul_eq_one] at hu hv tor ⊢
  have pr (n) : ∏ l ∈ range (A * n), (π (u l))⁻¹ * π (v l) = (∏ l ∈ range A, (π (u l))⁻¹ * π (v l)) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, add_comm, prod_range_add, pow_succ', ← ih]; simp only [add_comm A, ← hu, ← hv]
  rw [pr, pow_mul, ← prod_pow]; simp [tor]

omit hp [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] in
theorem secondDifference_prod {F : ℕ → ℕ → C} {u v : ℕ → C} {J : Finset ℕ} {a b} (z0 : ∏ l ∈ J, F l 0 ≠ 0) (zb : ∏ l ∈ J, F l b ≠ 0)
    (hu : ∀ l, F l (0 + a) = F l 0 * u l) (hv : ∀ l, F l (b + a) = F l b * v l) : dd (fun j => ∏ l ∈ J, F l j) a b = ∏ l ∈ J, (u l)⁻¹ * v l := by
  rw [zero_add] at hu
  simp only [dd, hu, hv, prod_mul_distrib, prod_inv_distrib]; field_simp

theorem DividesAlphaFree.tame (h : DividesAlphaFree r α f) (hy : y ∈ bl G r) {M : ℕ} (M0 : 0 < M)
    (ne : ∀ᶠ q in nr, ∏ l ∈ range (q.1 / M), f (x ^ q.1 * y ^ l * α ^ q.2) ≠ 0) :
    Tame fun m j => ∏ l ∈ range (m / M), f (x ^ m * y ^ l * α ^ j) := by
  obtain ⟨N, N0, ne⟩ := nr_iff.1 ne
  have mk (u : ℕ → ℕ → C) : (∀ᶠ a in dv, ∀ᶠ b in dv, Tendsto (fun m => dd (u m) a b / dd (u 0) a b) dv (𝓝 1)) → Tame u := id
  refine mk _ (h.unit.mono ?_)
  rintro a ⟨q, q', hq, hq', e⟩
  have un {ε} := unif_ratio (ε := ε) hq hq' fun χ m => (e χ m).2
  filter_upwards [(tendsto_pow_dv_tiny α).eventually (un one_half_pos), eventually_pow_mem_characterBall α r, eventually_dv_dvd N0] with b half mb db
  suffices ∀ ε' : ℝ, 0 < ε' ∧ ε' < 1 → ∀ᶠ m in dv, dist (dd (fun j => ∏ l ∈ range (m / M), f (x ^ m * y ^ l * α ^ j)) a b /
      dd (fun j => ∏ l ∈ range (0 / M), f (x ^ 0 * y ^ l * α ^ j)) a b) 1 < ε' from Metric.tendsto_nhds.2 fun ε h =>
    Eventually.mono (this (min ε (1 / 2)) ⟨by positivity, min_lt_of_right_lt one_half_lt_one⟩) fun m k => k.trans_le (min_le_left ..)
  intro ε' hε'
  obtain ⟨ε, ε0, ε1⟩ := exists_between hε'.1
  obtain ⟨A, A0, hA⟩ := (((eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop).and ((tendsto_pow_dv_tiny y).eventually (un ε0))).exists
  obtain ⟨k, hk⟩ := (Pow.eventually_pow p C one_half_lt_one ε0).exists
  filter_upwards [eventually_pow_mem_characterBall x r, eventually_dv_dvd N0, eventually_dv_dvd (Nat.mul_pos M0 (Nat.mul_pos A0 (pow_pos hp.out.pos k)))] with m mx dm ⟨t, ht⟩
  have mem (l : ℕ) := mul_mem mx (pow_mem hy l)
  have m0 : α ^ 0 ∈ bl G r := by simp
  have st {j : ℕ} (h : α ^ j ∈ bl G r) (l : ℕ) : f (x ^ m * y ^ l * α ^ (j + a)) = f (x ^ m * y ^ l * α ^ j) * q (x ^ m * y ^ l * α ^ j) := by
    rw [pow_add, ← mul_assoc, (e _ (mul_mem (mem l) h)).1]
  have sh {j : ℕ} (h : α ^ j ∈ bl G r) (l : ℕ) : ‖(q (x ^ m * y ^ l * α ^ j))⁻¹ * q (x ^ m * y ^ (l + A) * α ^ j) - 1‖ ≤ ε := by
    rw [pow_add, ← mul_assoc, mul_right_comm _ (y ^ A)]; exact hA _ (mul_mem (mem l) h)
  have z {j : ℕ} (h : α ^ j ∈ bl G r) (l : ℕ) := left_ne_zero_of_mul_eq_one (e _ (mul_mem (mem l) h)).2
  have one (F : ℕ → ℕ → C) : dd (fun j => ∏ l ∈ range (0 / M), F l j) a b = 1 := by simp [dd]
  rw [secondDifference_prod (F := fun l j => f (x ^ m * y ^ l * α ^ j)) (ne m 0 dm (dvd_zero _)) (ne m b dm db) (st m0) (st mb), one, div_one, dist_eq_norm,
    show m / M = A * (p ^ k * t) by rw [ht, mul_assoc, Nat.mul_div_cancel_left _ M0, mul_assoc]]
  exact (prod_near (z m0) (z mb) ε0.le (ε1.trans hε'.2) (sh m0) (sh mb) (fun l => hk _ (by rw [pow_zero, mul_one]; exact half _ (mem l))) t).trans_lt ε1

theorem tame_of_shift {M : ℕ} (M0 : 0 < M) (hy : (x' / x) ^ M ∈ bl G r) (hf : DividesAlphaFree r α f) (hg : DividesAlphaFree r α g) (c : ℕ → ℕ → C)
    (Rel : Chars G C → C → Prop)
    (step : ∀ m k j, M ∣ m → M ∣ k → M ∣ j → ∀ χ, χ = x ^ (m + M) * x' ^ k * α ^ j → ∀ v, Rel χ v →
      Rel (χ * (x' / x) ^ M) (c m k * (f χ / g χ) * v))
    (hU : IsVectorFunctionOver (germ G C) U) (ne : U 1 ≠ 0) (fin : ∀ᶠ q in nr, ∀ v, Rel (x' ^ q.1 * α ^ q.2) v → v = U (x' ^ q.1 * α ^ q.2))
    {u : ℕ → ℕ → C} (start : ∀ᶠ q in nr, Rel (x ^ q.1 * α ^ q.2) (u q.1 q.2)) : Tame u := by
  let P (f : Chars G C → C) (m j : ℕ) := ∏ l ∈ range (m / M), f (x ^ m * ((x' / x) ^ M) ^ l * α ^ j)
  let d (m : ℕ) := ∏ l ∈ range (m / M), c (m - M * (l + 1)) (M * l)
  have key : ∀ᶠ q in nr, d q.1 * (P f q.1 q.2 / P g q.1 q.2) * u q.1 q.2 = U (x' ^ q.1 * α ^ q.2) := by
    filter_upwards [fin, start, nr_iff (P := fun q => M ∣ q.1 ∧ M ∣ q.2).2 ⟨M, M0, fun _ _ => And.intro⟩] with ⟨m, j⟩ fin start ⟨dm, dj⟩
    dsimp only at *
    have (n) (h : M * n ≤ m) : Rel (x ^ m * ((x' / x) ^ M) ^ n * α ^ j) ((∏ l ∈ range n, c (m - M * (l + 1)) (M * l) *
        (f (x ^ m * ((x' / x) ^ M) ^ l * α ^ j) / g (x ^ m * ((x' / x) ^ M) ^ l * α ^ j))) * u m j) := by
      induction n with
      | zero => simpa using start
      | succ n ih =>
        rw [prod_range_succ_comm, mul_assoc _ _ (u m j), pow_succ, ← mul_assoc (x ^ m), mul_right_comm _ _ (α ^ j)]
        refine step _ _ j (Nat.dvd_sub dm (dvd_mul_right ..)) (dvd_mul_right ..) dj _ ?_ _ (ih (by lia))
        rw [← pow_mul, div_pow, mul_left_inj, ← mul_div_assoc, div_eq_iff_eq_mul, mul_right_comm, ← pow_add]
        congr 2; lia
    have := this (m / M) (Nat.mul_div_le ..)
    rw [← pow_mul, Nat.mul_div_cancel' dm, div_pow _ _ m, mul_div_cancel, prod_mul_distrib, prod_div_distrib] at this
    exact fin _ this
  have z : ∀ᶠ q in nr, d q.1 ≠ 0 ∧ P f q.1 q.2 ≠ 0 ∧ P g q.1 q.2 ≠ 0 := by
    filter_upwards [key, (nr_tiny x' α).eventually (hU.tendsto.eventually_ne ne)] with q e z
    simpa using left_ne_zero_of_mul (e.trans_ne z)
  have tf : Tame (P f) := hf.tame hy M0 (z.mono fun _ h => h.2.1)
  have tg : Tame (P g) := hg.tame hy M0 (z.mono fun _ h => h.2.2)
  refine (((Tame.const (z.mono fun _ h => h.1)).mul (tf.mul tg.inv)).inv.mul (.germ hU ne x' α)).congr ?_
  filter_upwards [key, z] with q e ⟨a, b, c⟩
  rw [← e]; field_simp

end ArtinSoluble.L.Blk.Dens
