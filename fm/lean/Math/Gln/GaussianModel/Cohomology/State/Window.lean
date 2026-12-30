import Gln.GaussianModel.Cohomology.GenericBundles.Defs
import Gln.GaussianModel.Cohomology.Window.Main

noncomputable section

namespace GaussianCohomology.State
open RamanujanBound Variety Angles Window Finset MvPolynomial
variable {k A σ : Type} [Field k] [Ring A] [Algebra k A]

variable (k) in
theorem exists_poly {x : σ → A} (c : ∀ i j, Commute (x i) (x j)) : ∃ f : MvPolynomial σ k →ₐ[k] A, ∀ i, f (.X i) = x i := by
  let _ : CommRing (Algebra.adjoin k (.range x)) := { (inferInstance : Ring (Algebra.adjoin k (.range x))) with
    mul_comm a b := Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.2 (Set.forall_mem_range.2 fun j =>
      (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 (Set.forall_mem_range.2 (c j))).symm)) }
  exact ⟨(Algebra.adjoin k (.range x)).val.comp (aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), by simp⟩

variable [Fintype σ] {X : Variety k} (S : X.System σ) {r n L : ℕ}

variable (k σ) in
def coords : (space k σ).System σ where
  deg := (1 : ℤ)
  val := MvPolynomial.X
  mem s := isWeightedHomogeneous_X k _ s
  irr_le := by
    change (∏ _ : Unit, Ideal.span (MvPolynomial.X '' .univ) : Ideal (MvPolynomial σ k)) ≤ (Ideal.span (.range MvPolynomial.X)).radical
    simpa using Ideal.le_radical

theorem eq_zero_of_coords {p : MvPolynomial σ k} (h : p.aeval (coords k σ).val = 0) : p = 0 := (aeval_X_left_apply p).symm.trans h

variable (n) in
def toAlg : Ray.Alg (coords k σ) n →ₐ[k] Ray.Alg S n := Ray.lift { Ray.univ S n with eqn := fun _ h => by rw [eq_zero_of_coords h, map_zero] }

@[simp] theorem toAlg_e (i) : toAlg S n ((Ray.univ _ n).e i) = (Ray.univ S n).e i := Ray.lift_e ..
@[simp] theorem toAlg_x (p) : toAlg S n ((Ray.univ _ n).x p) = (Ray.univ S n).x p := Ray.lift_x ..

omit [Fintype σ] in
variable {S} in
theorem mem_of_generators (H : Subalgebra k (Ray.Alg S n)) (e : ∀ i ∈ Ioc 0 n, (Ray.univ S n).e (i : ℕ) ∈ H) (x : ∀ s, (Ray.univ S n).x (.X s) ∈ H) (b) : b ∈ H := by
  refine Ray.induction b (fun i => ?_) (fun p => MvPolynomial.induction_on (motive := fun p => (Ray.univ S n).x p ∈ H) p (fun c => ?_) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
    fun _ s a => by rw [map_mul]; exact H.mul_mem a (x s))
    (fun _ _ => add_mem) fun _ _ => mul_mem
  · by_cases m : i ∈ Ioc 0 (n : ℤ)
    · rw [mem_Ioc] at m
      lift i to ℕ using m.1.le
      exact e i (by simpa using m)
    · rw [← mul_one ((Ray.univ S n).e i), ← (Ray.univ S n).sum_e, (Ray.univ S n).ortho.mul_sum_of_notMem m]; exact zero_mem _
  · rw [algHom_C]; exact H.algebraMap_mem c

theorem toAlg_surjective : Function.Surjective (toAlg S n) :=
  mem_of_generators (toAlg S n).range (fun _ _ => ⟨_, toAlg_e ..⟩) fun _ => ⟨_, toAlg_x ..⟩

structure Truncates (e : ℕ → A) (x : σ → A) (α : Ray.Alg (coords k σ) n →ₗ[k] A) : Prop where
  one : α 1 = ∑ a ∈ Ioc 0 n, e a
  mul (a b) : α (a * b) = α a * α b
  map_e {i : ℕ} : i ∈ Ioc 0 n → α ((Ray.univ _ n).e i) = e i
  map_x (s) : α ((Ray.univ _ n).x (.X s)) = α 1 * x s * α 1

theorem exists_truncates {e : ℕ → A} {x : Fin (r + 1) → A} (h : IsWindow L e x) (pos : 0 < n) : ∃ α, Truncates (k := k) (n := n) e x α := by
  obtain ⟨w, ew⟩ : ∃ w, ∑ a ∈ Ioc 0 n, e a = w := ⟨_, rfl⟩
  have l (a) : e a * w = if a ∈ Ioc 0 n then e a else 0 := by simp only [← ew, mul_sum, h.idem.mul_eq, sum_ite_eq]
  have l' (a) : w * e a = e a * w := by rw [l]; simp only [← ew, sum_mul, h.idem.mul_eq, sum_ite_eq']
  have ww : w * w = w := ew ▸ h.idem.isIdempotentElem_sum
  have wx (a s) : e a * (w * x s * w) = w * x s * w * e (a + 1) := by
    rw [← mul_assoc, ← mul_assoc, ← l', mul_assoc w, h.next]; simp only [mul_assoc, l']
  have mid (s t) : w * x s * w * (w * x t * w) = w * (x s * x t) * w := by
    have (a) (m : a ∈ Ioc 0 n) : e a * (x s * (w * (x t * w))) = e a * (x s * (x t * w)) := by
      rw [← mul_assoc, ← mul_assoc (e a), h.next, mul_assoc, mul_assoc, ← mul_assoc (e _) w, l]
      split_ifs with c; · rfl
      rw [← mul_assoc (e _), h.next, mul_assoc, l, ite_eq_right (by grind)]; simp
    simpa only [← sum_mul, ew, mul_assoc, ← mul_assoc w w, ww] using sum_congr rfl this
  obtain ⟨f, ef⟩ := exists_poly k (x := fun s => w * x s * w) fun s t => by rw [Commute, SemiconjBy, mid, mid, (h.commute s t).eq]
  let E (i : ℤ) := e i.toNat * w + if i = 1 then 1 - w else 0
  have z (i : ℤ) (m : i ≤ 0) : e i.toNat * w = 0 := by rw [l, ite_eq_right (by grind)]
  have w₁ : w * (1 - w) = 0 := by rw [mul_sub, mul_one, ww, sub_self]
  have w₂ : (1 - w) * w = 0 := by rw [sub_mul, one_mul, ww, sub_self]
  have Ew (i) : E i * w = e i.toNat * w := by simp [E, add_mul, mul_assoc, ww, w₂]
  have wE (i) : w * E i = e i.toNat * w := by simp only [E, mul_add, mul_ite, w₁, ← mul_assoc, l']; simp [mul_assoc, ww]
  let ρ : Ray (coords k (Fin (r + 1))) n A :=
  { e := E
    x := f
    ortho := OrthogonalIdempotents.iff_mul_eq.2 fun i j => by
      have a : e i.toNat * w * (e j.toNat * w) = if i = j then e i.toNat * w else 0 := by
        rw [Commute.mul_mul_mul_comm (l' _), ww, h.idem.mul_eq]
        split_ifs; exacts [rfl, z i (by omega), by omega, zero_mul _]
      have b (a) : (1 - w) * (e a * w) = 0 := by rw [← l', ← mul_assoc, w₂, zero_mul]
      have c : (1 - w) * (1 - w) = 1 - w := (IsIdempotentElem.one_sub ww).eq
      simp only [E, add_mul, mul_add, a]; simp only [mul_ite, ite_mul, b, c, mul_assoc, w₁]
      split_ifs <;> first | omega | simp
    sum_e := by
      have : ∑ i ∈ Ioc 0 (n : ℤ), e i.toNat = w := ew ▸ sum_nbij' Int.toNat (↑) (by grind) (by grind) (by grind) (by grind) fun _ _ => rfl
      simp [E, sum_add_distrib, ← sum_mul, this, ww, Nat.succ_le_of_lt pos]
    e_x i s := by
      rw [ef, ← mul_assoc, ← mul_assoc, Ew, mul_assoc (w * x s), wE, mul_assoc _ w, mul_assoc, wx, ← l', ← mul_assoc]
      obtain m | m := le_or_gt 0 i
      · rw [show (i + 1).toNat = i.toNat + 1 by omega]
      · rw [← wx, ← mul_assoc, ← mul_assoc, z i m.le, mul_assoc (w * x s), l', z _ m]; simp
    eqn _ h := by rw [eq_zero_of_coords h, map_zero] }
  have we (i) : w * ρ.lift ((Ray.univ _ n).e i) = e i.toNat * w := by rw [Ray.lift_e]; exact wE i
  have ex (s) : ρ.lift ((Ray.univ _ n).x (.X s)) = w * x s * w := (Ray.lift_x ..).trans (ef s)
  have comm (b) : Commute w (ρ.lift b) := mem_of_generators ((Subalgebra.centralizer k {w}).comap ρ.lift)
    (by rintro i - _ rfl; exact (we i).trans ((Ew i).symm.trans (by simp [ρ]))) (by rintro s _ rfl; simp [ex, mul_assoc, ww, ← mul_assoc _ _ (x s * _)]) b w rfl
  refine ⟨LinearMap.mulLeft k w ∘ₗ ρ.lift.toLinearMap, by simp [ew], fun a b => ?_, fun m => (we _).trans ((l _).trans (ite_eq_left m)), fun s => ?_⟩
  · simp [(comm a).symm.mul_mul_mul_comm, ww]
  · simp [-Ray.lift_x, ex, ← mul_assoc, ww]

theorem Truncates.induction {e : ℕ → A} {x : σ → A} {α : Ray.Alg (coords k σ) n →ₗ[k] A} (h : Truncates e x α) (H : Subalgebra k A) (a : ∀ i, e i ∈ H)
    (c : ∀ s, x s ∈ H) (b) : α b ∈ H :=
  have one : α 1 ∈ H := h.one ▸ sum_mem fun i _ => a i
  mem_of_generators ((H.toSubmodule.comap α).toSubalgebra one fun u v p q => show α _ ∈ H from h.mul u v ▸ H.mul_mem p q)
    (fun i m => show α _ ∈ H from h.map_e m ▸ a i) (fun s => show α _ ∈ H from h.map_x s ▸ mul_mem (mul_mem one (c s)) one) b

end GaussianCohomology.State
