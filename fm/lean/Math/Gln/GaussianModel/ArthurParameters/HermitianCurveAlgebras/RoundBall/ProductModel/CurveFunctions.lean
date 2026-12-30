import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.Infinity
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.Graph

namespace ArthurParameters.Spectator.Curve

open Function Filter Polynomial Round
open scoped nonZeroDivisors

variable {k : Type} [Field k] {p q κ m : ℕ} (C : Curve k p q κ m) {i j : ℤ} {f : C.O} {g : k[X]}

theorem mono (h : f ∈ C.F i) (l : i ≤ j := by omega) : f ∈ C.F j :=
  Int.leInduction (motive := fun j _ => f ∈ C.F j) h (fun _ _ h => mul_one f ▸ SetLike.mul_mem_graded h C.one_mem) j l

theorem pow_iff (n : ℕ) : C.w ^ n * f ∈ C.F (j + n) ↔ f ∈ C.F j := by
  induction n with
  | zero => simp
  | succ n ih => rwa [pow_succ', mul_assoc, Nat.cast_succ, ← add_assoc, C.saturated]

theorem w_mem : C.w ∈ C.F 1 := by simpa using (C.saturated 0 1).2 (SetLike.one_mem_graded _)

theorem exists_order (n : f ≠ 0) : ∃ j, f ∉ C.F j ∧ f ∈ C.F (j + 1) := by
  by_contra! H
  obtain ⟨j, h⟩ := C.exhaustive f
  exact Int.leInduction (motive := fun j _ => f ∉ C.F j) (m := -1) (by simpa [C.neg]) (fun j _ => H j) (j ⊔ -1) le_sup_right (C.mono h)

theorem aeval_w (n : g ≠ 0) (e : aeval C.w g * f = 0) : f = 0 := by_contra fun z => by
  obtain ⟨j, a, b⟩ := C.exists_order z
  rw [aeval_eq_sum_range, Finset.sum_range_succ, add_mul, add_eq_zero_iff_neg_eq, smul_mul_assoc, Finset.sum_mul] at e
  refine a ((C.pow_iff g.natDegree).1 ((Submodule.smul_mem_iff _ (leadingCoeff_ne_zero.2 n)).1 (e ▸ neg_mem (sum_mem fun i l => ?_))))
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (C.mono ((C.pow_iff i).2 b) (by simp at l; omega))

theorem isIntegral_of {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] [Algebra A R] [IsScalarTower k A R] (ψ : C.O →ₐ[k] R) {u}
    (h : IsIntegral (Algebra.adjoin k {u}) f) (hu : IsIntegral A (ψ u)) : IsIntegral A (ψ f) :=
  isIntegral_trans (A := integralClosure A R) _ <| h.map_of_comp_eq ((ψ.toRingHom.comp (algebraMap (Algebra.adjoin k {u}) C.O)).codRestrict (integralClosure A R) fun x =>
    Algebra.adjoin_singleton_le (S := ((integralClosure A R).restrictScalars k).comap ψ) hu x.2) ψ.toRingHom rfl

theorem isIntegral (f : C.O) : IsIntegral (Algebra.adjoin k {C.w}) f := by
  obtain ⟨n, large⟩ := eventually_atTop.1 C.large
  obtain ⟨s, e⟩ := C.finite n
  have : Module.Finite (Algebra.adjoin k {C.w}) C.O := ⟨s, eq_top_iff.2 fun f _ => by
    obtain ⟨j, h⟩ := C.exhaustive f
    refine Int.leInduction (motive := fun j _ => ∀ f ∈ C.F j, f ∈ Submodule.span (Algebra.adjoin k {C.w}) (s : Set C.O))
      (fun _ h => Submodule.span_le_restrictScalars k _ _ (e.ge h)) (fun j l ih f h => ?_) (j ⊔ n) le_sup_right f (C.mono h)
    obtain ⟨g, a, b⟩ := large j l f h
    simpa [Subalgebra.smul_def] using add_mem (ih _ b) (Submodule.smul_mem _ (⟨C.w, Algebra.self_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {C.w}) (ih _ a))⟩
  exact .of_finite _ f

theorem regular (h : ∀ s, C.ε s * f ≠ 0) : f ∈ C.O⁰ := mem_nonZeroDivisors_iff_right.2 fun x e => by
  rw [← one_mul x, ← C.complete.complete, Finset.sum_mul]
  exact Finset.sum_eq_zero fun s _ => (C.domain s x f (by simp [e])).resolve_right (h s)

theorem exists_dvd (h : f ∈ C.O⁰) : ∃ g : k[X], g ≠ 0 ∧ f ∣ aeval C.w g := by
  obtain _ | _ := subsingleton_or_nontrivial C.O
  · exact ⟨1, one_ne_zero, 0, Subsingleton.elim ..⟩
  obtain ⟨r, n, d⟩ := (C.isIntegral f).isAlgebraic.exists_nonzero_dvd h
  obtain ⟨g, e⟩ := Algebra.adjoin_mem_exists_aeval k C.w r.2
  exact ⟨g, fun z => n (Subtype.ext (by simp [← e, z])), e ▸ d⟩

theorem exists_monic {s} (h : C.ε s * f ≠ 0) : ∃ g : k[X], g.Monic ∧ f ∣ aeval C.w g * C.ε s := by
  classical
  have E : C.ε s * (C.ε s * f + (1 - C.ε s)) = C.ε s * f := by linear_combination (f - 1) * (C.complete.idem s).eq
  obtain ⟨g, n, d⟩ := C.exists_dvd (f := C.ε s * f + (1 - C.ε s)) <| C.regular fun t => by
    obtain rfl | n := eq_or_ne t s
    exacts [by rwa [E], by simpa [mul_add, mul_sub, ← mul_assoc, C.complete.ortho n] using C.ne_zero t]
  refine ⟨_, monic_mul_leadingCoeff_inv n, (Dvd.intro_left _ E.symm).trans ?_⟩
  rw [mul_comm, map_mul]
  exact mul_dvd_mul_right (d.mul_right _) _

def ideal (s : C.S) : Ideal C.O := .torsionOf _ _ (C.ε s)

theorem mk_eq_zero {s} : Ideal.Quotient.mk (C.ideal s) f = 0 ↔ C.ε s * f = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]; rfl

instance (s) : (C.ideal s).IsPrime := ⟨mt (Ideal.torsionOf_eq_top_iff ..).1 (C.ne_zero s), fun {x y} => by simpa only [← Ideal.Quotient.eq_zero_iff_mem, mk_eq_zero] using C.domain s x y⟩

theorem aeval_u (n : g ≠ 0) (i s) : C.ε s * aeval (C.u i) g ≠ 0 := fun e => by
  obtain ⟨g, monic, e⟩ := C.isIntegral_of (A := k) (Ideal.Quotient.mkₐ k (C.ideal s)) (C.integral i)
    (IsAlgebraic.isIntegral ⟨g, n, (aeval_algHom_apply ..).trans (C.mk_eq_zero.2 e)⟩)
  exact C.ne_zero s (C.aeval_w monic.ne_zero ((mul_comm ..).trans (C.mk_eq_zero.1 ((aeval_algHom_apply (Ideal.Quotient.mkₐ k _) ..).symm.trans e))))

theorem y_regular [NeZero q] (i) : C.y i ∈ C.O⁰ := C.regular fun s e => C.aeval_u (pow_ne_zero (q + 1) X_ne_zero) i s <| by
  rw [← mk_eq_zero] at e ⊢
  rw [aeval_X_pow, ← C.equation]
  simp [e, NeZero.ne q]

theorem frob_ne [h : IsFrob C.O q] (i j s) : C.ε s * (C.u i ^ q ^ 2 - C.u j) ≠ 0 := fun e => by
  let ψ := Ideal.Quotient.mkₐ k (C.ideal s)
  have zero {g : k[X]} (z : aeval (ψ (C.u i)) g = 0) : g = 0 := by_contra fun n => C.aeval_u n i s (C.mk_eq_zero.1 ((aeval_algHom_apply ψ ..).symm.trans z))
  replace e : ψ (C.u i ^ q ^ 2) = ψ (C.u j) := sub_eq_zero.1 (C.mk_eq_zero.2 e)
  have x : ψ (C.u j ^ q ^ 2 - C.u j) = ψ (C.u i ^ q ^ 2 - C.u i) ^ q ^ 2 := by
    rw [map_sub, map_pow, ← e, ← map_pow, ← map_pow, ← map_sub]
    simp only [sq, pow_mul, ← frob_apply, map_sub]
  have d := ((C.associated j i).map ψ).dvd
  obtain ⟨n, hn⟩ : ∃ n, q ^ 2 = n + 2 := Nat.exists_eq_add_of_le' (by nlinarith [h.two_le])
  rw [x, show ψ (C.u i ^ q ^ 2 - C.u i) = aeval (ψ (C.u i)) (X ^ q ^ 2 - X : k[X]) by simp] at d
  obtain ⟨z, E⟩ := (pow_dvd_pow _ (show 2 ≤ q ^ 2 by omega)).trans d
  rw [sq (aeval _ _), mul_assoc, left_eq_mul₀ (mt zero (FiniteField.X_pow_card_sub_X_ne_zero k (by omega)))] at E
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ z
  obtain ⟨g, hg⟩ := Algebra.adjoin_mem_exists_aeval k _ <| Plane.mem_of_isIntegral (C.isIntegral_of ψ (C.isIntegral z) (C.isIntegral_of ψ (C.integral i)
    (isIntegral_algebraMap (x := (⟨_, Algebra.self_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {ψ (C.u i)}))))) (aeval_mem_adjoin_singleton k _) E
  have := congrArg (Polynomial.eval (0 : k)) (zero (g := (X ^ q ^ 2 - X) * g - 1) (by rw [map_sub, map_mul, hg, map_one]; exact sub_eq_zero.2 E))
  simp [hn] at this

theorem large_of_split (hp : 2 ≤ p) (l : 2 * κ + 2 ≤ j) : ∀ f ∈ C.F (j + 1), ∃ g ∈ C.F j, f - C.w * g ∈ C.F j := by
  have split (e : ℕ) : ∀ (j : ℤ) (x f g), x ^ p ^ e * g - f ^ p ^ e ∈ C.F (p ^ e * j) → ∃ g, x * g - f ∈ C.F (j + 2 * κ) := by
    induction e with
    | zero => exact fun j x f g h => ⟨g, C.mono (i := j) (by simpa using h)⟩
    | succ e ih =>
      intro j x f g h
      obtain ⟨g, h⟩ := ih (p * j) (x ^ p) (f ^ p) g (by convert h using 1 <;> ring_nf)
      have := C.τ_mem (j + κ) _ (C.mono h (by zify at hp; nlinarith))
      rw [map_sub, ← mul_one (f ^ p), C.τ_mul, C.τ_mul, C.τ_one, mul_one] at this
      exact ⟨_, C.mono this⟩
  obtain ⟨n, large⟩ := eventually_atTop.1 C.large
  have one (i) (l : n ≤ i) (f) : ∃ g, C.w * g - f ∈ C.F i := by
    obtain ⟨j, h⟩ := C.exhaustive f
    refine Int.leInduction (motive := fun j _ => ∀ f ∈ C.F j, ∃ g, C.w * g - f ∈ C.F i) (fun f h => ⟨0, by simpa using h⟩) (fun j _ ih f h => ?_) (j ⊔ i) le_sup_right f (C.mono h)
    obtain ⟨g, -, h⟩ := large j (by omega) f h
    obtain ⟨z, h⟩ := ih _ h
    exact ⟨g + z, by convert h using 1; ring⟩
  have pow (a : ℕ) : ∀ f, ∃ g, C.w ^ a * g - f ∈ C.F (n + a) := by
    induction a with
    | zero => exact fun f => ⟨f, by simp⟩
    | succ a ih =>
      intro f
      obtain ⟨g, h⟩ := one (n + a + 1) (by omega) f
      exact (ih g).imp fun z e => C.mono (i := n + a + 1) (by convert add_mem ((C.saturated ..).2 e) h using 1; ring)
  intro f h
  obtain ⟨e, le⟩ := pow_unbounded_of_one_lt n (show (1 : ℤ) < p by omega)
  obtain ⟨g, a⟩ := pow (p ^ e) (f ^ p ^ e)
  obtain ⟨g, a⟩ := split e 2 _ _ _ (C.mono a (by push_cast; omega))
  exact ⟨g, (C.saturated ..).1 (by simpa using add_mem (C.mono a) h), by simpa using neg_mem (C.mono (j := j) a)⟩

theorem grows (s) : Tendsto (fun j => Module.finrank k ↥(C.F j ⊓ part k (C.ε s))) atTop atTop := by
  have fin (j) : Module.Finite k (C.F j) := .of_fg (C.finite j)
  obtain ⟨j, a, b⟩ := C.exists_order (C.ne_zero s)
  have le : Monotone (C.F · ⊓ part k (C.ε s)) := fun _ _ l => inf_le_inf_right _ fun _ h => C.mono h l
  refine tendsto_atTop_atTop_of_monotone (fun _ _ l => Submodule.finrank_mono (le l)) fun n => ⟨j + n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    exact ih.trans_lt (Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨le (by omega), C.w ^ n * C.ε s,
      ⟨C.mono ((C.pow_iff n).2 b), Ideal.mem_span_singleton.2 (by simp)⟩, fun h => a ((C.pow_iff n).1 h.1)⟩))

end ArthurParameters.Spectator.Curve
