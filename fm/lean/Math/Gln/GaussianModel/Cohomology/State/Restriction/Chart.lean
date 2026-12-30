import Gln.GaussianModel.Cohomology.State.Restriction.GradedRestriction
import Gln.GaussianModel.Cohomology.State.Restriction.Summands
import Gln.GaussianModel.Cohomology.State.Window
import Mathlib.RingTheory.MatrixAlgebra

noncomputable section
namespace GaussianCohomology.State.Restrict
open RamanujanBound Variety Window Function Finset TensorProduct Matrix
variable {k R B B' : Type} [Field k] [Ring R] [Algebra k R] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {r n : ℕ} {X Y : Variety k} {c : Chart X B} {c' : Chart Y B'}
  [Fintype c.idx] [Fintype c'.idx] [DecidableEq c.idx] [DecidableEq c'.idx] (S : X.System (Fin (r + 1)))

theorem ray_poly {p : Poly k r} {d : ℕ} (h : p.IsHomogeneous d) (i : ℤ) : (Ray.univ S n).e i * (Ray.univ S n).x p = (Ray.univ S n).x p * (Ray.univ S n).e (i + d) := by
  simpa using mul_poly (v := fun t => (Ray.univ S n).e (i + t)) (fun t s => by rw [(Ray.univ S n).e_x, add_assoc]; rfl) h 0

variable (n) in
abbrev ray : Over r (Ray.chart S n) where
  deg i := i.1.toNat
  poly a := a.1
  mem {i j} := fun ⟨p, d, h, e⟩ => by have := i.2.1; convert (forms_nat d).ge h using 2; omega
  complete := ⟨(Ray.univ S n).ortho.embedding (.subtype _), (sum_subtype _ (by simp) _).symm.trans (Ray.univ S n).sum_e⟩
  span H h b := by
    have zero (i) (m : i ∉ Set.Ioc 0 (n : ℤ)) : (Ray.univ S n).e i = 0 := by
      rw [← mul_one ((Ray.univ S n).e i), ← (Ray.univ S n).sum_e, (Ray.univ S n).ortho.mul_sum_of_notMem (by simpa using m)]
    have all (H : Submodule k (Poly k r)) (h : ∀ (p : Poly k r) d, p.IsHomogeneous d → p ∈ H) (p) : p ∈ H :=
      MvPolynomial.sum_homogeneousComponent p ▸ sum_mem fun d _ => h _ d (MvPolynomial.homogeneousComponent_isHomogeneous ..)
    have : ∀ H : Submodule k (Ray.Alg S n), (∀ i p, (Ray.univ S n).e i * (Ray.univ S n).x p ∈ H) → ∀ i p, (Ray.univ S n).e i * (Ray.univ S n).x p * b ∈ H := by
      refine Ray.induction b (fun j H h i => all (H.comap (.mulRight k _ ∘ₗ .mulLeft k _ ∘ₗ (Ray.univ S n).x.toLinearMap)) fun p d m => ?_)
        (fun q H h i p => by simpa [mul_assoc] using h i (p * q)) (fun _ _ a b H h i p => by rw [mul_add]; exact add_mem (a H h i p) (b H h i p))
        fun _ y a b H h i p => by rw [← mul_assoc]; exact a (H.comap (.mulRight k y)) (b H h) i p
      change (Ray.univ S n).e i * (Ray.univ S n).x p * (Ray.univ S n).e j ∈ H
      rw [mul_assoc, ← sub_add_cancel j d, ← ray_poly S m, ← mul_assoc, (Ray.univ S n).ortho.mul_eq]; split_ifs <;> simp [h]
    rw [← one_mul b, ← (Ray.univ S n).sum_e, sum_mul]
    refine sum_mem fun i _ => ?_
    suffices h : ∀ i p, (Ray.univ S n).e i * (Ray.univ S n).x p ∈ H by simpa using this H h i 1
    refine fun i => all (H.comap (.mulLeft k _ ∘ₗ (Ray.univ S n).x.toLinearMap)) fun p d m => by_contra fun z => ?_
    change (Ray.univ S n).e i * (Ray.univ S n).x p ∉ H at z
    exact z (h ⟨i, by_contra fun a => by simp [zero i a] at z⟩ ⟨i + d, by_contra fun a => by simp [ray_poly S m, zero _ a] at z⟩ ⟨p, d, m, rfl⟩)

abbrev Over.prod (o : Over r c) (o' : Over r c') : Over r (c.prod c') where
  deg i := o.deg i.1 + o'.deg i.2
  poly a := o.poly a.1 * o'.poly a.2
  mem a := by rw [Nat.cast_add, Nat.cast_add, add_sub_add_comm]; exact MvPolynomial.IsWeightedHomogeneous.mul (o.mem a.1) (o'.mem a.2)
  complete := ⟨OrthogonalIdempotents.iff_mul_eq.2 fun i j => by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, o.complete.mul_eq, o'.complete.mul_eq, Prod.ext_iff]; split_ifs <;> simp_all,
    by simp [Fintype.sum_prod_type, ← tmul_sum, ← sum_tmul, o.complete.complete, o'.complete.complete, Algebra.TensorProduct.one_def]⟩
  span H h b := b.inductionOn (fun b b' => o.span (H.comap ((TensorProduct.mk k B B').flip b')) (fun i j a => o'.span (H.comap (TensorProduct.mk k B B' (c.e i * c.op a)))
    (fun i' j' a' => by simpa using h (i, i') (j, j') (a, a')) b') b) fun _ _ => add_mem

variable (c) in
structure Realised : Prop where
  mem {i j} (a : c.Arrow i j) : c.form a ∈ X.deg (c.deg j - c.deg i)
  map : ∃ τ : B →ₐ[k] Matrix c.idx c.idx X.A, (∀ i, τ (c.e i) = single i i 1) ∧ ∀ i j (a : c.Arrow i j), τ (c.e i * c.op a) = single i j (c.form a)

theorem aeval_mem {p : Poly k r} {d : ℕ} (h : p.IsHomogeneous d) : p.aeval S.val ∈ X.deg (d • S.deg) :=
  homogeneous_induction (P := fun d p => p.aeval S.val ∈ X.deg (d • S.deg)) h (by simpa using SetLike.one_mem_graded X.deg) (by simp)
    (fun _ _ _ a b => by simpa using add_mem a b) (fun _ c _ a => by simpa using Submodule.smul_mem _ c a) fun _ _ s _ a => by simpa [succ_nsmul] using SetLike.mul_mem_graded a (S.mem s)

theorem realised_ray : Realised (Ray.chart S n) := by
  refine ⟨fun {i j} ⟨p, d, h, e⟩ => by simpa [← e, add_smul] using aeval_mem S h, ?_⟩
  let N (d : ℕ) (a : X.A) : Matrix (Set.Ioc 0 (n : ℤ)) (Set.Ioc 0 (n : ℤ)) X.A := .of fun i j => if i.1 + d = j then a else 0
  have mul (d a b) : N d a * N 1 b = N (d + 1) (a * b) := by
    ext i j
    by_cases e : i.1 + (d + 1) = j
    · rw [mul_apply, Fintype.sum_eq_single (⟨i + d, by have := i.2.1; have := j.2.2; constructor <;> omega⟩ : Set.Ioc 0 (n : ℤ)) fun l m => by
        simp [N, show i.1 + d ≠ l from fun e => m (Subtype.ext e.symm)]]
      simp [N, add_assoc, e]
    · exact mul_apply.trans <| (sum_eq_zero fun l _ => by
        change (if _ then a else 0) * (if _ then b else 0) = 0
        split_ifs <;> first | omega | simp).trans (ite_eq_right (by omega)).symm
  obtain ⟨x, e⟩ := exists_poly k (x := fun s => N 1 (S.val s)) fun _ _ => by rw [Commute, SemiconjBy, mul, mul, mul_comm]
  have val {p : Poly k r} {d} (h : p.IsHomogeneous d) : x p = N d (p.aeval S.val) := homogeneous_induction (P := fun d p => x p = N d (p.aeval S.val)) h
    (by ext; simp [N, one_apply, Subtype.ext_iff]) (fun _ => by ext; simp [N]) (fun _ _ _ a b => by ext; simp [a, b, N, ite_add_ite]) (fun _ _ _ a => by ext; simp [a, N])
    fun _ _ _ _ a => by simp [a, e, mul]
  let ρ : Ray S n (Matrix (Set.Ioc 0 (n : ℤ)) (Set.Ioc 0 (n : ℤ)) X.A) :=
  { e i := diagonal fun j => if j.1 = i then 1 else 0
    x
    ortho := OrthogonalIdempotents.iff_mul_eq.2 fun i j => by split_ifs <;> simp [funext_iff] <;> grind
    sum_e := by ext i j; simp [Matrix.sum_apply, diagonal_apply, one_apply, i.2.1, i.2.2]
    e_x i s := by ext; simp only [e, diagonal_mul, mul_diagonal, N, of_apply]; split_ifs <;> first | omega | simp
    eqn h z := by ext; simp [val h, z, N] }
  refine ⟨ρ.lift, fun i => (ρ.lift_e _).trans ?_, fun i j ⟨p, d, h, e⟩ => ?_⟩
  · ext; simp only [ρ, diagonal_apply, single_apply, Subtype.ext_iff]; grind
  · ext; simp only [map_mul, Ray.lift_e, Ray.lift_x, ρ, val h, diagonal_mul, N, of_apply, single_apply, Subtype.ext_iff]; split_ifs <;> first | omega | simp

theorem Realised.prod (h : Realised c) (h' : Realised c') : Realised (c.prod c') := by
  obtain ⟨τ, e, x⟩ := h.map; obtain ⟨τ', e', x'⟩ := h'.map
  refine ⟨fun a => Submodule.apply_mem_map₂ (TensorProduct.mk k X.A Y.A) (h.mem a.1) (h'.mem a.2), (kroneckerTMulAlgEquiv c.idx c'.idx k k X.A Y.A).toAlgHom.comp (Algebra.TensorProduct.map τ τ'), fun i => ?_, fun i j a => ?_⟩
  · exact (congrArg₂ (kroneckerMap (tmul k)) (e i.1) (e' i.2)).trans (single_kroneckerTMul_single ..)
  · rw [show (c.prod c').e i * (c.prod c').op a = _ from Algebra.TensorProduct.tmul_mul_tmul ..]
    exact (congrArg₂ (kroneckerMap (tmul k)) (x _ _ a.1) (x' _ _ a.2)).trans (single_kroneckerTMul_single ..)

theorem Realised.exists_restricts (h : Realised c) (o : Over r c) (M : X.Rep R) : ∃ V f, c.Restricts M V f ∧ Nonempty ((∀ i, M.Part (c.deg i)) ≃ₗ[R] V) := by
  obtain ⟨τ, e, x⟩ := h.map
  obtain ⟨A, q⟩ : ∃ A : B →ₗ[k] (c.idx → M) →ₗ[R] c.idx → M, ∀ b v j, A b v j = ∑ i, τ b i j • v i :=
    ⟨.mk₂' k R (fun b v j => ∑ i, τ b i j • v i) (fun _ _ _ => by ext; simp [add_smul, sum_add_distrib]) (fun _ _ _ => by ext; simp [smul_sum])
      (fun _ _ _ => by ext; simp [sum_add_distrib]) fun t _ _ => by ext; simp [smul_sum, smul_comm t], fun _ _ _ => rfl⟩
  let V : WindowAlgebraModule k R B := ⟨c.idx → M, A, fun _ => by ext; simp [q, one_apply], fun _ _ _ => by
    ext; simp only [q, map_mul, mul_apply, sum_smul, smul_sum, smul_smul]; rw [sum_comm]; simp only [mul_comm]⟩
  have one {b i j a} (e : τ b = single i j a) (v) : A b v = Pi.single j (a • v i) := by ext l; simp [q, e, single_apply, Pi.single_apply, ite_and, eq_comm (a := l)]
  let u : (∀ i, M.Part (c.deg i)) →ₗ[R] c.idx → M := ⟨⟨fun m i => (m i).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Injective u := fun _ _ e => funext fun i => Rep.Part.ext (congrFun e i)
  have us (i m) : u (Pi.single i m) = Pi.single i m.1 := funext (Pi.apply_single (fun i (m : M.Part (c.deg i)) => m.1) (fun _ => rfl) i m)
  have st : V.Stable u.range := by
    rintro b _ ⟨m, rfl⟩
    exact o.span ((u.range.restrictScalars k).comap (LinearMap.applyₗ' k (u m) ∘ₗ A))
      (fun i j a => ⟨Pi.single j ⟨_, M.smul_mem' (h.mem a) (m i).2 (sub_add_cancel ..)⟩, (us ..).trans (one (x i j a) (u m)).symm⟩) b
  refine ⟨V.sub _ st, fun i => u.rangeRestrict ∘ₗ .single R (fun i => M.Part (c.deg i)) i,
    ⟨fun i _ _ e => Pi.single_injective (M := fun i => M.Part (c.deg i)) i (inj congr(($e).1)), fun i => le_antisymm ?_ ?_, fun {i j} a m m' p => Subtype.ext ?_⟩, ⟨.ofInjective u inj⟩⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨u.rangeRestrict (Pi.single i m), Subtype.ext (show A _ (u _) = u (Pi.single i m) by simp [one (e i), us])⟩
  · rintro _ ⟨⟨_, m, rfl⟩, rfl⟩
    exact ⟨m i, Subtype.ext ((us ..).trans ((one (e i) (u m)).trans (congrArg _ (one_smul ..))).symm)⟩
  · have : A (c.e i * c.op a) (Pi.single i m.1) = A (c.op a) (A (c.e i) _) := V.act_mul ..
    change A _ (u (Pi.single i m)) = u (Pi.single j m')
    simpa [one (e i), one (x i j a), us, p] using this.symm

end GaussianCohomology.State.Restrict
