import Gln.GaussianModel.Cohomology.Classes.Product.Sites
import Gln.GaussianModel.Cohomology.Rank.Basic

noncomputable section
namespace GaussianCohomology
open Filter Topology GaussianFoundations.Laurent
variable {k F R N ι : Type} [Field k] [Ring R] [Algebra k R] [Ring N] [Algebra k N] [Norm N] [Neumann N] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem Neumann.commutant (u : Matrix ι ι k →ₐ[k] N) : @Neumann (Subalgebra.centralizer k (.range u)) _ ⟨fun x => ‖x.1‖⟩ := by
  let M := Subalgebra.centralizer k (.range u)
  let _ : Norm M := ⟨fun x => ‖x.1‖⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ι → N, ∀ i j, u (.single i j 1) = E i j := ⟨_, fun _ _ => rfl⟩
  have mul (i j l m) : E i j * E l m = if j = l then E i m else 0 := by
    rw [← hE, ← hE, ← hE, ← map_mul]; split_ifs with q
    exacts [by simp [q], by rw [Matrix.single_mul_single_of_ne (h := q), map_zero]]
  have one : ∑ i, E i i = 1 := by simp only [← hE, ← map_sum, Matrix.sum_single_one, map_one]
  have comm (x : M) (i j) : Commute (E i j) x.1 := (Subalgebra.mem_centralizer_iff k).1 x.2 _ ⟨_, hE i j⟩
  have ex (i j) (y : N) : ∃ x : M, x.1 = ∑ l, E l i * y * E j l := by
    refine ⟨⟨∑ l, E l i * y * E j l, (Subalgebra.mem_centralizer_iff k).2 (Set.forall_mem_range.2 fun a => ?_)⟩, rfl⟩
    refine Matrix.induction_on a (fun a b p q => by rw [map_add, add_mul, mul_add, p, q]) fun p q c => ?_
    rw [show Matrix.single p q c = c • .single p q 1 by simp, map_smul, hE, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul]
    exact congrArg _ (.trans (b := E p i * y * E j q) (by simp [← mul_assoc, mul]) (by simp [mul_assoc, mul]))
  choose T val using ex
  have sand (i j) (x z : M) (y) : x * T i j y * z = T i j (x * y * z) := Subtype.ext <| by
    simp only [Subalgebra.coe_mul, val, Finset.mul_sum, Finset.sum_mul, mul_assoc, (comm z _ _).eq, (comm x _ _).left_comm]
  have fix (i) (x : M) : T i i x = x := Subtype.ext (by simp [val, (comm x _ _).eq, mul_assoc, mul, ← Finset.mul_sum, one])
  have back (y) : ∑ i, ∑ j, E i j * T i j y = y := by
    have q (i j) : E i j * T i j y = E i i * y * E j j := by simp [val, Finset.mul_sum, ← mul_assoc, mul]
    simp only [q, ← Finset.mul_sum, ← Finset.sum_mul, one, mul_one, one_mul]
  obtain ⟨o⟩ := ‹Nonempty ι›
  refine { norm_one := Neumann.norm_one (R := N), eq_zero := fun h => Subtype.ext (Neumann.eq_zero h), add_le := fun x y => Neumann.add_le x.1 y.1,
           mul_le_left := fun x y => Neumann.mul_le_left x.1 y.1, mul_le_right := fun x y => Neumann.mul_le_right x.1 y.1,
           add := fun a b c d => Neumann.add (R := N) (congrArg Subtype.val a) (congrArg Subtype.val b) (congrArg Subtype.val c) (congrArg Subtype.val d),
           regular := fun x => let ⟨y, e⟩ := Neumann.regular x.1; ⟨T o o y, by rw [sand, e, fix]⟩, prime := @fun x y a b => ?_, complete := fun x h => ?_ }
  · obtain ⟨θ, n⟩ := Neumann.prime (x := x.1) (y := y.1) (fun e => a (Subtype.ext e)) fun e => b (Subtype.ext e)
    by_contra! z
    exact n (by rw [← back (_ * _)]; simp [← sand, z])
  · obtain ⟨y, lim⟩ := Neumann.complete (fun n => (x n).1) h
    refine ⟨T o o y, squeeze_zero (fun _ => Neumann.nonneg (R := N) _) (fun n => ?_) (by simpa only [smul_zero] using lim.const_smul (Fintype.card ι))⟩
    conv_lhs => rw [← fix o (x n)]
    change ‖(T o o _).1 - (T o o y).1‖ ≤ _
    simp only [val, ← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
    exact (Neumann.sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun _ _ => Neumann.mul_le_mid ..)

theorem Pairing.exists_commutant [OpField F] [Algebra k F] (P : Pairing k F R N) (u : Matrix ι ι k →ₐ[k] F) :
    ∃ (M : NeumannAlg k) (P' : Pairing k F R M) (Q : Pairing k (Matrix ι ι k) M N), Q.right.comp P'.right = P.right :=
  let v := P.left.comp ((Pairing.sites k F).left.comp u)
  let M := Subalgebra.centralizer k (.range v)
  let _ : Norm M := ⟨fun x => ‖x.1‖⟩
  have : Neumann M := .commutant v
  have mem {x} (h : ∀ a, Commute (v a) x) : x ∈ M := (Subalgebra.mem_centralizer_iff k).2 (Set.forall_mem_range.2 h)
  ⟨.of M, ⟨(P.left.comp (Pairing.sites k F).right).codRestrict M fun _ => mem fun _ => ((Pairing.sites k F).commute ..).map P.left,
    P.right.codRestrict M fun _ => mem fun _ => P.commute .., fun _ _ => Subtype.ext (P.commute ..)⟩,
    ⟨v, M.val, fun a (x : M) => (Subalgebra.mem_centralizer_iff k).1 x.2 _ ⟨a, rfl⟩⟩, rfl⟩

end GaussianCohomology
