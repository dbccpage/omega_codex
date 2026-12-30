import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer

noncomputable section
namespace ProPGrothendieck.IR.J2
open Module Polynomial LinearMap
section
variable {C V R : Type} [Field C] [AddCommGroup V] [Module C V] [Ring R] [Algebra C R]
theorem exists_sub_mem_ker_of_isSemisimple {φ : End C V} (h : φ.IsSemisimple) (I : Submodule C V) (i : ∀ x ∈ I, φ x ∈ I) {u : V} (o : φ u ∈ I) : ∃ x ∈ I, φ (u - x) = 0 := by
  obtain ⟨J, j, c⟩ := End.isSemisimple_iff.1 h I i
  obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := u)))
  refine ⟨x, a, Submodule.disjoint_def.1 c.disjoint _ (by rw [map_sub]; exact sub_mem o (i x a)) ?_⟩
  rw [add_sub_cancel_left]
  exact j b
theorem eq_zero_of_pow_apply_eq_zero_of_isSemisimple {φ : End C V} (h : φ.IsSemisimple) (n : ℕ) : ∀ a, (φ ^ n) (φ a) = 0 → φ a = 0 := by
  induction n with
  | zero => exact fun _ => id
  | succ n i =>
    intro a o
    obtain ⟨x, b, c⟩ := exists_sub_mem_ker_of_isSemisimple h (ker φ) (fun x b => by rw [mem_ker.1 b]; exact zero_mem _) (u := a) (i _ (by rwa [pow_succ] at o))
    rwa [map_sub, b, sub_zero] at c
theorem units_inv_mem_subalgebra_of_finite [Module.Finite C R] (A : Subalgebra C R) (u : Rˣ) (h : u.1 ∈ A) : (u⁻¹).1 ∈ A := by
  obtain ⟨v, e⟩ := injective_iff_surjective (f := mulLeft C (⟨u, h⟩ : A)).1 (fun a b e => Subtype.ext (u.mul_right_inj.1 (congrArg Subtype.val e))) 1
  rw [Units.inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)]
  exact v.2
theorem isSemisimple_mulLeft_mulRight [Module.Finite C V] {s : End C V} (h : s.IsSemisimple) : End.IsSemisimple (mulLeft C s) ∧ End.IsSemisimple (mulRight C s) := by
  have k : ∀ P : C[X], aeval (mulLeft C s) P = mulLeft C (aeval s P) ∧ aeval (mulRight C s) P = mulRight C (aeval s P) := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q a b => rw [map_add, map_add, map_add, a.1, a.2, b.1, b.2]; constructor <;> ext1 x <;> simp [mul_add, add_mul]
    | monomial n a => simp only [aeval_monomial, pow_mulLeft, pow_mulRight, ← Algebra.smul_def]; constructor <;> ext1 x <;> simp
  exact ⟨End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree (by simp [k]), End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree (by simp [k])⟩
theorem exists_newton_iterate_of_separable {P : C[X]} (h : P.Separable) (n : ℕ) : ∃ Q : C[X], P ∣ Q - X ∧ P ^ (n + 1) ∣ aeval Q P := by
  induction n with
  | zero => exact ⟨X, by simp, by simp⟩
  | succ n i =>
    obtain ⟨Q, q, r⟩ := i
    obtain ⟨a, b, e⟩ := h
    obtain ⟨k, f⟩ := (P.map (algebraMap C C[X])).binomExpansion Q (-(aeval Q b * aeval Q P))
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at f
    replace e := congrArg (aeval Q) e
    rw [map_add, map_mul, map_mul, map_one] at e
    have t := (dvd_pow_self P n.succ_ne_zero).trans r
    refine ⟨Q + -(aeval Q b * aeval Q P), ?_, ?_⟩
    · rw [add_sub_right_comm]
      exact q.add (t.mul_left _).neg_right
    rw [show aeval (Q + -(aeval Q b * aeval Q P)) P = aeval Q P * aeval Q P * (aeval Q a + k * aeval Q b ^ 2) by rw [f]; linear_combination (-aeval Q P) * e, pow_succ]
    exact (mul_dvd_mul r t).mul_right _
end
theorem innerMapLifting_holds : ProPGrothendieck.IR.J2.InnerMapLifting := by
  intro C W _ _ _ _ _
  refine ⟨fun s t a b c n => sub_eq_zero.1 (End.eq_zero_of_isNilpotent_isSemisimple n (a.sub_of_commute c b)), ?_⟩
  rintro A z ξ _ zs H xA uA ⟨N, xn⟩ xz ⟨u, rfl⟩ ⟨P, sp, b₀, b1, b2⟩
  simp only [Units.inv_eq_val_inv] at H ⊢
  let I : Submodule C (End C W) := A.toSubmodule.map (mulRight C ξ)
  have mI : ∀ {x}, x ∈ I ↔ ∃ b ∈ A, b * ξ = x := Iff.rfl
  have il : ∀ a ∈ A, ∀ x ∈ I, a * x ∈ I := fun a m x ⟨b, o, e⟩ => e ▸ mI.2 ⟨a * b, mul_mem m o, mul_assoc _ _ _⟩
  have ir : ∀ a ∈ A, ∀ x ∈ I, x * a ∈ I := fun a m x ⟨b, o, e⟩ => e ▸ mI.2 ⟨b * a, mul_mem o m, by rw [mul_assoc, ← (H a m).2.1.eq, ← mul_assoc]; rfl⟩
  have iA : ∀ x ∈ I, x ∈ A := fun x ⟨b, o, e⟩ => e ▸ mul_mem o xA
  have xz' := xz.units_inv_right
  let α : End C (End C W) := mulLeft C z.1 * mulRight C (z⁻¹).1
  have aa : ∀ a, α a = z * a * (z⁻¹).1 := fun a => (mul_assoc _ _ _).symm
  have as : α.IsSemisimple := (isSemisimple_mulLeft_mulRight zs).1.mul_of_commute (commute_mulLeft_right _ _) (isSemisimple_mulLeft_mulRight (zs.of_mem_adjoin_singleton (units_inv_mem_subalgebra_of_finite _ z (Algebra.self_mem_adjoin_singleton _ _)))).2
  have hI : ∀ a ∈ A, α a * u - u * a ∈ I := fun a m => (H a m).2.2.imp fun b o => ⟨o.1, aa a ▸ o.2.symm⟩
  obtain ⟨x, xI, hx⟩ := exists_sub_mem_ker_of_isSemisimple (as.sub_of_commute (.one_right _) End.isSemisimple_id) I (fun x m => sub_mem (by
    obtain ⟨b, o, rfl⟩ := mI.1 m
    exact mI.2 ⟨_, (H b o).1, by simp only [aa, mul_assoc, xz'.eq]⟩) m) (u := u) (by simpa [sub_mul] using ir _ (units_inv_mem_subalgebra_of_finite A u uA) _ (hI u uA))
  have yI : u - x - u ∈ I := by simpa using xI
  have yA := sub_mem uA (iA x xI)
  generalize u - x = y at hx yI yA
  have yz : Commute y z := by
    rw [LinearMap.sub_apply, sub_eq_zero, aa, Units.mul_inv_eq_iff_eq_mul] at hx
    exact hx.symm
  have pA : ∀ Q : C[X], aeval y Q ∈ A ∧ Commute (aeval y Q) z ∧ aeval y Q - aeval u.1 Q ∈ I := fun Q => by
    induction Q using Polynomial.induction_on with
    | C a => exact ⟨by simp, by simpa using Algebra.commute_algebraMap_left a _, by simp⟩
    | add p q a b => exact ⟨map_add (aeval y) p q ▸ add_mem a.1 b.1, map_add (aeval y) p q ▸ a.2.1.add_left b.2.1, by rw [map_add, map_add, add_sub_add_comm]; exact add_mem a.2.2 b.2.2⟩
    | monomial n a i =>
      rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X]
      refine ⟨mul_mem i.1 yA, i.2.1.mul_left yz, ?_⟩
      convert add_mem (il _ i.1 _ yI) (ir _ uA _ i.2.2) using 1
      noncomm_ring
  have PI : aeval y P ∈ I := by simpa using add_mem (pA P).2.2 (mI.2 ⟨b₀, b1, b2.symm⟩)
  obtain ⟨Q, ⟨q, e⟩, r, f⟩ := exists_newton_iterate_of_separable sp N
  have sI : aeval y Q - u ∈ I := by
    have := ir _ (pA q).1 _ PI
    rw [← map_mul, ← e, map_sub, aeval_X] at this
    simpa using add_mem this yI
  have ss : (aeval y Q).IsSemisimple := End.isSemisimple_of_squarefree_aeval_eq_zero sp.squarefree (by
    obtain ⟨b, o, g⟩ := mI.1 PI
    rw [aeval_algHom_apply, f, map_mul, map_pow, ← g, (H b o).2.1.symm.mul_pow, pow_succ ξ, xn]
    simp)
  obtain ⟨-, sz, -⟩ := pA Q
  generalize aeval y Q = s at sI ss sz
  obtain ⟨b, o, g⟩ := mI.1 sI
  have sz' := sz.units_inv_right
  have sx : Commute ξ s := (H s (by simpa using add_mem (iA _ sI) uA)).2.1
  let φ := mulRight C s * α - mulLeft C s
  have fa : ∀ a, φ a = α a * s - s * a := fun _ => rfl
  have fs : End.IsSemisimple φ := ((isSemisimple_mulLeft_mulRight ss).2.mul_of_commute (LinearMap.ext fun a => by simp [aa, mul_assoc, sz'.eq]) as).sub_of_commute
    (LinearMap.ext fun a => by simp [aa, ← mul_assoc, sz.eq]) (isSemisimple_mulLeft_mulRight ss).1
  have fI : ∀ a ∈ A, φ a ∈ I := fun a m => by
    convert sub_mem (add_mem (hI a m) (il _ (aa a ▸ (H a m).1) _ sI)) (ir a m _ sI) using 1
    rw [fa]
    noncomm_ring
  have fp : ∀ n, ∀ a ∈ A, ∃ c ∈ A, (φ ^ n) a = c * ξ ^ n := fun n a m => by
    induction n with
    | zero => exact ⟨a, m, by simp⟩
    | succ n i =>
      obtain ⟨c, o, e⟩ := i
      obtain ⟨d, o', e'⟩ := mI.1 (fI c o)
      refine ⟨d, o', ?_⟩
      rw [pow_succ', End.mul_apply, e, pow_succ', ← mul_assoc, e', fa, fa, aa, aa, sub_mul]
      simp only [mul_assoc, ((xz'.mul_right sx).pow_left n).eq]
  refine ⟨b, o, ?_⟩
  rw [g, add_sub_cancel]
  refine ⟨ss, sz, fun a m => ?_⟩
  obtain ⟨c, -, e⟩ := fp N _ (iA _ (fI a m))
  rw [← aa, ← sub_eq_zero, ← fa]
  exact eq_zero_of_pow_apply_eq_zero_of_isSemisimple fs N a (by rw [e, xn, mul_zero])
end ProPGrothendieck.IR.J2
