import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Matrix
open Gal (Mat toMat tri)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCNL O] [IsDomain O] [IsDiscreteValuationRing O]

theorem exists_diag {M : Mat n O} {α : Fin (n + 1) → O} (inj : Function.Injective α) (r : M.charpoly = ∏ i, (.X - .C (α i))) : ∃ χ : Mat n O → Fin (n + 1) → O,
    (∀ A, Commute A M → A.charpoly = ∏ i, (.X - .C (χ A i))) ∧ (∀ A B, Commute A M → Commute B M → χ (A * B) = χ A * χ B) ∧
    ∀ (q : Polynomial O) i, χ (Polynomial.aeval M q) i = q.eval (α i) := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra O K), IsFractionRing O K := ⟨FractionRing O, inferInstance, inferInstance, inferInstance⟩
  have ij := IsFractionRing.injective O K
  let ι : Mat n O →ₐ[O] Mat n K := (Algebra.ofId O K).mapMatrix
  let D : (Fin (n + 1) → O) →ₐ[O] Mat n K := (diagonalAlgHom O).comp ((Algebra.ofId O K).compLeft _)
  have hD (a) : D a = diagonal fun i => algebraMap O K (a i) := rfl
  have iD : Function.Injective D := diagonal_injective.comp ij.comp_left
  have cp (A) : (ι A).charpoly = A.charpoly.map (algebraMap O K) := charpoly_map A (algebraMap O K)
  have ex (i) : ∃ v, Module.End.HasEigenvector (toLin' (ι M)) (algebraMap O K (α i)) v := Module.End.HasEigenvalue.exists_hasEigenvector <| by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', cp, r]
    exact .map ((Polynomial.isRoot_prod ..).2 ⟨i, by simp⟩)
  choose v hv using ex
  obtain ⟨U, hU⟩ := (linearIndependent_cols_iff_isUnit (A := (Matrix.of v)ᵀ)).1 (Module.End.eigenvectors_linearIndependent' _ _ (ij.comp inj) v hv)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Mat n O →ₐ[O] Mat n K, ∀ A, ψ A = U⁻¹.1 * ι A * U.1 := ⟨(MulSemiringAction.toAlgHom O _ (ConjAct.toConjAct U⁻¹)).comp ι, fun _ => rfl⟩
  have hM : ψ M = D α := by
    rw [hψ, mul_assoc, Units.inv_mul_eq_iff_eq_mul, hU, hD]; ext i k
    rw [mul_diagonal]; exact (congrFun (hv k).apply_eq_smul i).trans (mul_comm ..)
  have k (A) (c : Commute A M) : ∃ d, ψ A = D d ∧ A.charpoly = ∏ i, (.X - .C (d i)) := by
    obtain ⟨d, e⟩ : ∃ d, diagonal d = ψ A := ⟨_, IsDiag.diagonal_diag fun i k ne => by_contra fun z => ne <| inj <| ij <| by
      have := congrFun₂ (c.map ψ).eq i k
      rw [hM, hD, mul_diagonal, diagonal_mul, mul_comm] at this
      exact (mul_right_cancel₀ z this).symm⟩
    have h := charpoly_diagonal d
    rw [e, hψ, charpoly_mul_comm, Units.mul_inv_cancel_left, cp] at h
    choose a ha using fun i => IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O (d i) from
      ⟨_, A.charpoly_monic, by rw [← Polynomial.eval_map, h]; exact (Polynomial.isRoot_prod ..).2 ⟨i, by simp⟩⟩)
    exact ⟨a, by simp only [hD, ha, e], Polynomial.map_injective _ ij (by simp [h, Polynomial.map_prod, ha])⟩
  choose! χ a b using k
  refine ⟨χ, b, fun A B c d => iD (by rw [← a _ (c.mul_left d), _root_.map_mul, _root_.map_mul, a A c, a B d]), fun q i => ?_⟩
  have := a (Polynomial.aeval M q) (by simpa using (Commute.all q .X).map (Polynomial.aeval M))
  rw [← Polynomial.aeval_algHom_apply, hM, Polynomial.aeval_algHom_apply] at this
  rw [← iD this]; simp

theorem exists_fixed {c : O} (m : c ∈ maximalIdeal O) (r : Polynomial O) : ∃ t, t = 1 + c * r.eval t := by
  let f (t) := 1 + c * r.eval t
  have s {k a b} (h : a - b ∈ maximalIdeal O ^ k) : f a - f b ∈ maximalIdeal O ^ (k + 1) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']; exact Ideal.mul_mem_mul m (Ideal.mem_of_dvd _ (Polynomial.sub_dvd_eval_sub ..) h)
  have i (k a b) : f^[k] a - f^[k] b ∈ maximalIdeal O ^ k := by
    induction k with | zero => simp | succ k ih => simpa only [Function.iterate_succ_apply'] using s ih
  have := @IsPrecomplete.prec' _ _ (maximalIdeal O) O _ _ _ (f^[·] 0)
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  obtain ⟨t, h⟩ := this fun l => by obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l; rw [Function.iterate_add_apply]; apply i
  refine ⟨t, sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top).le (Ideal.mem_iInf.2 fun k => Ideal.pow_le_pow_right k.le_succ ?_))⟩
  have := sub_mem (s (h k)) (h (k + 1))
  rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this

theorem exists_root {q : Polynomial O} {a c : O} (m : c ∈ maximalIdeal O) (h : q.eval a = q.derivative.eval a ^ 2 * c) : ∃ t, q.IsRoot (c * t + a) := by
  obtain ⟨t, e⟩ := exists_fixed m (.X ^ 2 * (q.taylor a).divX.divX.comp (.C (-q.derivative.eval a * c) * .X))
  have k (r : Polynomial O) (x) : r.eval x = r.divX.eval x * x + r.coeff 0 := by
    conv_lhs => rw [← r.divX_mul_X_add, Polynomial.eval_add, Polynomial.eval_mul_X, Polynomial.eval_C]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_C] at e
  refine ⟨-q.derivative.eval a * t, ?_⟩
  rw [Polynomial.IsRoot, ← Polynomial.taylor_eval, ← mul_assoc, mul_comm c, k (q.taylor a), k (q.taylor a).divX, Polynomial.coeff_divX, Polynomial.taylor_coeff_zero,
    Polynomial.taylor_coeff_one, h]
  linear_combination -q.derivative.eval a ^ 2 * c * e

abbrev Cv (a : ℕ → O) (b : O) : Prop := UltraRing.mk a = algebraMap O _ b
variable {a a' : ℕ → O} {b b' : O}

theorem cv_iff_eventually_sub_mem_pow : Cv a b ↔ ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, a m - b ∈ maximalIdeal O ^ e :=
  (RingHom.sub_mem_ker_iff (UltraRing.mk (A := O)) (y := fun _ => b)).symm.trans UltraRing.mk_eq_zero
theorem mk_ae (h : ∀ᶠ m in NatHyperfilter, a m = a' m) : UltraRing.mk a = UltraRing.mk a' :=
  (RingHom.sub_mem_ker_iff _).1 (UltraRing.mk_eq_zero.2 fun _ => h.mono fun _ e => by simp [e])
theorem eventually_ne_of_converges (h : Cv a b) (h' : Cv a' b') (ne : b ≠ b') : ∀ᶠ m in NatHyperfilter, a m ≠ a' m :=
  Ultrafilter.eventually_not.2 fun e => ne (FaithfulSMul.algebraMap_injective _ _ (h.symm.trans ((mk_ae e).trans h')))
theorem converges_mul₂ (h : Cv a b) (h' : Cv a' b') : Cv (a * a') (b * b') := by rw [Cv, _root_.map_mul, _root_.map_mul, h, h']

theorem exists_cv_isRoot_of_simple_root {q : Polynomial (ℕ → O)} {r : Polynomial O} (h : q.map UltraRing.mk = r.map (algebraMap O _)) (z : r.eval b = 0) (ne : r.derivative.eval b ≠ 0) :
    ∃ a, Cv a b ∧ ∀ᶠ m in NatHyperfilter, (q.map (Pi.evalRingHom _ m)).IsRoot (a m) := by
  have k {q : Polynomial (ℕ → O)} {r : Polynomial O} (h : q.map UltraRing.mk = r.map (algebraMap O _)) : Cv (fun m => (q.map (Pi.evalRingHom _ m)).eval b) (r.eval b) := by
    rw [Cv, ← Polynomial.eval_map_apply, ← h]
    exact (congrArg _ (funext fun m => Polynomial.eval_map_apply (p := q) (Pi.evalRingHom _ m) fun _ => b)).trans (Polynomial.eval_map_apply (p := q) UltraRing.mk fun _ => b).symm
  have k0 := k h
  have k1 := k (q := q.derivative ^ 2) (r := r.derivative ^ 2) (by simp only [Polynomial.map_pow, ← Polynomial.derivative_map, h])
  simp only [Polynomial.map_pow, ← Polynomial.derivative_map, Polynomial.eval_pow] at k1
  have dv {u d : ℕ → O} (z : UltraRing.mk u = 0) (ne : UltraRing.mk d ≠ 0) : ∃ c, UltraRing.mk c = 0 ∧ ∀ᶠ m in NatHyperfilter, u m = d m * c m := by
    obtain h | h := (Ultrafilter.eventually_or (f := NatHyperfilter)).1 (.of_forall fun m => ValuationRing.dvd_total (d m) (u m)) <;> obtain ⟨c, h⟩ := h.choice <;>
      have := (mk_ae h).trans (UltraRing.mk.map_mul _ c)
    exacts [⟨c, (mul_eq_zero.1 (this.symm.trans z)).resolve_left ne, h⟩, (ne (by rwa [z, zero_mul] at this)).elim]
  obtain ⟨c, c0, e⟩ := dv (k0.trans (by rw [z, _root_.map_zero])) (k1.trans_ne (by simpa))
  obtain ⟨t, ht⟩ := ((e.and (UltraRing.mk_mem_maximalIdeal.1 (c0 ▸ zero_mem _ : UltraRing.mk c ∈ maximalIdeal _))).mono fun m h => exists_root h.2 h.1).choice
  exact ⟨c * t + fun _ => b, by rw [Cv, _root_.map_add, _root_.map_mul, c0, zero_mul, zero_add]; rfl, ht⟩

def matrixLimit : (ℕ → Mat n O) →+* Mat n (UltraRing O) := UltraRing.mk.mapMatrix.comp (Matrix.piRingEquiv (β := fun _ : ℕ => O)).symm.toRingHom
abbrev MCv (M : ℕ → Mat n O) (N : Mat n O) : Prop := matrixLimit M = (algebraMap O _).mapMatrix N
variable {M M' : ℕ → Mat n O} {N : Mat n O}

theorem mlim_congr_of_eventually_eq (h : ∀ᶠ m in NatHyperfilter, M m = M' m) : matrixLimit M = matrixLimit M' := Matrix.ext fun i k => mk_ae (h.mono fun _ e => congrFun₂ e i k)

theorem exists_converging_charpoly_roots (h : MCv M N) {α : Fin (n + 1) → O} (inj : Function.Injective α) (r : N.charpoly = ∏ i, (.X - .C (α i))) :
    ∃ a : Fin (n + 1) → ℕ → O, (∀ i, Cv (a i) (α i)) ∧ ∀ᶠ m in NatHyperfilter, Function.Injective (a · m) ∧ (M m).charpoly = ∏ i, (.X - .C (a i m)) := by
  choose a c z using fun i => exists_cv_isRoot_of_simple_root (q := (Matrix.of fun i k m => M m i k).charpoly) (r := Lagrange.nodal .univ α) (b := α i)
    (by rw [Lagrange.nodal, ← r, ← charpoly_map, ← charpoly_map]; exact congrArg charpoly h) (Lagrange.eval_nodal_at_node (Finset.mem_univ i)) (by
      rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)]
      exact Lagrange.eval_nodal_not_at_node fun k m => inj.ne (Finset.ne_of_mem_erase m).symm)
  have ij : ∀ᶠ m in NatHyperfilter, ∀ i k, i ≠ k → a i m ≠ a k m := by simp only [eventually_all]; exact fun i k n => eventually_ne_of_converges (c i) (c k) (inj.ne n)
  refine ⟨a, c, (ij.and (eventually_all.2 z)).mono fun m ⟨ij, z⟩ => ?_⟩
  replace ij : Function.Injective (a · m) := fun i k => not_imp_not.1 (ij i k)
  simp only [← charpoly_map] at z
  have mo := (M m).charpoly_monic
  have := (Multiset.prod_X_sub_C_dvd_iff_le_roots mo.ne_zero _).2 ((Multiset.le_iff_subset (Finset.univ.nodup.map ij)).2
    (Multiset.forall_mem_map_iff.2 fun i _ => (Polynomial.mem_roots mo.ne_zero).2 (z i)))
  rw [Multiset.map_map] at this
  exact ⟨ij, Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Lagrange.nodal_monic (s := .univ) (v := (a · m))) mo this (by simp)⟩

theorem eventually_eq_one_of_pow_eq_one [CharZero O] (h : matrixLimit M = 1) {k : ℕ} (ne : k ≠ 0) : ∀ᶠ m in NatHyperfilter, M m ^ k = 1 → M m = 1 := by
  have d (M : ℕ → Mat n O) : UltraRing.mk (fun m => (M m).det) = (matrixLimit M).det :=
    (congrArg _ (funext fun m => ((Pi.evalRingHom _ m).map_det (.of fun i k m => M m i k)).symm)).trans ((UltraRing.mk (A := O)).map_det (.of fun i k m => M m i k))
  have c : Cv (fun m => ((∑ i ∈ .range k, M ^ i) m).det) ((k : O) ^ (n + 1)) := (d _).trans (by simp [h, ← diagonal_natCast])
  refine (eventually_ne_of_converges c (a' := 0) (b' := 0) rfl (by simpa)).mono fun m n e => sub_eq_zero.1 ?_
  refine (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero n).left).left ?_
  simp only [Finset.sum_apply, Pi.pow_apply, geom_sum_mul, e, sub_self, mul_zero]

theorem trace_eq {α : Fin (n + 1) → O} (r : N.charpoly = ∏ i, (.X - .C (α i))) : N.trace = ∑ i, α i := by
  rw [trace_eq_neg_charpoly_nextCoeff, r, Polynomial.prod_X_sub_C_nextCoeff, neg_neg]

theorem converges_trace_of_matrixConverges (h : MCv M N) : Cv (fun m => (M m).trace) N.trace := by
  simp only [trace, ← Finset.sum_fn, Cv, map_sum]; exact congrArg trace h

end ArtinAllFields.EF.MC.Interpolation₂
