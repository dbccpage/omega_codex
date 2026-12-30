import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.CharacteristicIdentity
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
open Polynomial Matrix UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.A12.CapelliOperator.GelfandCapelliNewton
variable {N : ℕ} {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable (A) in
def ev (s : ℂ) : A[X] →+* A := eval₂RingHom' (RingHom.id A) (algebraMap ℂ A s) fun a => (Algebra.commutes s a).symm
@[simp] theorem ev_C (s : ℂ) (a : A) : ev A s (C a) = a := eval₂_C _ _
@[simp] theorem ev_X (s : ℂ) : ev A s X = algebraMap ℂ A s := eval₂_X _ _
theorem capelliDet_eq_eval {φ : A →+* B} {e ι : Fin N → B} (h : IsExteriorTensorAlgebra φ e ι) (hφ : ∀ (c : ℂ) x, φ (c • x) = c • φ x)
    {E : Fin N → Fin N → A} (hE : SatisfiesGLCommutationRelations E) {c : A[X]}
    (hc : IsCapelliElement (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X (1 - N) c) (u : ℂ) :
    RamanujanSelberg.capelliColumnDet E u = (-1 : ℂ) ^ N • ev A (-u + ((N : ℂ) - 1) / 2) c := by
  set s := -u + ((N : ℂ) - 1) / 2 with hs
  set s0 := u + ((N : ℂ) - 1) / 2 with hs0
  have al (z : ℂ) : φ (algebraMap ℂ A z) = algebraMap ℂ B z := by simp [Algebra.algebraMap_eq_smul_one, hφ]
  have cm (p : A[X]) : ev B s (mapRingHom φ p) = φ (ev A s p) :=
    RingHom.congr_fun (Polynomial.ringHom_ext (f := (ev B s).comp (mapRingHom φ)) (g := φ.comp (ev A s)) (by simp) (by simp [al])) p
  have hp : ∀ l (n : ℤ), ev B s (pr (ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X) l (1 - N + n)) =
      pr (ww φ e E (algebraMap ℂ A (-s0))) l n := by
    intro l
    induction l with
    | nil => simp [pr]
    | cons b l ih =>
      intro n
      rw [pr, pr, map_mul, add_assoc, ih]
      congr 1
      simp only [ww, ChevalleyEilenbergAlgebra.eta, map_sub, map_mul, map_sum, cm, ev_C]
      congr 3
      rw [map_add, ev_X, map_intCast, ← map_intCast (algebraMap ℂ A), ← map_intCast (algebraMap ℂ A) n, ← map_add, ← map_add]
      congr 1; rw [hs, hs0]; push_cast; ring
  have hC : IsCapelliElement φ e E (algebraMap ℂ A (-s0)) 0 (ev A s c) := fun l h1 h2 => by
    rw [← hp, add_zero, hc l h1 h2, map_mul, el_polynomial_C, ev_C, cm]
  have := RamanujanSelberg.CapelliMultilinearExpansion.Md_sum_smul_Fm_eq_det_neg_smul h hφ hE s0 hC 1
  rw [RamanujanSelberg.CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet]
  simpa [Matrix.one_apply, det_neg] using this
theorem capelli' {E : (Fin N) → (Fin N) → A} (hE : SatisfiesGLCommutationRelations E) (j0 : (Fin N)) : ∃ (c : A[X]) (Y : (Fin N) → (Fin N) → A[X]),
    (∀ u, RamanujanSelberg.capelliColumnDet E u = (-1 : ℂ) ^ N • ev A (-u + ((N : ℂ) - 1) / 2) c) ∧
    c.coeff (Fintype.card (Fin N)) = 1 ∧ (∀ k > Fintype.card (Fin N), c.coeff k = 0) ∧
    (∀ k a b, E a b * c.coeff k = c.coeff k * E a b) ∧ (∀ j a, (Y j a).coeff (Fintype.card (Fin N)) = 0) ∧
    (∀ j k, Y j k * X - ∑ a, Y j a * C (E a k) = if j = k then c else 0) ∧
    ∀ j, (X - (Fintype.card (Fin N) : A[X])) * Y j j - ∑ a, C (E a j) * Y j a = c.comp (X + C (-1)) := by
  obtain ⟨e, ι, h0⟩ := exists_exterior_interior_matrices (σ := (Fin N)) (A := A)
  set φ : A →+* Matrix (Finset (Fin (Fintype.card (Fin N)))) (Finset (Fin (Fintype.card (Fin N)))) A := Matrix.scalar _ with hφ
  clear_value φ
  have h := h0.poly
  have hE' : SatisfiesGLCommutationRelations fun a b => (C (E a b) : A[X]) := fun a b c d => by
    simp only [← C_mul, ← C_sub, hE a b c d]; split_ifs <;> simp
  have hx : ∀ y : A[X], X * y = y * X := fun y => X_mul
  obtain ⟨c, hc⟩ := h.exC hE' hx (1 - Fintype.card (Fin N))
  have et : ∀ b, eta (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) b = C (eta φ e E b) := fun b => by
    simp [ChevalleyEilenbergAlgebra.eta]
  have hw : ∀ b n, ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X b n =
      C (e b) * X + C (e b * n - eta φ e E b) := fun b n => by
    rw [ww, et]; simp [mul_add, add_sub_assoc]
  have hs : ∀ l n, sh _ (pr (ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X) l n) =
      pr (ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X) l (n - 1) := by
    intro l
    induction l with
    | nil => simp [pr]
    | cons b l ih =>
      intro n
      have k : sh _ (ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X b n) =
          ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X b (n - 1) := by
        rw [hw, hw, map_add, map_mul, sh_C, sh_C, sh_X]
        simp only [Int.cast_sub, Int.cast_one, mul_sub, mul_one, map_sub]; abel
      rw [pr, pr, map_mul, ih, k, add_sub_cancel_right, sub_add_cancel]
  have hc' : IsCapelliElement (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X (1 - Fintype.card (Fin N) - 1) (sh A c) :=
    fun l hl hN => by rw [← hs, hc l hl hN, map_mul, el_polynomial_C, sh_C, sh_map]
  obtain ⟨Y, y1, y2, y3⟩ := h.cof hE' hx hc hc'
  have d := pr_coeff_length_and_coeff_eq_zero (fun b n => ⟨_, hw b n⟩) (j0 :: er j0) (1 - Fintype.card (Fin N))
  rw [hc _ (nodup_cons_er j0) (length_er_add_one j0), el_polynomial_C, List.length_cons, length_er_add_one] at d
  simp only [coeff_C_mul, coe_mapRingHom, coeff_map] at d
  refine ⟨c, Y, capelliDet_eq_eval h0 (by rw [hφ]; exact RamanujanSelberg.CapelliMultilinearExpansion.scal_hom) hE (by simpa using hc), h0.eq (nodup_cons_er j0) (by simpa using d.1), fun k hk => h0.zero (nodup_cons_er j0) (d.2 k hk), fun k a b => ?_,
    fun j a => h0.zero (nodup_er_append_singleton j) ?_, fun j k => ?_, fun j => ?_⟩
  · simpa using congrArg (coeff · k) (h.central hE' hx hc a b)
  · have := congrArg (coeff · (Fintype.card (Fin N))) (y1 j a)
    simp only [el_polynomial_C, coeff_C_mul, coeff_mul_C, coe_mapRingHom, coeff_map] at this
    rw [← this, (pr_coeff_length_and_coeff_eq_zero (fun b n => ⟨_, hw b n⟩) _ _).2 _ (by rw [← length_er_add_one j]; omega), zero_mul]
  · rw [← y2 j k, ← length_er_add_one j]; simp
  · rw [← sh_eq, ← y3 j]; simp [sub_eq_add_neg]
theorem newton' {E : (Fin N) → (Fin N) → A} (hE : SatisfiesGLCommutationRelations E) (j0 : (Fin N)) : ∃ c : A[X],
    (∀ u, RamanujanSelberg.capelliColumnDet E u = (-1 : ℂ) ^ N • ev A (-u + ((N : ℂ) - 1) / 2) c) ∧
    c.coeff (Fintype.card (Fin N)) = 1 ∧ (∀ k > Fintype.card (Fin N), c.coeff k = 0) ∧
    (∀ a b, ∑ i ∈ Finset.range (Fintype.card (Fin N) + 1), (of E ^ i) a b * c.coeff i = 0) ∧
    ∀ k ≤ Fintype.card (Fin N), ((c - c.comp (X + C (-1))) * X).coeff k =
      ∑ i ∈ Finset.range (Fintype.card (Fin N) + 1 - k), c.coeff (k + i) * (of E ^ i).trace := by
  obtain ⟨c, Y, c0, c1, c2, c3, y0, y1, y2⟩ := capelli' hE j0
  let Z : ℕ → Matrix (Fin N) (Fin N) A := fun k => of fun j a => (Y j a * X).coeff k
  have z1 : ∀ k, Z k = c.coeff k • (1 : Matrix (Fin N) (Fin N) A) + Z (k + 1) * of E := fun k => by
    ext j a
    have := congrArg (coeff · k) (y1 j a)
    simp only [coeff_sub, finset_sum_coeff, coeff_mul_C] at this
    simp only [Z, Matrix.add_apply, Matrix.smul_apply, mul_apply, of_apply, coeff_mul_X, one_apply, eq_add_of_sub_eq this]
    split_ifs <;> simp
  have z2 : ∀ n k, Z k = ∑ i ∈ Finset.range n, c.coeff (k + i) • of E ^ i + Z (k + n) * of E ^ n := by
    intro n k
    induction n with
    | zero => simp
    | succ n ih => rw [ih, z1 (k + n), Finset.sum_range_succ, add_mul, add_assoc, mul_assoc, ← pow_succ', smul_mul_assoc,
        one_mul, add_assoc]
  have z3 : ∀ k ≤ Fintype.card (Fin N), Z k = ∑ i ∈ Finset.range (Fintype.card (Fin N) + 1 - k), c.coeff (k + i) • of E ^ i := by
    intro k hk
    have : Z (Fintype.card (Fin N) + 1) = 0 := by ext j a; simpa [Z] using y0 j a
    rw [z2 (Fintype.card (Fin N) + 1 - k) k, show k + (Fintype.card (Fin N) + 1 - k) = Fintype.card (Fin N) + 1 by omega, this]; simp
  have cp : ∀ k i a b, c.coeff k * (of E ^ i) a b = (of E ^ i) a b * c.coeff k := by
    intro k i
    induction i with
    | zero => intro a b; simp [one_apply]
    | succ i ih => intro a b; simp only [pow_succ, mul_apply, Finset.mul_sum, Finset.sum_mul, of_apply]
                   exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ih, mul_assoc, mul_assoc, c3]
  refine ⟨c, c0, c1, c2, fun a b => ?_, fun k hk => ?_⟩
  · have := congrFun (congrFun (z3 0 (by simp)) a) b
    simpa [Z, Matrix.sum_apply, cp] using this.symm
  have cv : ∀ a, E a j0 * Z k j0 a - Z k j0 a * E a j0 = Z k a a - Z k j0 j0 := by
    intro a
    simp only [z3 k hk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, c3, mul_assoc, mul_assoc, ← mul_sub, Cov.pow hE]; simp [mul_sub]
  have e : (c - c.comp (X + C (-1))) * X = C (Fintype.card (Fin N) : A) * (Y j0 j0 * X) +
      ∑ a, (C (E a j0) * (Y j0 a * X) - Y j0 a * X * C (E a j0)) := by
    have := y1 j0 j0
    rw [if_pos rfl] at this
    rw [← y2 j0]; conv_lhs => rw [← this]
    simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, X_mul (p := Y j0 j0), mul_assoc, X_mul_C, map_natCast]
    abel
  have t : (Z k).trace = ∑ i ∈ Finset.range (Fintype.card (Fin N) + 1 - k), c.coeff (k + i) * (of E ^ i).trace := by
    rw [z3 k hk]; simp [trace_sum]
  rw [e, ← t]
  simp only [coeff_add, finset_sum_coeff, coeff_sub, coeff_C_mul, coeff_mul_C]
  simp only [Z, of_apply] at cv
  simp [cv, Z, trace]
theorem capelliDet_apply_of_gelfand {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin N → Fin N → Module.End ℂ V} (hE : SatisfiesGLCommutationRelations E)
    (hN : 0 < N) (lam : Fin N → ℂ) (v : V) (hv : ∀ m, (of E ^ m).trace v = UnitaryWhittaker.pp lam m • v) (u : ℂ) :
    RamanujanSelberg.capelliColumnDet E u v = (∏ i, (u + lam i)) • v := by
  obtain ⟨c, c0, c1, c2, c3, c4⟩ := newton' hE ⟨0, hN⟩
  set q : ℂ[X] := ∏ i, (X - C (lam i + ((Fintype.card (Fin N) : ℂ) - 1) / 2)) with hq
  have qd : q.natDegree = Fintype.card (Fin N) := by rw [hq, natDegree_finset_prod_X_sub_C_eq_card]; simp
  have qm : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  set D := c - q.map (algebraMap ℂ (Module.End ℂ V)) with hD
  have dc : ∀ k, D.coeff k v = c.coeff k v - q.coeff k • v := fun k => by simp [hD]
  have R : ∀ k ≤ Fintype.card (Fin N), ((D - D.comp (X + C (-1))) * X).coeff k v =
      ∑ i ∈ Finset.range (Fintype.card (Fin N) + 1 - k), UnitaryWhittaker.pp lam i • D.coeff (k + i) v := by
    intro k hk
    have : (D - D.comp (X + C (-1))) * X = (c - c.comp (X + C (-1))) * X -
        ((q - q.comp (X + C (-1))) * X).map (algebraMap ℂ (Module.End ℂ V)) := by
      simp only [hD, sub_comp, Polynomial.map_mul, Polynomial.map_sub, map_comp, map_X, Polynomial.map_add, map_C,
        map_neg, map_one, Polynomial.map_neg, Polynomial.map_one, sub_mul]
      abel
    rw [this, coeff_sub, coeff_map, c4 k hk, q_rec lam q hq k hk]
    simp [dc, hv, LinearMap.sum_apply, smul_sub, Finset.sum_smul, smul_smul, mul_comm]
  have p0 : ∀ T : Module.End ℂ V, UnitaryWhittaker.pp lam 0 • T v = (Fintype.card (Fin N) : ℂ) • T v := fun T => by
    rw [← map_smul, ← hv 0]; simp [Nat.cast_smul_eq_nsmul]
  have z : ∀ n k, Fintype.card (Fin N) ≤ k + n → D.coeff k v = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rcases (show Fintype.card (Fin N) ≤ k from hk).eq_or_lt with e | e
      · rw [dc, ← e, c1, ← qd, qm.coeff_natDegree]; simp
      · rw [dc, c2 k e, coeff_eq_zero_of_natDegree_lt (qd ▸ e)]; simp
    | succ n ih =>
      intro k hk
      by_cases h : Fintype.card (Fin N) ≤ k + n
      · exact ih k h
      have r := R k (by omega)
      rw [show Fintype.card (Fin N) + 1 - k = (Fintype.card (Fin N) - k) + 1 by omega, Finset.sum_range_succ',
        Finset.sum_eq_zero fun i _ => by rw [ih _ (by omega), smul_zero], zero_add, p0, add_zero] at r
      have : ((D - D.comp (X + C (-1))) * X).coeff k v = (k : ℂ) • D.coeff k v := by
        rcases k with _ | k
        · simp
        · rw [coeff_mul_X, shift_coeff D v k fun m hm => ih m (by omega)]; simp
      rw [this, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, Nat.cast_inj] at r
      exact r.resolve_left (by omega)
  have hev (s : ℂ) : ev _ s c v = q.eval s • v := by
    have d : c.natDegree < Fintype.card (Fin N) + 1 := Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 c2)
    change eval₂ (RingHom.id _) _ c v = _
    rw [eval₂_eq_sum_range' _ d, eval_eq_sum_range, qd, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, RingHom.id_apply,
      sub_eq_zero.1 ((dc i).symm.trans (z _ i le_add_self)), smul_smul, mul_comm]
  rw [c0, LinearMap.smul_apply, hev, smul_smul, hq, eval_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_X, eval_C, Fintype.card_fin]; ring
end ArtinSoluble.X.A12.CapelliOperator.GelfandCapelliNewton
