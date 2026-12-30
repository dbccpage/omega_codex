import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ColumnDeterminant.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.Row
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.Polynomiality

open Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet.ColumnDeterminantExpansion

variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}

def SatisfiesGlRelations₂ (E : Fin n → Fin n → R) : Prop :=
  ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - if d = a then E c b else 0

theorem commutator_list_prod_eq_sum {ι : Type} [DecidableEq ι] (x : R) (f : ι → R) (l : List ι) (hl : l.Nodup) :
    x * (l.map f).prod - (l.map f).prod * x =
      (l.map fun k => (l.map (Function.update f k (x * f k - f k * x))).prod).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have e1 : l.map (Function.update f a (x * f a - f a * x)) = l.map f :=
      List.map_congr_left fun k hk => Function.update_of_ne (by rintro rfl; exact ha hk) _ _
    have e2 : (l.map fun k => ((a :: l).map (Function.update f k (x * f k - f k * x))).prod) =
        l.map fun k => f a * (l.map (Function.update f k (x * f k - f k * x))).prod :=
      List.map_congr_left fun k hk => by
        rw [List.map_cons, List.prod_cons, Function.update_of_ne (by rintro rfl; exact ha hk)]
    rw [List.map_cons (f := fun k => ((a :: l).map (Function.update f k (x * f k - f k * x))).prod), List.sum_cons, e2, List.sum_map_mul_left, ← ih hl', List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons, e1, Function.update_self]
    noncomm_ring

theorem polynomial_update (M : Fin n → Fin n → Fin n → R) (c d : Fin n → Fin n) (k : Fin n) (y : R) (a b : ℂ) (i j : Fin n)
    (h : y = a • M k i (d k) - b • M k (c k) j) :
    ((List.finRange n).map (Function.update (fun k => M k (c k) (d k)) k y)).prod =
      a • P M (Function.update c k i) d - b • P M c (Function.update d k j) := by
  have key : ∀ f : Fin n → R, ((List.finRange n).map f).prod = MultilinearMap.mkPiAlgebraFin ℂ n R f := by
    intro f; rw [MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map]
  rw [h, P, P, key, key, key, MultilinearMap.map_update_sub, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul]
  congr 3 <;> funext k' <;> by_cases e : k' = k <;> simp [e, Function.update_apply]

theorem commutator_Mu_eq {E : Fin n → Fin n → R} (hE : SatisfiesGlRelations₂ E) (u : ℂ) (i j k c d : Fin n) :
    E i j * ShiftedMatrixEntry E u k c d - ShiftedMatrixEntry E u k c d * E i j = dl j c • ShiftedMatrixEntry E u k i d - dl d i • ShiftedMatrixEntry E u k c j := by
  have := hE i j c d
  simp only [Mu_eq, Algebra.algebraMap_eq_smul_one, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_add, smul_smul]
  rw [add_sub_add_right_eq_sub, this]
  unfold dl
  simp only [eq_comm (a := i) (b := d), eq_comm (a := c) (b := j)]
  by_cases h1 : j = c <;> by_cases h2 : d = i <;> simp [h1, h2]

theorem central {E : Fin n → Fin n → R} (hE : SatisfiesGlRelations₂ E) (u : ℂ) (i j : Fin n) : Commute (E i j) (capelliDeterminant E u) := by
  have hM := adj_Mu E u hE
  rw [Commute, SemiconjBy, ← sub_eq_zero, capelliDeterminant_eq, F, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have e : ∀ σ : Equiv.Perm (Fin n), E i j * ((σ.sign : ℤ) • P (ShiftedMatrixEntry E u) (id ∘ σ) id) - ((σ.sign : ℤ) • P (ShiftedMatrixEntry E u) (id ∘ σ) id) * E i j =
      (σ.sign : ℤ) • P (ShiftedMatrixEntry E u) (Function.update id j i ∘ σ) id - (σ.sign : ℤ) • P (ShiftedMatrixEntry E u) (id ∘ σ) (Function.update id i j) := by
    intro σ
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, P, commutator_list_prod_eq_sum _ _ _ (List.nodup_finRange n), ← Fin.sum_univ_def]
    congr 1
    rw [Finset.sum_congr rfl fun k _ => polynomial_update (ShiftedMatrixEntry E u) (id ∘ σ) id k _ _ _ i j (commutator_Mu_eq hE u i j k _ _), Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (σ.symm j)]
      · simp only [dl, Function.comp, id, Equiv.apply_symm_apply, if_true, one_smul]
        congr 1
        funext k
        simp [Function.update_apply, Equiv.eq_symm_apply]
      · intro k _ hk
        have : j ≠ σ k := fun e => hk (by simp [e])
        simp [dl, this]
      · simp
    · rw [Finset.sum_eq_single i]
      · simp [dl]
      · intro k _ hk
        simp [dl, hk]
      · simp
  simp only [e, Finset.sum_sub_distrib]
  change F (ShiftedMatrixEntry E u) (Function.update id j i) id - F (ShiftedMatrixEntry E u) id (Function.update id i j) = 0
  by_cases h : i = j
  · subst h; rw [show Function.update (id : Fin n → Fin n) i i = id from Function.update_eq_self i id, sub_self]
  · rw [F_left_zero _ _ _ fun hi => h (hi (a₁ := i) (a₂ := j) (by simp [h])),
      F_right_zero hM _ _ fun hi => h (hi (a₁ := i) (a₂ := j) (by simp [Ne.symm h])), sub_zero]

theorem commute_rowDet (x : R) {A : Fin n → Fin n → R} (h : ∀ a b, Commute x (A a b)) : Commute x (rdt A) := by
  unfold rdt
  refine Commute.sum_right _ _ _ fun σ _ => Commute.smul_right (Commute.list_prod_right _ _ fun y hy => ?_) _
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
  exact h _ _

theorem cdet_eq_rdt_rev {E : Fin n → Fin n → R} (hE : SatisfiesGlRelations₂ E) (u : ℂ) :
    capelliDeterminant E u = rdt fun i i' => ShiftedMatrixEntry E u i i'.rev i.rev := by
  have h1 := F_left (ShiftedMatrixEntry E u) id Fin.revPerm Fin.revPerm
  have h2 := F_right (adj_Mu E u hE) id Fin.revPerm id
  simp only [Function.id_comp] at h1 h2
  rw [h2, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h1
  rw [capelliDeterminant_eq, ← h1]; rfl

theorem comm_Mu (x : R) {E : Fin n → Fin n → R} (h : ∀ a b, Commute x (E a b)) (u : ℂ) (k a b) : Commute x (ShiftedMatrixEntry E u k a b) := by
  rw [Mu_eq]; exact (h _ _).add_right (Algebra.commutes _ _).symm

theorem commute_capelliDet {E : Fin n → Fin n → R} (hE : SatisfiesGlRelations₂ E) (u v : ℂ) : Commute (capelliDeterminant E u) (capelliDeterminant E v) := by
  rw [cdet_eq_rdt_rev hE v]
  exact commute_rowDet _ fun _ _ => comm_Mu _ (fun a b => (central hE u a b).symm) _ _ _ _

def ev (u : ℂ) : R[X] →+* R := eval₂RingHom' (RingHom.id R) (algebraMap ℂ R u) fun a => Algebra.commute_algebraMap_right u a

theorem ev_eq (u : ℂ) (p : R[X]) : ev u p = eval₂ (RingHom.id R) (algebraMap ℂ R u) p := rfl
theorem ev_C (u : ℂ) (a : R) : ev u (C a) = a := by simp [ev_eq]
theorem ev_X (u : ℂ) : ev u (X : R[X]) = algebraMap ℂ R u := by simp [ev_eq]

theorem ev_inj {p q : R[X]} (h : ∀ u, ev u p = ev u q) : p = q := by
  rw [← sub_eq_zero]
  have h0 : ∀ u, ev u (p - q) = 0 := fun u => by rw [map_sub, h, sub_self]
  generalize p - q = r at h0
  ext j
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have : (∑ i ∈ r.support, monomial i (φ (r.coeff i)) : ℂ[X]) = 0 := by
    apply Polynomial.funext
    intro u
    have := congrArg φ (h0 u)
    rw [ev_eq, eval₂_eq_sum, sum_def, map_sum, map_zero] at this
    rw [eval_finset_sum, eval_zero, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.id_apply, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, eval_monomial, smul_eq_mul, mul_comm]
  have h2 := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', coeff_zero] at h2
  by_cases hj : j ∈ r.support
  · rwa [if_pos hj] at h2
  · rw [notMem_support_iff.1 hj, map_zero]

theorem divide (c : R[X]) (hc : c.Monic) (hd : 0 < c.natDegree) (hcc : ∀ z, Commute (C (ev z c)) c) (l : List ℂ) :
    ∀ (B : R[X]) (x : R), c * B = (l.map fun z => X - C (algebraMap ℂ R z)).prod * C x → (l.map fun z => ev z c).prod * x = 0 := by
  induction l using List.reverseRecOn with
  | nil =>
    intro B x h
    simp only [List.map_nil, List.prod_nil, one_mul] at h ⊢
    by_cases hB : B = 0
    · rw [hB, mul_zero] at h; exact C_eq_zero.1 h.symm
    · have := hc.natDegree_mul' hB
      rw [h, natDegree_C] at this; omega
  | append_singleton l z ih =>
    intro B x h
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h ⊢
    rw [mul_assoc]
    set a := algebraMap ℂ R z
    have cen : ∀ (w : ℂ) (p : R[X]), Commute (X - C (algebraMap ℂ R w)) p := fun w p =>
      (commute_X p).sub_left (ev_inj (p := C _ * p) (q := p * C _) fun u => by rw [map_mul, map_mul, ev_C, Algebra.commutes])
    have cl : ∀ p : R[X], Commute (l.map fun z => X - C (algebraMap ℂ R z)).prod p := fun p =>
      Commute.list_prod_left _ _ fun y hy => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy; exact cen w p
    have hm : (X - C a).Monic := monic_X_sub_C a
    have h0 : ev z (C (ev z c) * B) = 0 := by
      have := congrArg (ev z) h
      rw [map_mul, map_mul, map_mul, map_sub, ev_X, ev_C, sub_self, mul_zero, zero_mul] at this
      rw [map_mul, ev_C, this]
    have h1 := modByMonic_add_div (C (ev z c) * B) (X - C a)
    nontriviality R
    have h2 : (C (ev z c) * B) %ₘ (X - C a) = 0 := by
      have h3 := eq_C_of_degree_le_zero (p := (C (ev z c) * B) %ₘ (X - C a)) (by
        have := degree_modByMonic_lt (C (ev z c) * B) hm
        rw [degree_X_sub_C] at this
        exact Nat.WithBot.lt_one_iff_le_zero.1 this)
      rw [← h1, map_add, map_mul, map_sub, ev_X, ev_C, sub_self, zero_mul, add_zero, h3, ev_C] at h0
      rw [h3, h0, C_0]
    rw [h2, zero_add] at h1
    refine ih ((C (ev z c) * B) /ₘ (X - C a)) _ (hm.isRegular.left ?_)
    simp only
    rw [← mul_assoc, (cen z c).eq, mul_assoc, h1, ← mul_assoc, ← (hcc z).eq, mul_assoc, h, (cl _).eq, C_mul,
      ← mul_assoc, ← mul_assoc, ← (cen z _).eq, mul_assoc (X - _), ← (cl _).eq]
    simp only [mul_assoc, a]

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_res
