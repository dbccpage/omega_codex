import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Matrix ProPGrothendieck.VirtuallySolubleAction
variable {C : Type} [Field C]
theorem triangular_diagonal_eq_up_to_coboundary {S : Type} (σ : S → C →+* C) (n : ℕ) : ∀ (A B : S → Matrix (Fin n) (Fin n) C) (P : Matrix (Fin n) (Fin n) C), (∀ s, (A s).BlockTriangular id ∧ (B s).BlockTriangular id ∧ A s * P.map (σ s) = P * B s) →
    (∀ x, P *ᵥ x = 0 → x = 0) → ∃ (π : Equiv.Perm (Fin n)) (u : Fin n → C), ∀ i, u i ≠ 0 ∧ ∀ s, A s i i * σ s (u i) = u i * B s (π i) (π i) := by
  induction n with
  | zero => exact fun _ _ _ _ _ => ⟨1, 0, (·.elim0)⟩
  | succ n ih =>
  intro A B P h i
  obtain ⟨j, j0, jm⟩ := (Set.toFinite {j | P j 0 ≠ 0}).exists_maximal (by
    by_contra o
    simpa using congrFun (i (Pi.single 0 1) (funext fun k => by simpa using not_not.1 fun q => o ⟨k, q⟩)) 0)
  replace j0 : P j 0 ≠ 0 := j0
  have z : ∀ k, j < k → P k 0 = 0 := fun k l => by_contra fun o => l.not_ge (jm o l.le)
  have e : ∀ s i k, ∑ m, A s i m * σ s (P m k) = ∑ m, P i m * B s m k := fun s i k => congrFun (congrFun (h s).2.2 i) k
  have c : ∀ s i, ∑ m, A s i m * σ s (P m 0) = P i 0 * B s 0 0 := fun s i => (e s i 0).trans (Finset.sum_eq_single 0 (fun m _ o => by rw [(h s).2.1 (Fin.pos_iff_ne_zero.2 o), mul_zero]) (by simp))
  have t : ∀ s k m, k ≠ j → m ≤ k → P k 0 / P j 0 * A s j m = 0 := fun s k m o l => (lt_or_gt_of_ne o).elim (fun q => by rw [(h s).1 (l.trans_lt q), mul_zero]) fun q => by simp [z k q]
  obtain ⟨π, u, w⟩ := ih (fun s => of fun k m => A s (j.succAbove k) (j.succAbove m) - P (j.succAbove k) 0 / P j 0 * A s j (j.succAbove m)) (fun s => (B s).submatrix .succ .succ)
    (of fun k m => P (j.succAbove k) m.succ - P (j.succAbove k) 0 / P j 0 * P j m.succ) (fun s => ⟨fun k m l => by
      have l : j.succAbove m < j.succAbove k := Fin.succAbove_lt_succAbove_iff.2 l
      rw [of_apply, @(h s).1 (j.succAbove k) (j.succAbove m) l, t s _ _ (j.succAbove_ne k) l.le, sub_zero], fun k m l => (h s).2.1 (Fin.succ_lt_succ_iff.2 l), Matrix.ext fun k m => by
      have a := Fin.sum_univ_succAbove (fun x => (A s (j.succAbove k) x - P (j.succAbove k) 0 / P j 0 * A s j x) * σ s (P x m.succ - P x 0 / P j 0 * P j m.succ)) j
      have b := Fin.sum_univ_succ fun x => (P (j.succAbove k) x - P (j.succAbove k) 0 / P j 0 * P j x) * B s x m.succ
      rw [div_self j0, one_mul, sub_self, map_zero, mul_zero, zero_add] at a
      rw [div_mul_cancel₀ _ j0, sub_self, zero_mul, zero_add] at b
      refine a.symm.trans (.trans ?_ b)
      have : ∀ x, (A s (j.succAbove k) x - P (j.succAbove k) 0 / P j 0 * A s j x) * σ s (P x m.succ - P x 0 / P j 0 * P j m.succ) = A s (j.succAbove k) x * σ s (P x m.succ) - P (j.succAbove k) 0 / P j 0 * (A s j x * σ s (P x m.succ)) -
        σ s (P j m.succ / P j 0) * (A s (j.succAbove k) x * σ s (P x 0) - P (j.succAbove k) 0 / P j 0 * (A s j x * σ s (P x 0))) := fun x => by simp only [map_sub, map_mul, map_div₀]; ring
      simp only [this, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, c]
      rw [e, e, ← mul_assoc _ (P j 0), div_mul_cancel₀ _ j0, sub_self, mul_zero, sub_zero]⟩) fun x o => by
      have := i (Fin.cons (-(∑ m, P j m.succ * x m) / P j 0) x) (funext fun k => by
        rw [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        refine j.succAboveCases ?_ (fun k => ?_) k
        · rw [mul_div_cancel₀ _ j0]; simp
        · refine .trans ?_ (congrFun o k)
          simp only [mulVec, dotProduct, of_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring)
      exact funext fun k => congrFun this k.succ
  refine ⟨(finSuccEquiv' j).trans (π.optionCongr.trans (finSuccEquiv n).symm), j.insertNth (P j 0) u, fun k => j.succAboveCases ⟨by simpa, fun s => ?_⟩ (fun k => ⟨by simpa using (w k).1, fun s => ?_⟩) k⟩
  · simpa using (Finset.sum_eq_single j (fun m _ o => (lt_or_gt_of_ne o).elim (fun q => by rw [(h s).1 q, zero_mul]) fun q => by simp [z m q]) (by simp)).symm.trans (c s j)
  · simpa [t s _ _ (j.succAbove_ne k) le_rfl] using (w k).2 s
variable {n : ℕ}
theorem blockTriangular_mul_apply_diag₃ {M N : Matrix (Fin n) (Fin n) C} (a : M.BlockTriangular id) (b : N.BlockTriangular id) (i) : (M * N) i i = M i i * N i i :=
  mul_apply.trans (Finset.sum_eq_single i (fun m _ o => (lt_or_gt_of_ne o).elim (fun q => by rw [a q, zero_mul]) fun q => by rw [b q, mul_zero]) (by simp))
theorem blockTriangular_pow_and_diag_pow {M : Matrix (Fin n) (Fin n) C} (a : M.BlockTriangular id) (k : ℕ) : (M ^ k).BlockTriangular id ∧ ∀ i, (M ^ k) i i = M i i ^ k := by
  induction k with
  | zero => exact ⟨by simpa using blockTriangular_one, by simp⟩
  | succ k h => exact ⟨pow_succ M k ▸ h.1.mul a, fun i => by rw [pow_succ, blockTriangular_mul_apply_diag₃ h.1 a, h.2, pow_succ]⟩
theorem charpoly_roots_eq_diag_of_conj_blockTriangular (g : GL (Fin n) C) {M : Matrix (Fin n) (Fin n) C} (a : (g⁻¹.1 * M * g.1).BlockTriangular id) : M.charpoly.roots = Finset.univ.val.map fun i => (g⁻¹.1 * M * g.1) i i := by
  have := charpoly_units_conj g⁻¹ M
  rw [← coe_units_inv, inv_inv] at this
  rw [← this, charpoly_of_isUpperTriangular _ a, Finset.prod_eq_multiset_prod]
  exact .trans (by rw [Multiset.map_map]; rfl) (Polynomial.roots_multiset_prod_X_sub_C _)
variable [IsAlgClosed C] [CharZero C] {K : Type} [Group K]
theorem exists_triangular_basis_of_commutator_unipotent (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module C V] [FiniteDimensional C V] (ρ : K →* End C V), finrank C V = n → (∀ c ∈ commutator K, IsNilpotent (ρ c - 1)) →
    ∃ b : Basis (Fin n) C V, ∀ e i j, j < i → b.repr (ρ e (b j)) i = 0 := by
  induction n with
  | zero => exact fun V _ _ _ _ h _ => ⟨finBasisOfFinrankEq C V h, fun _ => (·.elim0)⟩
  | succ n ih =>
  intro V _ _ _ ρ h u
  have := nontrivial_of_finrank_eq_succ h
  obtain ⟨x, x0, e⟩ := exists_common_eigenvector_of_commutator_unipotent u
  obtain ⟨r, q⟩ := exists_monoidHom_pair_mem (eq_zero_of_zero_pair_mem_intertwined_mkQ (C ∙ x)) fun k => exists_mem_intertwinedPairsOutOf_mkQ (x := ρ k) (Submodule.span_le.2 (by
    rintro _ rfl
    exact (e k).elim fun c o => Submodule.mem_span_singleton.2 ⟨c, o.symm⟩) : (C ∙ x) ≤ (C ∙ x).comap (ρ k))
  obtain ⟨b, w⟩ := ih _ r (by have := (C ∙ x).finrank_quotient_add_finrank; rw [finrank_span_singleton x0] at this; omega) fun c m => isNilpotent_sub_one_of_pair_mem (eq_zero_of_zero_pair_mem_intertwined_mkQ _) q (u c m)
  let a := (Basis.singleton PUnit.{1} C).map (LinearEquiv.toSpanNonzeroSingleton C V x x0)
  refine ⟨(a.sumQuot b).reindex ((finSuccEquiv n).trans ((Equiv.optionEquivSumPUnit _).trans (.sumComm _ _))).symm, fun k i j l => ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 l.ne_zero
  have q : ∀ v, (C ∙ x).mkQ (ρ k v) = r k ((C ∙ x).mkQ v) := q k
  rw [Basis.repr_reindex_apply]
  induction j using Fin.cases with
  | zero => simp [q, -Submodule.mkQ_apply, show ∀ y : C ∙ x, (C ∙ x).mkQ y = 0 from fun y => (Submodule.Quotient.mk_eq_zero _).2 y.2]
  | succ j => simpa [q, -Submodule.mkQ_apply, show ∀ j, (C ∙ x).mkQ (a.sumQuot b (.inr j)) = b j from a.sumQuot_inr b] using w k i j (Fin.succ_lt_succ_iff.1 l)
theorem exists_conj_blockTriangular_of_commutator (ρ : K →* Matrix (Fin n) (Fin n) C) (h : ∀ c ∈ commutator K, IsNilpotent (ρ c - 1)) : ∃ g : GL (Fin n) C, ∀ e, (g⁻¹.1 * ρ e * g.1).BlockTriangular id := by
  obtain ⟨b, w⟩ := exists_triangular_basis_of_commutator_unipotent n (Fin n → C) (toLinAlgEquiv'.toMonoidHom.comp ρ) (by simp) fun c m => by simpa using (h c m).map (toLinAlgEquiv' (R := C))
  refine ⟨⟨(Pi.basisFun C _).toMatrix b, b.toMatrix (Pi.basisFun C _), Basis.toMatrix_mul_toMatrix_flip .., Basis.toMatrix_mul_toMatrix_flip ..⟩, fun e i j l => .trans ?_ (w e i j l)⟩
  have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b (Pi.basisFun C _) b (Pi.basisFun C _) (toLin' (ρ e))
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
  exact (congrFun (congrFun this i) j).trans (LinearMap.toMatrix_apply ..)
theorem exists_conj_blockTriangular (M : Matrix (Fin n) (Fin n) C) : ∃ g : GL (Fin n) C, (g⁻¹.1 * M * g.1).BlockTriangular id := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset M.charpoly.roots.toFinset
  have u : IsUnit (scalar (Fin n) c - M) := (isUnit_iff_isUnit_det _).2 (by rw [← eval_charpoly]; simpa [M.charpoly_monic.ne_zero] using hc)
  obtain ⟨g, w⟩ := exists_conj_blockTriangular_of_commutator ((Units.coeHom _).comp (zpowersHom _ u.unit)) fun e m => by simp [show e = 1 from Abelianization.commutator_subset_ker (.id _) m]
  refine ⟨g, fun i j l => ?_⟩
  have := w (.ofAdd 1) l
  rw [show ((Units.coeHom _).comp (zpowersHom _ u.unit)) (.ofAdd 1) = scalar (Fin n) c - M by simp, mul_sub, sub_mul, mul_assoc, (scalar_commute c (fun _ => .all _ _) _).eq, Units.inv_mul_cancel_left] at this
  simpa [show i ≠ j from l.ne'] using this
end ProPGrothendieck.SO.F
