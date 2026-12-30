import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
open scoped Matrix Classical
open Polynomial
noncomputable section
namespace AutomorphicRepresentationsGL.GaloisRepresentationBasics
open WeilDeligneTheory
variable {E H : Type} [Field E] [Group H] {n a b : ℕ}

def pol (M : Multiset E) : E[X] := (M.map fun α => X - C α).prod
lemma pol_eval (M : Multiset E) (t : E) : (pol M).eval t = (M.map fun α => t - α).prod := by
  simp [pol, eval_multiset_prod]
lemma pol_inj {M M' : Multiset E} (h : pol M = pol M') : M = M' := by
  have := congrArg roots h
  simpa [pol, roots_multiset_prod_X_sub_C] using this
lemma pol_card {A : Mat n E} {M} (h : A.charpoly = pol M) : M.card = n := by
  have := congrArg natDegree h
  simpa [pol, natDegree_multiset_prod_X_sub_C_eq_card] using this.symm
lemma det_aeval [IsAlgClosed E] {A : Mat n E} {M} (h : A.charpoly = pol M) (p : E[X]) :
    (aeval A p).det = (M.map fun α => p.eval α).prod := by
  have hc := pol_card h
  have key : ∀ S : Multiset E, (aeval A (pol S)).det = (M.map fun α => (pol S).eval α).prod := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp [pol]
    | cons β S ih =>
      have e : pol (β ::ₘ S) = (X - C β) * pol S := by simp [pol]
      have e2 : (aeval A (X - C β)).det = (M.map fun α => α - β).prod := by
        have := Matrix.eval_charpoly A β
        rw [h, pol_eval] at this
        have e3 : aeval A (X - C β) = -(Matrix.scalar (Fin n) β - A) := by
          simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
        rw [e3, Matrix.det_neg, ← this, Fintype.card_fin, ← hc, ← Multiset.card_map (fun α => β - α),
          ← Multiset.prod_map_neg, Multiset.map_map]
        simp
      rw [e, map_mul, Matrix.det_mul, ih, e2, ← Multiset.prod_map_mul]; simp
  have e : p = C p.leadingCoeff * pol p.roots := (IsAlgClosed.splits p).eq_prod_roots
  rw [e, map_mul, Matrix.det_mul, key]
  simp [Multiset.prod_map_mul, hc, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
lemma charpoly_eq_of_det_scalar_sub₂ [Infinite E] {A : Mat n E} {M : Multiset E}
    (h : ∀ t, (Matrix.scalar (Fin n) t - A).det = (M.map fun α => t - α).prod) : A.charpoly = pol M :=
  Polynomial.funext fun t => by rw [Matrix.eval_charpoly, h, pol_eval]
lemma charpoly_aeval [IsAlgClosed E] {A : Mat n E} {M} (h : A.charpoly = pol M) (p : E[X]) :
    (aeval A p).charpoly = pol (M.map fun α => p.eval α) := charpoly_eq_of_det_scalar_sub₂ fun t => by
  have := det_aeval h (C t - p)
  simpa [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def] using this
lemma charpoly_pow₂ [IsAlgClosed E] {A : Mat n E} {M} (h : A.charpoly = pol M) (f : ℕ) :
    (A ^ f).charpoly = pol (M.map (· ^ f)) := by simpa using charpoly_aeval h (X ^ f)
lemma charpoly_smul₂ [IsAlgClosed E] {A : Mat n E} {M} (h : A.charpoly = pol M) (c : E) :
    (c • A).charpoly = pol (M.map (· * c)) := by
  have := charpoly_aeval h (C c * X)
  rw [map_mul, aeval_C, aeval_X, ← Algebra.smul_def] at this
  simpa only [eval_mul, eval_C, eval_X, mul_comm] using this
lemma charpoly_inv₂ [IsAlgClosed E] {A B : Mat n E} {M} (h : A.charpoly = pol M) (e : A * B = 1) :
    B.charpoly = pol (M.map (·⁻¹)) := charpoly_eq_of_det_scalar_sub₂ fun t => by
  have h1 := det_aeval h (C t * X - 1)
  have h2 := det_aeval h X
  have hd : A.det * B.det = 1 := by rw [← Matrix.det_mul, e, Matrix.det_one]
  simp only [aeval_X, eval_X, Multiset.map_id'] at h2
  have h0 : ∀ α ∈ M, α ≠ 0 := fun α hα e0 => by
    rw [h2, Multiset.prod_eq_zero (e0 ▸ hα)] at hd; simp at hd
  have e3 : aeval A (C t * X - 1) = A * (Matrix.scalar (Fin n) t - B) := by
    rw [mul_sub, e, ← (Matrix.scalar_commute t (fun _ => Commute.all _ _) A).eq]
    simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
  rw [e3, Matrix.det_mul, h2] at h1
  refine mul_left_cancel₀ (Multiset.prod_ne_zero fun h => h0 0 h rfl) (h1.trans ?_)
  conv_rhs => rw [← Multiset.map_id' M, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun α hα => ?_)
  have := h0 α hα
  simp; field_simp

def IsSemisimpleMatrixRep (ρ : H →* Mat n E) : Prop := ∀ U, (∀ g, Stab (ρ g) U) → ∃ W, (∀ g, Stab (ρ g) W) ∧ IsCompl U W
lemma IsSemisimpleMatrixRep.sub {ρ : H →* Mat n E} {σ : H →* Mat a E} (h : IsSemisimpleMatrixRep ρ) {R : Matrix (Fin a) (Fin n) E}
    {I : Matrix (Fin n) (Fin a) E} (h1 : R * I = 1) (h2 : ∀ g, ρ g * I = I * σ g) : IsSemisimpleMatrixRep σ := fun U hU => by
  have hi : Function.Injective I.mulVecLin := fun v w e => by
    simpa [h1] using congrArg (R *ᵥ ·) e
  obtain ⟨W, w1, w2⟩ := h (U.map I.mulVecLin) fun g => by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hU g v hv, by simp [h2]⟩
  refine ⟨W.comap I.mulVecLin, fun g v hv => ?_, ?_, ?_⟩
  · have := w1 g _ hv
    simpa [h2] using this
  · rw [Submodule.disjoint_def]
    exact fun v a b => hi (by simpa using Submodule.disjoint_def.1 w2.1 _ ⟨v, a, rfl⟩ b)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨_, ⟨u, hu, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 (w2.2.eq_top ▸ Submodule.mem_top : I.mulVecLin v ∈ _)
    refine Submodule.mem_sup.2 ⟨u, hu, v - u, ?_, by simp⟩
    rw [Submodule.mem_comap, map_sub, ← e]; simpa using hw
lemma piece (ρ : H →* Mat n E) {U W : Submodule E (Fin n → E)} (hU : ∀ g, Stab (ρ g) U)
    (c : IsCompl U W) : ∃ (a : ℕ) (σ : H →* Mat a E) (R : Matrix (Fin a) (Fin n) E)
    (I : Matrix (Fin n) (Fin a) E), a = Module.finrank E U ∧ R * I = 1 ∧ (∀ g, ρ g * I = I * σ g) ∧
      (∀ v, I *ᵥ v ∈ U) ∧ (∀ v ∈ W, R *ᵥ v = 0) ∧ ∀ v, (I * R) *ᵥ v = U.projection W c v := by
  let e := (Module.finBasis E U).equivFun
  let R := LinearMap.toMatrix' (e.toLinearMap ∘ₗ U.projectionOnto W c)
  let I := LinearMap.toMatrix' (U.subtype ∘ₗ e.symm.toLinearMap)
  have h1 : R * I = 1 := ext_mv fun v => by simp [R, I, ← Matrix.mulVec_mulVec]
  have h4 : LinearMap.range I.mulVecLin = U := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp]; simp
  have h5 := fun g => Stab.mul_eq h1 (h4 ▸ hU g)
  refine ⟨_, cmp ρ R I h1 fun g g' => ?_, R, I, rfl, h1, fun g => ?_, fun v => h4.le ⟨v, rfl⟩,
    fun v hv => ?_, fun v => ?_⟩
  · have := h5 g'
    simp only [Matrix.mul_assoc] at this ⊢
    rw [this]
  · show _ = I * (R * ρ g * I)
    rw [← h5 g]; simp only [Matrix.mul_assoc]
  · rw [LinearMap.toMatrix'_mulVec]
    simp [Submodule.projectionOnto_apply_of_mem_right c hv]
  · simp [R, I, ← Matrix.mulVec_mulVec]
def HasIrreducibleDecomposition (ρ : H →* Mat n E) : Prop := ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ) (σ : ∀ i, H →* Mat (m i) E)
  (R : ∀ i, Matrix (Fin (m i)) (Fin n) E) (I : ∀ i, Matrix (Fin n) (Fin (m i)) E), (∀ i, Irred (σ i)) ∧
  (∀ i g, ρ g * I i = I i * σ i g) ∧ (∀ i, R i * I i = 1) ∧ (∀ i j, i ≠ j → R i * I j = 0) ∧
  ∑ i, I i * R i = 1
lemma IsSemisimpleMatrixRep.dc : ∀ (n : ℕ) (ρ : H →* Mat n E), IsSemisimpleMatrixRep ρ → HasIrreducibleDecomposition ρ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ h
  by_cases hn : n = 0
  · subst hn
    exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, Subsingleton.elim _ _⟩
  by_cases hi : Irred ρ
  · exact ⟨Unit, inferInstance, fun _ => n, fun _ => ρ, fun _ => 1, fun _ => 1, fun _ => hi, by simp,
      by simp, fun _ _ e => absurd rfl e, by simp⟩
  simp only [Irred, not_and, not_forall, not_or] at hi
  obtain ⟨U, hU, h0, h1⟩ := hi (Nat.pos_of_ne_zero hn)
  obtain ⟨W, hW, c⟩ := h U hU
  obtain ⟨a, σ, R, I, ha, a1, a2, a3, a4, a5⟩ := piece ρ hU c
  obtain ⟨b, τ, R', I', hb, b1, b2, b3, b4, b5⟩ := piece ρ hW c.symm
  have hab : a + b = n := by simpa [ha, hb] using Submodule.finrank_add_eq_of_isCompl c
  have ha0 : 0 < a := ha ▸ Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
  have ha1 : a < n := by simpa [ha] using Submodule.finrank_lt h1
  obtain ⟨ι, _, m, s, r, i, c1, c2, c3, c4, c5⟩ := ih a ha1 σ (h.sub a1 a2)
  obtain ⟨ι', _, m', s', r', i', d1, d2, d3, d4, d5⟩ := ih b (by omega) τ (h.sub b1 b2)
  have z1 : R * I' = 0 := ext_mv fun v => by simp [← Matrix.mulVec_mulVec, a4 _ (b3 v)]
  have z2 : R' * I = 0 := ext_mv fun v => by simp [← Matrix.mulVec_mulVec, b4 _ (a3 v)]
  have z3 : I * R + I' * R' = 1 := ext_mv fun v => by
    rw [Matrix.add_mulVec, a5, b5, Matrix.one_mulVec]
    exact Submodule.projection_add_projection_eq_self c v
  have as : ∀ {x y z w} (A : Matrix (Fin x) (Fin y) E) (B : Matrix (Fin y) (Fin n) E)
      (C : Matrix (Fin n) (Fin z) E) (D : Matrix (Fin z) (Fin w) E), A * B * (C * D) = A * (B * C) * D := by
    intros; simp only [Matrix.mul_assoc]
  refine ⟨ι ⊕ ι', inferInstance, Sum.rec m m', Sum.rec s s', Sum.rec (fun j => r j * R) fun j => r' j * R',
    Sum.rec (fun j => I * i j) fun j => I' * i' j, Sum.rec c1 d1, ?_, ?_, ?_, ?_⟩
  · rintro (j | j) g
    · show ρ g * (I * i j) = I * i j * s j g
      rw [← Matrix.mul_assoc, a2, Matrix.mul_assoc, c2, Matrix.mul_assoc]
    · show ρ g * (I' * i' j) = I' * i' j * s' j g
      rw [← Matrix.mul_assoc, b2, Matrix.mul_assoc, d2, Matrix.mul_assoc]
  · rintro (j | j)
    · exact (as _ _ _ _).trans (by rw [a1, Matrix.mul_one]; exact c3 j)
    · exact (as _ _ _ _).trans (by rw [b1, Matrix.mul_one]; exact d3 j)
  · rintro (j | j) (k | k) e
    · exact (as _ _ _ _).trans (by rw [a1, Matrix.mul_one]; exact c4 j k fun h => e (h ▸ rfl))
    · exact (as _ _ _ _).trans (by simp [z1])
    · exact (as _ _ _ _).trans (by simp [z2])
    · exact (as _ _ _ _).trans (by rw [b1, Matrix.mul_one]; exact d4 j k fun h => e (h ▸ rfl))
  · rw [Fintype.sum_sum_type, ← z3]
    congr 1
    · show ∑ j, I * i j * (r j * R) = _
      conv_rhs => rw [← Matrix.mul_one I, ← c5, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
    · show ∑ j, I' * i' j * (r' j * R') = _
      conv_rhs => rw [← Matrix.mul_one I', ← d5, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
lemma ex_equiv {ι κ α : Type} [Fintype ι] [Fintype κ] (f : ι → α) (g : κ → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : ι ≃ κ, ∀ i, g (e i) = f i := by
  have : ∀ a, Nonempty ({i // f i = a} ≃ {j // g j = a}) := fun a => Fintype.card_eq.1 (by
    have := congrArg (Multiset.count a) h
    simpa [Multiset.count_map, Fintype.card_subtype, eq_comm, Finset.card] using this)
  exact ⟨Equiv.ofFiberEquiv fun a => (this a).some, Equiv.ofFiberEquiv_map _⟩
theorem brauer_nesbitt_semisimple₂ [CharZero E] {ρ ρ' : H →* Mat n E} (h : IsSemisimpleMatrixRep ρ) (h' : IsSemisimpleMatrixRep ρ') (e : trc ρ = trc ρ') :
    ∃ X : GL (Fin n) E, ∀ g, X.val * ρ g = ρ' g * X.val := by
  have tr : ∀ {ρ : H →* Mat n E} {ι : Type} [Fintype ι] {m : ι → ℕ} {σ : ∀ i, H →* Mat (m i) E}
      {R : ∀ i, Matrix (Fin (m i)) (Fin n) E} {I : ∀ i, Matrix (Fin n) (Fin (m i)) E},
      (∀ i g, ρ g * I i = I i * σ i g) → (∀ i, R i * I i = 1) → ∑ i, I i * R i = 1 →
      (Finset.univ.val.map fun i => trc (σ i)).sum = trc ρ := fun {ρ ι _ m σ R I} a b c => by
    funext g
    rw [trc, ← mul_one (ρ g), ← c, Finset.mul_sum, Matrix.trace_sum, ← Finset.sum_eq_multiset_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, a, Matrix.trace_mul_cycle, b, Matrix.one_mul, trc]
  obtain ⟨ι, _, m, s, r, i, c1, c2, c3, c4, c5⟩ := IsSemisimpleMatrixRep.dc n ρ h
  obtain ⟨ι', _, m', s', r', i', d1, d2, d3, d4, d5⟩ := IsSemisimpleMatrixRep.dc n ρ' h'
  obtain ⟨ε, hε⟩ := ex_equiv _ _ (multiset_eq_of_sum_irreducible_eq (by simpa using fun j => ⟨_, _, c1 j, rfl⟩)
    (by simpa using fun j => ⟨_, _, d1 j, rfl⟩) ((tr c2 c3 c5).trans (e.trans (tr d2 d3 d5).symm)))
  choose A B x1 x2 x3 using fun j => bn' (d1 (ε j)) (c1 j) (hε j)
  have rc : ∀ j g, r j * ρ g = s j g * r j := fun j g => by
    rw [← Matrix.mul_one (r j * ρ g), ← c5, Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (r j), c2, ← Matrix.mul_assoc, c3, Matrix.one_mul]
    · intro k _ hk
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (r j), c2, ← Matrix.mul_assoc, c4 _ _ hk.symm]; simp
    · simp
  have inv : (∑ j, i' (ε j) * A j * r j) * ∑ j, i j * B j * r' (ε j) = 1 := by
    rw [← d5, ← ε.sum_comp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (r j), c3, Matrix.one_mul, ← Matrix.mul_assoc (A j), x1, Matrix.one_mul]
    · intro k _ hk
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (r j), c4 _ _ hk.symm]; simp
    · simp
  refine ⟨⟨_, _, inv, mul_eq_one_comm.1 inv⟩, fun g => ?_⟩
  show (∑ j, _) * _ = _ * ∑ j, _
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc, rc, ← Matrix.mul_assoc, Matrix.mul_assoc (i' _), ← x3]
  simp only [← Matrix.mul_assoc, d2]
end AutomorphicRepresentationsGL.GaloisRepresentationBasics
