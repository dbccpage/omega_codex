import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix
open scoped Kronecker
section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]
def commutatorKroneckerMatrix (X : Matrix m m K) : Matrix (m × m) (m × m) K := X ⊗ₖ 1 - 1 ⊗ₖ Xᵀ
def matrixEntriesVector₂ (M : Matrix m m K) : m × m → K := fun p => M p.1 p.2
theorem commutatorKroneckerMatrix_mulVec_entries (X M : Matrix m m K) : commutatorKroneckerMatrix X *ᵥ matrixEntriesVector₂ M = matrixEntriesVector₂ (X * M - M * X) := by
  funext ⟨i, j⟩
  simp [commutatorKroneckerMatrix, matrixEntriesVector₂, sub_mulVec, mulVec, dotProduct, Fintype.sum_prod_type, mul_apply, kroneckerMap_apply, one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, if_true]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem vecMul_commutatorKroneckerMatrix (X : Matrix m m K) (w : m × m → K) : w ᵥ* commutatorKroneckerMatrix X = commutatorKroneckerMatrix Xᵀ *ᵥ w := by
  funext ⟨i, j⟩
  simp [commutatorKroneckerMatrix, vecMul, sub_mulVec, vecMul_sub, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [@eq_comm _ y j, @eq_comm _ x i]
theorem mul_vecMulVec_eq_vecMulVec_mulVec (A : Matrix (m × m) (m × m) K) (u w : m × m → K) : A * vecMulVec u w = vecMulVec (A *ᵥ u) w := by
  ext p q; simp [vecMulVec_apply, mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
theorem vecMulVec_mul_eq_vecMulVec_vecMul (A : Matrix (m × m) (m × m) K) (u w : m × m → K) : vecMulVec u w * A = vecMulVec u (w ᵥ* A) := by
  ext p q; simp [vecMulVec_apply, mul_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
theorem vecMulVec_mulVec_eq_dotProduct_smul (u w v : m × m → K) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext p; simp [mulVec, vecMulVec_apply, dotProduct, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [Finset.mul_sum]
theorem smul_mulVec_prod_index (c : K) (A : Matrix (m × m) (m × m) K) (v : m × m → K) : (c • A) *ᵥ v = c • (A *ᵥ v) := by
  funext p; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
theorem single_one_mul_single_one_eq_ite (a b c d : m) : single a b (1 : K) * single c d 1 = if b = c then single a d 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · first | exact single_mul_single_of_ne h _ _ | exact single_mul_single_of_ne h | simp [single_mul_single_of_ne, h]
theorem single_mul_mul_single_eq_smul (M : Matrix m m K) (i j : m) : single i j (1 : K) * M * single i j 1 = M j i • single i j 1 := by
  ext x y; by_cases hx : i = x <;> by_cases hy : j = y <;> simp [mul_apply, single_apply, hx, hy, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem commutatorKroneckerMatrix_single_sq {i j : m} (h : i ≠ j) : commutatorKroneckerMatrix (single i j (1 : K)) * commutatorKroneckerMatrix (single i j 1) = (-2 : K) • vecMulVec (matrixEntriesVector₂ (single i j (1 : K))) (matrixEntriesVector₂ (single j i 1)) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨M, rfl⟩ : ∃ M : Matrix m m K, matrixEntriesVector₂ M = v := ⟨Matrix.of fun a b => v (a, b), rfl⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, commutatorKroneckerMatrix_mulVec_entries, commutatorKroneckerMatrix_mulVec_entries, smul_mulVec_prod_index, vecMulVec_mulVec_eq_dotProduct_smul]
  have e : single i j (1 : K) * single i j 1 = 0 := by rw [single_one_mul_single_one_eq_ite, if_neg h.symm]
  have d : matrixEntriesVector₂ (single j i (1 : K)) ⬝ᵥ matrixEntriesVector₂ M = M j i := by simp [dotProduct, matrixEntriesVector₂, Fintype.sum_prod_type, single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h1 : single i j (1 : K) * (single i j 1 * M) = 0 := by rw [← mul_assoc, e, zero_mul]
  have h2 : M * single i j (1 : K) * single i j 1 = 0 := by rw [mul_assoc, e, mul_zero]
  have h3 : single i j (1 : K) * (M * single i j 1) = M j i • single i j 1 := by rw [← mul_assoc, single_mul_mul_single_eq_smul]
  rw [d, mul_sub, sub_mul, h1, h2, h3, single_mul_mul_single_eq_smul]
  funext p; simp [matrixEntriesVector₂, single_apply] <;> split_ifs <;> ring
theorem traceless_generators_mem_of_commutator_stable (h3 : 3 ≤ Fintype.card m) (T : Submodule K (m × m → K)) (hT : ∀ X, ∀ v ∈ T, commutatorKroneckerMatrix X *ᵥ v ∈ T) {i j : m} (hij : i ≠ j) (h0 : matrixEntriesVector₂ (single i j (1 : K)) ∈ T) :
    (∀ a b, a ≠ b → matrixEntriesVector₂ (single a b (1 : K)) ∈ T) ∧ ∀ a b, matrixEntriesVector₂ (single a a (1 : K) - single b b 1) ∈ T := by
  have c (X M : Matrix m m K) (h : matrixEntriesVector₂ M ∈ T) : matrixEntriesVector₂ (X * M - M * X) ∈ T := commutatorKroneckerMatrix_mulVec_entries X M ▸ hT X _ h
  have n (M : Matrix m m K) (h : matrixEntriesVector₂ M ∈ T) : matrixEntriesVector₂ (-M) ∈ T := T.neg_mem h
  have sA (b : m) (hb : b ≠ i) : matrixEntriesVector₂ (single i b (1 : K)) ∈ T := by
    simpa [single_one_mul_single_one_eq_ite, hb] using n _ (c (single j b 1) _ h0)
  have sB1 (a b : m) (hab : a ≠ b) (hb : b ≠ i) : matrixEntriesVector₂ (single a b (1 : K)) ∈ T := by
    simpa [single_one_mul_single_one_eq_ite, Ne.symm hab] using c (single a i 1) _ (sA b hb)
  have sB (a b : m) (hab : a ≠ b) : matrixEntriesVector₂ (single a b (1 : K)) ∈ T := by
    by_cases hb : b = i
    · subst hb
      obtain ⟨e, he⟩ : ((Finset.univ.erase b).erase a).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.pred_card_le_card_erase (s := Finset.univ.erase b) (a := a)
        have := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset m)) (a := b)
        rw [Finset.card_univ] at this
        omega
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
      simpa [single_one_mul_single_one_eq_ite, hab, Ne.symm hab, he.1, he.2] using n _ (c (single e b 1) _ (sB1 a e (Ne.symm he.1) he.2))
    · exact sB1 a b hab hb
  refine ⟨sB, fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab; rw [sub_self]; exact (show matrixEntriesVector₂ (0 : Matrix m m K) = 0 from rfl) ▸ T.zero_mem
  · simpa [single_one_mul_single_one_eq_ite, hab, Ne.symm hab] using c (single a b 1) _ (sB b a (Ne.symm hab))
def rankOneLeftFactors (V : Submodule K (Matrix (m × m) (m × m) K)) (w : m × m → K) : Submodule K (m × m → K) where
  carrier := {u | vecMulVec u w ∈ V}
  add_mem' {u u'} hu hu' := by
    have : vecMulVec (u + u') w = vecMulVec u w + vecMulVec u' w := by ext; simp [vecMulVec_apply, add_mul]
    simpa [this] using V.add_mem hu hu'
  zero_mem' := by
    have : vecMulVec (0 : m × m → K) w = 0 := by ext; simp [vecMulVec_apply]
    simp [this]
  smul_mem' c u hu := by
    have : vecMulVec (c • u) w = c • vecMulVec u w := by ext; simp [vecMulVec_apply, mul_assoc]
    simpa [this] using V.smul_mem c hu
def rankOneRightFactors (V : Submodule K (Matrix (m × m) (m × m) K)) (u : m × m → K) : Submodule K (m × m → K) where
  carrier := {w | vecMulVec u w ∈ V}
  add_mem' {w w'} hw hw' := by
    have : vecMulVec u (w + w') = vecMulVec u w + vecMulVec u w' := by ext; simp [vecMulVec_apply, mul_add]
    simpa [this] using V.add_mem hw hw'
  zero_mem' := by
    have : vecMulVec u (0 : m × m → K) = 0 := by ext; simp [vecMulVec_apply]
    simp [this]
  smul_mem' c w hw := by
    have : vecMulVec u (c • w) = c • vecMulVec u w := by ext; simp [vecMulVec_apply, mul_left_comm]
    simpa [this] using V.smul_mem c hw
end
theorem hasBigAdjointSpan_of_conjugationLieAlgebra_eq_top : FullLieAlgebraImpliesBigAdjointSpan := by
  intro K m _ _ _ _ h3 N hN
  set V := Submodule.span K ((fun a : Matrix m m K => a ⊗ₖ a.adjugateᵀ) '' (N : Set (Matrix m m K))) with hV
  have hf (a b : Matrix m m K) : (a ⊗ₖ a.adjugateᵀ) * (b ⊗ₖ b.adjugateᵀ) = (a * b) ⊗ₖ (a * b).adjugateᵀ := by
    rw [← mul_kronecker_mul, adjugate_mul_distrib, transpose_mul]
  have hmul : ∀ A ∈ V, ∀ B ∈ V, A * B ∈ V := by
    intro A hA B hB
    refine Submodule.span_induction (p := fun A _ => A * B ∈ V) ?_ (by simp) (fun x y _ _ hx hy => by rw [add_mul]; exact V.add_mem hx hy) (fun c x _ hx => by rw [smul_mul_assoc]; exact V.smul_mem c hx) hA
    rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction (p := fun B _ => (a ⊗ₖ a.adjugateᵀ) * B ∈ V) ?_ (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact V.add_mem hx hy) (fun c x _ hx => by rw [mul_smul_comm]; exact V.smul_mem c hx) hB
    rintro _ ⟨b, hb, rfl⟩
    rw [hf]; exact Submodule.subset_span ⟨a * b, N.mul_mem ha hb, rfl⟩
  have hone : (1 : Matrix (m × m) (m × m) K) ∈ V := Submodule.subset_span ⟨1, N.one_mem, by simp⟩
  have hD (X : Matrix m m K) : commutatorKroneckerMatrix X ∈ V := by
    have hX : X ∈ conjugationLieAlgebra (N : Set (Matrix m m K)) := by rw [hN]; exact Submodule.mem_top
    first | exact hX | (simp only [conjugationLieAlgebra, Submodule.mem_comap] at hX; convert hX using 1; simp [commutatorKroneckerMatrix])
  obtain ⟨i, j, hij⟩ : ∃ i j : m, i ≠ j := Fintype.exists_pair_of_one_lt_card (by omega)
  have r1 : vecMulVec (matrixEntriesVector₂ (single i j (1 : K))) (matrixEntriesVector₂ (single j i 1)) ∈ V := by
    have := V.smul_mem (-2 : K)⁻¹ (hmul _ (hD (single i j 1)) _ (hD (single i j 1)))
    rwa [commutatorKroneckerMatrix_single_sq hij, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this
  have cl (w : m × m → K) : ∀ X, ∀ v ∈ rankOneLeftFactors V w, commutatorKroneckerMatrix X *ᵥ v ∈ rankOneLeftFactors V w := fun X v hv => by
    show vecMulVec _ w ∈ V
    rw [← mul_vecMulVec_eq_vecMulVec_mulVec]; exact hmul _ (hD X) _ hv
  have rl (u : m × m → K) : ∀ X, ∀ v ∈ rankOneRightFactors V u, commutatorKroneckerMatrix X *ᵥ v ∈ rankOneRightFactors V u := fun X v hv => by
    show vecMulVec u _ ∈ V
    rw [show commutatorKroneckerMatrix X *ᵥ v = v ᵥ* commutatorKroneckerMatrix Xᵀ by rw [vecMul_commutatorKroneckerMatrix, transpose_transpose], ← vecMulVec_mul_eq_vecMulVec_vecMul]; exact hmul _ hv _ (hD Xᵀ)
  obtain ⟨c1, c2⟩ := traceless_generators_mem_of_commutator_stable h3 _ (cl (matrixEntriesVector₂ (single j i 1))) hij r1
  let f : m × m → m × m → K := fun p => if p.1 = p.2 then matrixEntriesVector₂ (single p.1 p.1 (1 : K) - single i i 1) else matrixEntriesVector₂ (single p.1 p.2 1)
  have fC (p : m × m) : f p ∈ rankOneLeftFactors V (matrixEntriesVector₂ (single j i 1)) := by
    dsimp only [f]; split_ifs with h
    · exact c2 _ _
    · exact c1 _ _ h
  have fV (p q : m × m) : vecMulVec (f p) (f q) ∈ V := by
    obtain ⟨d1, d2⟩ := traceless_generators_mem_of_commutator_stable h3 _ (rl (f p)) (Ne.symm hij) (show vecMulVec (f p) (matrixEntriesVector₂ (single j i (1 : K))) ∈ V from fC p)
    show f q ∈ rankOneRightFactors V (f p)
    rw [show f q = if q.1 = q.2 then matrixEntriesVector₂ (single q.1 q.1 (1 : K) - single i i 1) else matrixEntriesVector₂ (single q.1 q.2 1) from rfl]
    split_ifs with h
    · exact d2 _ _
    · exact d1 _ _ h
  have hf1 : ∀ p r : m × m, r ≠ (i, i) → f p r = if p = r then 1 else 0 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hr
    have hr' : ¬ (i = c ∧ i = d) := fun h => hr (by rw [← h.1, ← h.2])
    by_cases hab : a = b
    · subst hab; simp [f, matrixEntriesVector₂, single_apply, hr', Prod.ext_iff]
    · simp [f, matrixEntriesVector₂, single_apply, hab, Prod.ext_iff]
  have hdot (p : m × m) : f p ⬝ᵥ matrixEntriesVector₂ 1 = 0 := by
    obtain ⟨a, b⟩ := p
    have t (M : Matrix m m K) : matrixEntriesVector₂ M ⬝ᵥ matrixEntriesVector₂ 1 = M.trace := by simp [dotProduct, matrixEntriesVector₂, Fintype.sum_prod_type, one_apply, trace]
    by_cases hab : a = b
    · subst hab; simp [f, t, trace, single_apply, Finset.sum_sub_distrib]
    · simp [f, t, trace, single_apply, hab]
  let ι := {p : m × m // p ≠ (i, i)} × {q : m × m // q ≠ (i, i)}
  let g : ι → Matrix (m × m) (m × m) K := fun x => vecMulVec (f x.1) (f x.2)
  let π : Matrix (m × m) (m × m) K →ₗ[K] ι → K := { toFun := fun A x => A x.1 x.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hg : LinearIndependent K g := by
    refine LinearIndependent.of_comp π ?_
    convert (Pi.basisFun K ι).linearIndependent using 1
    funext x y
    rw [Pi.basisFun_apply]
    show vecMulVec (f x.1) (f x.2) y.1 y.2 = (Pi.single x (1 : K) : ι → K) y
    rw [vecMulVec_apply, hf1 _ _ y.1.2, hf1 _ _ y.2.2]
    rcases x with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩; rcases y with ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    by_cases h1 : p = p' <;> by_cases h2 : q = q' <;> simp [h1, h2, Pi.single_apply, Prod.ext_iff, eq_comm] <;> (intro h; first | exact h2 (congrArg (fun z : ι => z.2.1) h).symm | exact h2 (congrArg (fun z : ι => z.2.1) h) | exact h1 (congrArg (fun z : ι => z.1.1) h).symm | exact h1 (congrArg (fun z : ι => z.1.1) h))
  have hn : (1 : Matrix (m × m) (m × m) K) ∉ Submodule.span K (Set.range g) := by
    let Φ : Matrix (m × m) (m × m) K →ₗ[K] m × m → K := { toFun := fun A => A *ᵥ matrixEntriesVector₂ 1, map_add' := fun A B => by simp [add_mulVec], map_smul' := fun c A => by simp [smul_mulVec_prod_index] }
    intro h
    have hle : Submodule.span K (Set.range g) ≤ LinearMap.ker Φ := Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      show vecMulVec (f x.1) (f x.2) *ᵥ matrixEntriesVector₂ 1 = 0
      rw [vecMulVec_mulVec_eq_dotProduct_smul, hdot, zero_smul])
    have := congrFun (LinearMap.mem_ker.1 (hle h)) (i, i)
    simp [Φ, matrixEntriesVector₂] at this
  let G : Option ι → Matrix (m × m) (m × m) K := fun o => o.elim 1 g
  have hG : LinearIndependent K G := by rw [linearIndependent_option]; exact ⟨hg, hn⟩
  have hle : Submodule.span K (Set.range G) ≤ V := Submodule.span_le.2 (by
    rintro _ ⟨(_ | x), rfl⟩
    exacts [hone, fV _ _])
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hG] at this
  show (Fintype.card m ^ 2 - 1) ^ 2 + 1 ≤ Module.finrank K V
  refine le_trans (le_of_eq ?_) this
  simp [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_subtype_compl, sq]
end ProPGrothendieck.BigImage₂
