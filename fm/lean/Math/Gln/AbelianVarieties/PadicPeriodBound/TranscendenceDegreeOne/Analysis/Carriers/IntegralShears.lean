import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SpanOfShears

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ν : ExponentialSizeIndexSets c.b} {j : ℕ} {R R' : Type} [CommRing R] [CommRing R']
section
variable {L : ℕ → ℕ → Prop} {a a' b : LevelMatrix₂ c j R} {x : Finset ℕ} {I : ℕ} {X Y : Set (c.LevelRowIndex j)}
variable (c j R) in
def er (L : ℕ → ℕ → Prop) : LevelMatrix₂ c j R := fun r r' => if r.1 = r'.1 ∧ L r.2 r'.2 then 1 else 0
theorem rel_of_entry_ne_zero {r r'} (h : er c j R L r r' ≠ 0) : L r.2 r'.2 := by_contra fun z => h (if_neg fun w => z w.2)
def RelationUniquenessCondition (L : ℕ → ℕ → Prop) : Prop := ∀ i i' i'', L i i'' → L i' i'' → i = i'
theorem mul_relationMatrix_apply (u : RelationUniquenessCondition L) (r) {r' : c.LevelRowIndex j} {s : Fin (c.J j)} (h : L s r'.2) : (b * er c j R L) r r' = b r (r'.1, s) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (r'.1, s) (fun y _ m => ?_) (by simp), er, if_pos ⟨rfl, h⟩, mul_one]
  rw [er, if_neg fun w => m (Prod.ext w.1 (Fin.ext (u _ _ _ w.2 h))), mul_zero]
theorem mul_er₀ (r) {r' : c.LevelRowIndex j} (h : ¬∃ s : Fin (c.J j), L s r'.2) : (b * er c j R L) r r' = 0 :=
  by_contra fun z => let ⟨s, _, q⟩ := ne_mul z; h ⟨s.2, rel_of_entry_ne_zero q⟩
def IsBlockMatrix (a : LevelMatrix₂ c j R) : Prop := ∀ L, Commute a (er c j R L)
theorem block_tensor_matrix {C : Type} (t : Mx g R) (u : R) : IsBlockMatrix (c := c) (j := j) (tens (C := C) t u).a := fun L => by
  obtain ⟨a, e⟩ : ∃ a : Matrix (LetterRow g δ) (LetterRow g δ) R, (tens (C := C) (J := c.J j) t u).a = a ⊗ₖ 1 :=
    ⟨.of fun r r' => (tens (C := C) (J := c.J j) t u).a (r, 0) (r', 0), by
      ext r r'; rw [kroneckerMap_apply]; by_cases h : r.2 = r'.2
      · rw [h, one_apply_eq, mul_one]; exact if_congr (and_congr_left' (iff_of_true h rfl)) rfl rfl
      · rw [one_apply_ne h, mul_zero]; exact if_neg fun z => h z.1⟩
  have : er c j R L = (1 : Matrix (LetterRow g δ) _ R) ⊗ₖ Matrix.of fun i i' : Fin (c.J j) => if L i i' then (1 : R) else 0 := by
    ext r r'; simp [er, one_apply, ite_and]; split_ifs <;> rfl
  rw [e, this, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
theorem IsBlockMatrix.inv (h : IsBlockMatrix a) (e : a * a' = 1) : IsBlockMatrix a' := fun L => (Commute.units_inv_left (u := ⟨a, a', e, mul_eq_one_comm.1 e⟩) (h L) :)
abbrev Dg' (x : Finset ℕ) (i i' : ℕ) : Prop := i ∈ x ∧ i' = i
abbrev CopyShiftRelation (x : Finset ℕ) (I i i' : ℕ) : Prop := i ∈ x ∧ i' = i + I
variable (c) in
abbrev CopyIndexSet (Z : Set ℕ) (j : ℕ) : Set (c.LevelRowIndex j) := {r | (r.2 : ℕ) ∈ Z}
theorem diagonal_projection_mul_apply (r r') : (er c j R (Dg' x) * b) r r' = if (r.2 : ℕ) ∈ x then b r r' else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r (fun y _ m => ?_) (by simp), er]
  · by_cases m : (r.2 : ℕ) ∈ x <;> simp [Dg', m]
  · rw [er, if_neg fun w => m (Prod.ext w.1.symm (Fin.ext w.2.2)), zero_mul]
theorem pattern_compl_univ_iff : Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) Set.univ b ↔ IsUnit b ∧ er c j R (Dg' x) * (b - 1) = 0 := and_congr_right fun _ =>
  ⟨fun h => by ext r r'; rw [diagonal_projection_mul_apply]; split_ifs with m; exacts [by_contra fun z => (h _ _ z).1 m, rfl],
    fun h r r' z => ⟨fun m => z (by simpa only [diagonal_projection_mul_apply, Matrix.zero_apply, if_pos (Finset.mem_coe.1 m)] using congrFun₂ h r r'), trivial⟩⟩
theorem pattern_compl_univ_conj (h : IsBlockMatrix a) (e : a * a' = 1) (p : Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) Set.univ b) : Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) Set.univ (a' * b * a) :=
  have e' := mul_eq_one_comm.1 e
  pattern_compl_univ_iff.2 ⟨((IsUnit.of_mul_eq_one _ e').mul p.1).mul (.of_mul_eq_one _ e), by
    rw [show a' * b * a - 1 = a' * (b - 1) * a by rw [mul_sub, sub_mul, mul_one, e'], ← mul_assoc, ← mul_assoc, ← (h.inv e _).eq, mul_assoc a', (pattern_compl_univ_iff.1 p).2, mul_zero, zero_mul]⟩
theorem relationMatrix_mul_self_eq_zero (h : ∀ i i' i'', L i i' → ¬L i' i'') : er c j R L * er c j R L = 0 := by
  ext r r'; exact by_contra fun z => let ⟨_, p, q⟩ := ne_mul z; h _ _ _ (rel_of_entry_ne_zero p) (rel_of_entry_ne_zero q)
theorem lu₁ : RelationUniquenessCondition (CopyShiftRelation x I) := fun _ _ _ p q => by have := p.2; have := q.2; omega
theorem lu₂ : RelationUniquenessCondition (flip (CopyShiftRelation x I)) := fun _ _ _ p q => p.2.trans q.2.symm
theorem relationMatrix_mul_four_shears_sub_one_eq_zero (lt : ∀ i ∈ x, i < I) (J2 : 2 * I ≤ c.J j) (h : IsBlockMatrix a) (u : a * a' = 1) {e e' : LevelMatrix₂ c j R} (p : e = er c j R (CopyShiftRelation x I)) (p' : e' = er c j R (flip (CopyShiftRelation x I))) :
    er c j R (Dg' x) * ((1 + a' * e) * (1 + -a * e') * (1 + 1 * e') * (1 + -1 * e) * a - 1) = 0 := by
  have q : e * e' = er c j R (Dg' x) := by
    ext r r'; rw [p']; by_cases m : (r'.2 : ℕ) ∈ x
    · rw [mul_relationMatrix_apply lu₂ r (s := ⟨r'.2 + I, by have := lt _ m; omega⟩) ⟨m, rfl⟩, p]; simp [er, CopyShiftRelation, Dg']
    · rw [mul_er₀ r fun ⟨_, z⟩ => m z.1, er, if_neg]
      exact fun z => m (z.2.2 ▸ z.2.1)
  refine q ▸ four (mul_eq_one_comm.1 u) (p ▸ h.inv u _) (p' ▸ h.inv u _) (p ▸ relationMatrix_mul_self_eq_zero fun _ _ _ s t => ?_) (p' ▸ relationMatrix_mul_self_eq_zero fun _ _ _ s t => ?_) ?_ (p ▸ h _) (p' ▸ h _)
  · have := lt _ t.1; have := s.2; omega
  · have := lt _ s.1; have := t.2; omega
  · ext r r'; rw [q, diagonal_projection_mul_apply]; split_ifs with m; exacts [rfl, by_contra fun z => m (rel_of_entry_ne_zero (p ▸ Ne.symm z)).1]
theorem Pat.map (p : Pat X Y b) (f : R →+* R') : Pat X Y (b.map f) := ⟨p.1.map f.mapMatrix, fun r r' z => p.2 r r' fun w => z (by
  have := congrArg f w; simpa [one_apply, apply_ite f] using this)⟩
theorem Pat.id {C : Type} (p : Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) Y b) (lt : ∀ i ∈ x, i < c.J j) : Id' x (.lin b : Aff (c.LevelRowIndex j) C R) := fun r i m => ⟨funext fun r' => by
  have : (b - 1) (r, Fin.ofNat _ i) r' = 0 := by_contra fun z => (p.2 _ _ z).1 (by simpa [Nat.mod_eq_of_lt (lt i m)] using m)
  exact (sub_eq_zero.1 this).trans (by simp [one_apply, Pi.single_apply, eq_comm]), rfl⟩
end
variable {X Y : ∀ j, Set (c.LevelRowIndex j)}
theorem J_lt (x : Finset ℕ) : ∀ᶠ j in c.UU, ∀ i ∈ x, i < c.J j := (eventually_all_finset x).2 fun i _ => c.J_top.eventually_gt_atTop i
theorem op_linear_action_of_on (Mo : More v) {x w} (o : DependsOnlyOnCopies v x w) {t : ∀ j, LevelMatrix₂ c j K} (p : ∀ j, Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) (Y j) (t j)) :
    c.S.op (ι := P v) (κ := P v) (fun j => tq v j (.lin (t j))) w = w := by
  obtain ⟨O, f, e⟩ := Mo.one
  have u := fun j => (p j).1.map (Aff.lin (C := c.Co j))
  have q : ∀ j, Aff.map (f j).toRingHom (.lin (t j) : c.LevelAffineMap j K) = .lin ((t j).map (f j).toRingHom) := fun j => Aff.ext rfl (Matrix.map_zero _ (map_zero _))
  exact (operator_laws.cp_iso _).1.injective ((e (fun j => .lin (t j)) w (.of_forall u)).2.symm.trans (o.2 O (fun j => Aff.map (f j).toRingHom (.lin (t j)))
    (Mo.unit O _ (.of_forall fun j => (u j).map _)) ((J_lt x).mono fun j a => q j ▸ ((p j).map _).id a)))
theorem fixed_by_shears_of_on (Mo : More v) {x w} (o : DependsOnlyOnCopies v x w) : Fxd (ν := ν) (CopyIndexSet c (x : Set ℕ)ᶜ) Y (c.S.cp 1 (ind c.S w)) := fun h t p => by
  have a := op_ind (fun j => .lin (h j)) (quasiInvertible_of_isUnit (ι := P v) (θ := fun j => tq v j (.lin (t j))) (.of_forall fun j => isUnit_affineActionMatrix ((p j).2.1.map _))) w
  rw [o.1 (fun j => PeriodBoundGradedLattices.unitOrOne₂ (.lin (h j))) ((J_lt x).mono fun j a => by rw [coe_toUnit_of_isUnit ((p j).1.1.map _)]; exact (p j).1.id a), op_linear_action_of_on Mo o fun j => (p j).2] at a
  exact (operator_on_copy_one (quasiInvertible_of_isUnit (ι := FrameProductIndex v) (θ := fun j => pq v (h j) (t j)) (.of_forall fun j => isUnit_shear_matrix_of_isUnit _ (p j).2.1)) _).trans (congrArg _ a)
theorem shearSpanCondition_copies (y) : ShearSpanCondition (ν := ν) (v := v) (c.S.cp 1 y) fun _ => ∅ := fun u p =>
  (operator_laws.copies_operator_compat 1 1 _ u q1 (quasiInvertible_of_isUnit (.of_forall fun j => (p j).1)) (.of_forall fun _ _ _ _ => rfl) y).trans (by rw [operator_laws.op_one])
theorem cm_val {e : BoxSides c.b c.V} {Ψ : c.cov.CoverModuleFamily ν} {y : CarrierSpace v e} {x} (h : c.bk.Val Ψ y x) : ShearSpanCondition x fun j => Set.range (Ψ.ψ j) := fun u p => by
  have := (mapsIntoStatement_holds _ _ _ c.S).eq _ _ _ 1 _ (c.bk.hom Ψ Ψ y x x h h) (.of_forall fun j => ⟨rfl, u j, fun f => ((p j).2 _ ⟨f, rfl⟩).eq, rfl⟩)
    (operator_laws.quasiIso_kronecker _ _ q1 (quasiInvertible_of_isUnit (.of_forall fun j => (p j).1))) le_rfl
  rwa [operator_laws.rename_one₂ 1 (.of_forall fun _ => rfl)] at this
abbrev Sgx (g δ I : ℕ) := (LetterRow g δ × Fin I) × LetterRow g δ × Fin I
def em' {I : ℕ} (a : Sgx g δ I → R) : LevelMatrix₂ c j R := fun r r' => if h : r.2 < I ∧ r'.2 < I then a ((r.1, ⟨_, h.1⟩), r'.1, ⟨_, h.2⟩) else 0
theorem em_map {I : ℕ} (a : Sgx g δ I → R) (f : R →+* R') : (em' (c := c) (j := j) a).map f = em' (f ∘ a) := by ext; simp [em', apply_dite f]
theorem abs_one_add_blockPart_le {a : LevelMatrix₂ c j ℤ} {B : ℤ} (p : 0 ≤ B) (h : ∀ r r', |a r r'| ≤ B) (r r') : |(1 + OffDiagonalBlock₃ (X j) (Y j) a) r r'| ≤ 1 + B :=
  (abs_add_le _ _).trans (add_le_add (by rw [one_apply]; split_ifs <;> simp) (by unfold OffDiagonalBlock₃; split_ifs; exacts [h _ _, p]))
theorem box_dens {I : ℕ} (lt : ∀ r ∈ X j ∪ Y j, (r.2 : ℕ) < I) {t : LevelMatrix₂ c j K} (p : Pat (X j) (Y j) t) : tq v j (.lin t) ∈ Submodule.span K
    {s | ∃ a : Sgx g δ I → ℤ, (∀ s, |a s| ≤ c.wt (Rc.pw v 1) j) ∧ s = tq v j (.lin (1 + OffDiagonalBlock₃ (X j) (Y j) (em' fun s => (a s : K))))} := by
  have := dens (tq v j (.lin (1 + OffDiagonalBlock₃ (X j) (Y j) (em' (MvPolynomial.X : Sgx g δ I → MvPolynomial _ K))))) {a : Sgx g δ I → K | ∀ s, a s ∈ (Finset.range (c.wt (Rc.pw v 1) j + 1)).image (Nat.cast : ℕ → K)}
    (fun w h => MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ _ (fun s => ?_) fun a m => h a m) (RingHom.id K) fun s => (t - 1) (s.1.1, Fin.ofNat _ s.1.2) (s.2.1, Fin.ofNat _ s.2.2)
  · rw [map_linear_action, map_one_add_blockPart, em_map, p.eq fun r a r' b => by
      rw [em', dif_pos ⟨lt r (.inl a), lt r' (.inr b)⟩, Function.comp, MvPolynomial.eval₂Hom_X']; simp only [Fin.ofNat_val_eq_self]] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨a, m, rfl⟩
    choose z z₁ z₂ using fun s => Finset.mem_image.1 (m s)
    refine ⟨fun s => z s, fun s => (Nat.abs_cast _).trans_le (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (z₁ s)))), ?_⟩
    rw [map_linear_action, map_linear_action, map_one_add_blockPart, map_one_add_blockPart, em_map, em_map]; congr 5; ext s; simp [z₂]
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    refine (MvPolynomial.degreeOf_le_totalDegree _ _).trans (MvPolynomial.totalDegree_finsetSum_le fun y _ => (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_linear_action_le (fun r r' => ?_) _ _))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [one_apply]; split_ifs <;> simp
    · unfold OffDiagonalBlock₃ em'; split_ifs <;> simp
theorem cast_one' : (1 : LevelMatrix₂ c j ℤ).map (Int.castRingHom R) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem fixed_of_mem_span_bounded_int {ι : ExponentialSizeIndexSets c.b} {x : c.S.X (ι.mul ν)} {σ : Type} [Fintype σ] (u : ∀ j, (σ → ℤ) → Matrix (ι.ι j) (ι.ι j) K) (u₀ : ∀ j, u j 0 = 1) (u₁ : ∀ j a b, u j (a + b) = u j a * u j b)
    {N : ℕ → ℕ} (h : ∀ a : ℕ → σ → ℤ, (∀ j s, |a j s| ≤ (N j * c.τ j : ℕ)) → o₁ c.S ν (fun j => u j (a j)) x = x) {t : MatrixSequence ι ι} (q : c.S.AsymptoticMatrixCondition t)
    (m : ∀ j, t j ∈ Submodule.span K {s | ∃ a : σ → ℤ, (∀ s, |a s| ≤ N j) ∧ s = u j a}) : o₁ c.S ν t x = x := by
  have In := mapsIntoStatement_holds _ _ _ c.S
  let U : ∀ j, Multiplicative (σ → ℤ) →* Matrix ((ι.mul ν).ι j) ((ι.mul ν).ι j) K := fun j =>
    { toFun := fun a => u j a.toAdd ⊗ₖ 1
      map_one' := by rw [toAdd_one, u₀, one_kronecker_one]
      map_mul' := fun a a' => by rw [toAdd_mul, u₁, ← mul_kronecker_mul, one_mul] }
  have i := into_self_of_fixed_by_units (S := c.S) (x := x) (n := fun j => N j * c.τ j) (n' := N) (fun j => (1 : _ →* GG Name).prod (U j).toHomUnits)
    (squeeze_zero' (.of_forall fun j => by positivity) (c.τ_pos.mono fun j a => ?_) (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp c.τ_top)))
    fun a m => (congrArg _ (operator_laws.rename_one₂ _ (.of_forall fun _ => rfl) x)).trans (h a m)
  · refine (congrArg _ (operator_laws.rename_one₂ 1 (.of_forall fun _ => rfl) x).symm).trans
      (In.eq _ _ _ 1 _ (In.mono _ _ _ _ i (.of_forall fun _ => le_rfl)) (.of_forall fun j => ?_) (qk q ν) le_rfl)
    refine Submodule.mem_span.2 fun W hW => Submodule.span_induction (p := fun s _ => s ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) K) ∈ W) ?_ ?_
      (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (m j)
    · rintro _ ⟨a, m, rfl⟩; exact hW ⟨a, m, rfl⟩
    · rw [zero_kronecker]; exact W.zero_mem
    · rw [add_kronecker]; exact W.add_mem a b
    · rw [smul_kronecker]; exact W.smul_mem _ a
  · have : (0 : ℝ) < c.τ j := Nat.cast_pos.2 a
    simp only [Function.comp]
    rw [div_le_iff₀ (by positivity), le_inv_mul_iff₀ this]; push_cast; linarith
theorem o₁_mul {ι : ExponentialSizeIndexSets c.b} {x : c.S.X (ι.mul ν)} {a b t : MatrixSequence ι ι} (p : ∀ j, IsUnit (a j) ∧ IsUnit (b j) ∧ t j = a j * b j) (h : o₁ c.S ν a x = x) (h' : o₁ c.S ν b x = x) :
    o₁ c.S ν t x = x := by
  have := operator_laws.op_mul _ _ (qk (quasiInvertible_of_isUnit (.of_forall fun j => (p j).1)) ν) (qk (quasiInvertible_of_isUnit (.of_forall fun j => (p j).2.1)) ν) x
  simp only [← mul_kronecker_mul, mul_one, ← (p _).2.2] at this
  exact this.trans ((congrArg _ h').trans h)
theorem one_le' (r r' : c.LevelRowIndex j) : |(1 : LevelMatrix₂ c j ℤ) r r'| ≤ l ^ (2 * c.ν j) := by
  rw [one_apply]; split_ifs; exacts [by exact_mod_cast Nat.one_le_pow _ _ c.std.1.pos, by simp]
variable {x : c.S.X ((FrameProductIndex v).mul ν)} (d : ∀ j, Disjoint (X j) (Y j)) (f : ∀ h : c.IntegralMapPair, IntegralMapPairCondition h → (∀ j t, Pat (X j) (Y j) (h t j)) → o₁ c.S ν (both v K h) x = x)
include d f
theorem fixed_by_bounded_integral_shear (t₀ : Bool) (a : ∀ j, LevelMatrix₂ c j ℤ) {B : ℕ → ℕ} (p : ∀ j r r', |a j r r'| ≤ B j) (b : ∀ᶠ j in c.UU, 1 + B j ≤ l ^ (2 * c.ν j)) :
    o₁ c.S (ι := FrameProductIndex v) (κ := FrameProductIndex v) ν (fun j => pq v ((if true = t₀ then 1 + OffDiagonalBlock₃ (X j) (Y j) (a j) else 1).map (Int.castRingHom _))
      ((if false = t₀ then 1 + OffDiagonalBlock₃ (X j) (Y j) (a j) else 1).map (Int.castRingHom _))) x = x :=
  f (fun t j => if t = t₀ then 1 + OffDiagonalBlock₃ (X j) (Y j) (a j) else 1) (b.mono fun j b t => by
    dsimp only; split_ifs
    exacts [⟨isUnit_one_add_blockPart_of_disjoint (d j), fun r r' => (abs_one_add_blockPart_le (Nat.cast_nonneg _) (p j) r r').trans (by exact_mod_cast b)⟩, ⟨isUnit_one, one_le'⟩])
    fun j t => by split_ifs; exacts [pattern_one_add_blockPart (isUnit_one_add_blockPart_of_disjoint (d j)), .one]
theorem fixed_by_modular_pattern_shear {h : ∀ j, LevelMatrix₂ c j (c.Zn j)} (p : ∀ j, Pat (X j) (Y j) (h j)) : o₁ c.S (ι := FrameProductIndex v) (κ := FrameProductIndex v) ν (fun j => pq v (h j) 1) x = x := by
  refine (congrArg (o₁ c.S (ι := FrameProductIndex v) (κ := FrameProductIndex v) ν · x) (funext fun j => ?_)).trans (fixed_by_bounded_integral_shear d f true (fun j => (h j - 1).map fun z => (z.val : ℤ))
    (B := fun j => l ^ c.ν j - 1) (fun j r r' => (Nat.abs_cast _).trans_le (Nat.cast_le.2 (Nat.le_sub_one_of_lt (ZMod.val_lt _)))) (.of_forall fun j => ?_))
  · rw [if_pos rfl, if_neg Bool.false_ne_true, map_one_add_blockPart, (p j).eq fun r _ r' _ => by simp, cast_one']
  · have := Nat.one_le_pow (c.ν j) _ c.std.1.pos
    have := Nat.pow_le_pow_right c.std.1.pos (by omega : c.ν j ≤ 2 * c.ν j)
    omega
theorem fixed_by_shears_of_integral_shears {I : ℕ} (lt : ∀ j, ∀ r ∈ X j ∪ Y j, (r.2 : ℕ) < I) (b : ∀ᶠ j in c.UU, 1 + c.wt (Rc.pw v 1) j * c.τ j ≤ l ^ (2 * c.ν j)) : Fxd X Y x := fun h t p => by
  refine o₁_mul (ι := FrameProductIndex v) (b := fun j => pq v 1 (t j)) (fun j => ⟨isUnit_shear_matrix_of_isUnit _ isUnit_one, isUnit_shear_matrix_of_isUnit _ (p j).2.1, by
    rw [← representation_mul_rev isUnit_one (p j).1.1, one_mul, mul_one]⟩) (fixed_by_modular_pattern_shear d f fun j => (p j).1) ?_
  refine fixed_of_mem_span_bounded_int (ι := FrameProductIndex v) (σ := Sgx g δ I) (N := c.wt (Rc.pw v 1)) (fun j a => pq v 1 (1 + OffDiagonalBlock₃ (X j) (Y j) (em' fun s => (a s : K)))) (fun j => ?_) (fun j a a' => ?_)
    (fun a m => ?_) (quasiInvertible_of_isUnit (.of_forall fun j => isUnit_shear_matrix_of_isUnit _ (p j).2.1)) fun j => ?_
  · rw [show em' _ = 0 by ext; simp [em'], one_add_block_zero, pq_one]
  · rw [← representation_mul_rev isUnit_one isUnit_one, one_add_block_mul_one_add_block (d j), one_mul]
    refine congrArg (fun z => pq v 1 (1 + OffDiagonalBlock₃ (X j) (Y j) z)) (Matrix.ext fun r r' => ?_)
    simp only [em', Matrix.add_apply]; split_ifs <;> simp [add_comm]
  · refine (congrArg (o₁ c.S (ι := FrameProductIndex v) (κ := FrameProductIndex v) ν · x) (funext fun j => ?_)).trans (fixed_by_bounded_integral_shear d f false (fun j => em' (a j)) (fun j r r' => ?_) b)
    · rw [if_pos rfl, if_neg Bool.false_ne_true.symm, map_one_add_blockPart, em_map, cast_one']; rfl
    · unfold em'; split_ifs; exacts [m j _, Nat.cast_nonneg _]
  · refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (kroneckerBilinear (R := K) (c.pm K (.lin 1))) (box_dens (v := v) (lt j) (p j).2))
    rintro _ ⟨_, ⟨a, m, rfl⟩, rfl⟩
    exact ⟨a, m, rfl⟩

end TranscendenceDegreeOne.E.Ca
