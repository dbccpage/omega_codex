import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.Convex

open Gaussian Discrete Discrete.PartitionProfile Products Matrix ValuedModule
open Fintype (card)
open scoped NNReal Kronecker

noncomputable section

namespace ExactProducts

variable {O ε n κ ρ' κ' : Type} [CommRing O] [Fintype ε] [Fintype n] [Fintype κ] [Fintype ρ']
  [Fintype κ'] {f : LabelledMatrixFun O (PartitionProfile × ℝ)} {k : Matrix ε κ O}
  {out : Matrix n κ O}

omit [Fintype ε] [Fintype n] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem twistRows_eq' [DecidableEq κ'] (k : Matrix ε κ O) (out : Matrix n κ O)
    (N : Matrix ρ' κ' O) :
    twistRows k out N = fromRows (k ⊗ₖ (1 : Matrix κ' κ' O)) (out ⊗ₖ N) := by
  rw [twistRows]
  congr!

private theorem onto_one [DecidableEq κ] : (1 : Matrix κ κ O).mulVec.Surjective :=
  fun y => ⟨y, one_mulVec y⟩

open Label in
private theorem apply_mul_le (hf : IsConvexDegree f) {v : Matrix ρ' κ O} (θ : Matrix κ κ' O)
    {v' : Matrix ρ' κ' O} (eq : v * θ = v') {a a'} (hθ : θ.RespectsLabels a' a)
    (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) : f v' a' ≤ f v a := by
  classical
  subst eq
  simpa using hf.mul_mul_le 1 θ hθ rfl hv (by simpa using hv')

open Label in
private theorem apply_fromRows_isEmpty [IsEmpty ε] (hf : IsConvexDegree f) (z : Matrix ε κ O)
    {v : Matrix ρ' κ O} (hv : v.mulVec.Surjective) (a) : f (fromRows z v) a = f v a := by
  refine hf.eq_of_ker a (fun y => ?_) hv (fun x => ?_) (by simp)
  · obtain ⟨x, hx⟩ := hv (y ∘ Sum.inr)
    exact ⟨x, by simp [funext_iff, hx]⟩
  · simp [funext_iff]

private theorem onto_pair {k : Matrix ε κ O} {out : Matrix n κ O}
    (h : (fromRows k out).mulVec.Surjective) (e y) : ∃ x, k *ᵥ x = e ∧ out *ᵥ x = y := by
  obtain ⟨x, hx⟩ := h (Sum.elim e y)
  rw [fromRows_mulVec] at hx
  exact ⟨x, funext fun i => congrFun hx (.inl i), funext fun i => congrFun hx (.inr i)⟩

open Label in
theorem apply_twistRows_snd (hf : IsConvexDegree f) (h : (fromRows k out).mulVec.Surjective)
    {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective) (q : κ' → PartitionProfile × ℝ) :
    f (twistRows k out N) (fun c => q c.2) = card ε * ∑ i, (q i).2 + card n * f N q := by
  classical
  have hT := surjective_twistRows h hN
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 h
  obtain ⟨u, u', rfl⟩ : ∃ u₁ u₂, fromCols u₁ u₂ = u := ⟨_, _, fromCols_toCols u⟩
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at hu
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hu
  have hK : ((1 : Matrix n n O) ⊗ₖ N).mulVec.Surjective := surjective_kronecker onto_one hN
  have hD : (fromBlocks (1 : Matrix (ε × κ') (ε × κ') O) 0 0
      ((1 : Matrix n n O) ⊗ₖ N)).mulVec.Surjective :=
    mulVec_surjective_fromBlocks_zero₂₁ onto_one hK
  have resp {α β : Type} (t : Matrix α β O) (c : α × κ') (d : β × κ')
      (ne : (t ⊗ₖ (1 : Matrix κ' κ' O)) c d ≠ 0) : q d.2 ≤ q c.2 := by
    by_cases eq : c.2 = d.2
    · rw [eq]
    · exact absurd (by simp [kroneckerMap_apply, Matrix.one_apply_ne eq]) ne
  calc _ = f (fromBlocks (1 : Matrix (ε × κ') (ε × κ') O) 0 0 ((1 : Matrix n n O) ⊗ₖ N))
        (Sum.elim (fun c => q c.2) fun c => q c.2) := by
        apply le_antisymm
        · refine apply_mul_le hf
            (fromRows (k ⊗ₖ (1 : Matrix κ' κ' O)) (out ⊗ₖ (1 : Matrix κ' κ' O))) ?_ ?_ hD hT
          · simp [twistRows_eq', fromBlocks_mul_fromRows, ← mul_kronecker_mul]
          · rintro (c | c) d ne
            · exact resp k c d ne
            · exact resp out c d ne
        · refine apply_mul_le hf
            (fromCols (u ⊗ₖ (1 : Matrix κ' κ' O)) (u' ⊗ₖ (1 : Matrix κ' κ' O))) ?_ ?_ hT hD
          · rw [twistRows_eq', fromRows_mul_fromCols]
            simp [← mul_kronecker_mul, h₁, h₂, h₃, h₄]
          · rintro c (d | d) ne
            · exact resp u c d ne
            · exact resp u' c d ne
    _ = _ := by
        rw [hf.fromBlocks_eq _ _ onto_one hK, hf.one, vol_one_kronecker hf.toIsLogVolume hN]
        simp [Fintype.sum_prod_type]

open Label in
theorem apply_twistRows_add_le [DecidableEq κ] [DecidableEq κ'] (hf : IsConvexDegree f)
    (h : (fromRows k out).mulVec.Surjective) (eq : card ε + card n = card κ)
    {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective) (a) :
    f (k ⊗ₖ N) a + f (twistRows k out N) a ≤
      f (k ⊗ₖ (1 : Matrix κ' κ' O)) a + f ((1 : Matrix κ κ O) ⊗ₖ N) a := by
  classical
  have hT := surjective_twistRows h hN
  rw [twistRows_eq'] at hT ⊢
  have hK : ((1 : Matrix κ κ O) ⊗ₖ N).mulVec.Surjective := surjective_kronecker onto_one hN
  have factor : twistRows k out (1 : Matrix ρ' ρ' O) * ((1 : Matrix κ κ O) ⊗ₖ N) =
      fromRows (k ⊗ₖ N) (out ⊗ₖ N) := by
    simp [twistRows_eq', fromRows_mul, ← mul_kronecker_mul]
  have hR : (fromRows (k ⊗ₖ N) (out ⊗ₖ N)).mulVec.Surjective := by
    rw [← factor]
    simpa only [Function.comp_def, mulVec_mulVec] using (surjective_twistRows h onto_one).comp hK
  have le : f (fromRows (k ⊗ₖ N) (out ⊗ₖ N)) a ≤ f ((1 : Matrix κ κ O) ⊗ₖ N) a := by
    have := hf.mul_mul_le (twistRows k out (1 : Matrix ρ' ρ' O)) 1 (a := a) (a' := a) .one
      (by simp [← eq, add_mul]) hK (by rwa [Matrix.mul_one, factor])
    rwa [Matrix.mul_one, factor] at this
  let w : PositivePrimitiveFormula O (PartitionProfile × ℝ) (n × ρ') :=
    { Var := κ × κ', Eqn := ε × κ', label := a, eqn := k ⊗ₖ (1 : Matrix κ' κ' O), out := out ⊗ₖ N
      onto := onto_pair hT }
  let w' : PositivePrimitiveFormula O (PartitionProfile × ℝ) (n × ρ') :=
    { Var := κ × κ', Eqn := ε × ρ', label := a, eqn := k ⊗ₖ N, out := out ⊗ₖ N
      onto := onto_pair hR }
  have mem : 1 ∈ w.hom w' := by
    refine ⟨(1 : Matrix (κ × κ') (κ × κ') O), .one, fun x hx => ⟨?_, ?_⟩⟩
    · have split : k ⊗ₖ N = ((1 : Matrix ε ε O) ⊗ₖ N) * (k ⊗ₖ (1 : Matrix κ' κ' O)) := by
        simp [← mul_kronecker_mul]
      have hx' : (k ⊗ₖ (1 : Matrix κ' κ' O)) *ᵥ x = 0 := hx
      change (k ⊗ₖ N) *ᵥ (1 : Matrix (κ × κ') (κ × κ') O) *ᵥ x = 0
      rw [one_mulVec, split, ← mulVec_mulVec, hx', mulVec_zero]
    · change (out ⊗ₖ N) *ᵥ (1 : Matrix (κ × κ') (κ × κ') O) *ᵥ x = 1 *ᵥ (out ⊗ₖ N) *ᵥ x
      rw [one_mulVec, one_mulVec]
  have mono : f (fromRows (k ⊗ₖ (1 : Matrix κ' κ' O)) (out ⊗ₖ N)) a -
      f (k ⊗ₖ (1 : Matrix κ' κ' O)) a ≤ f (fromRows (k ⊗ₖ N) (out ⊗ₖ N)) a - f (k ⊗ₖ N) a :=
    hf.degree_le_degree_of_one_mem_hom mem
  linarith

theorem twistDegree_zero [Nonempty n] (hf : IsConvexDegree f)
    (h : (fromRows k out).mulVec.Surjective) {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective) (q) :
    twistDegree f k out 0 N q = f N q := by
  have pos : (card n : ℝ) ≠ 0 := mod_cast Fintype.card_ne_zero
  have rows : f (twistRows k out N) (joinLabels 0 q) =
      card ε * ∑ i, (labelJoin 0 (q i)).2 + card n * f N fun i => labelJoin 0 (q i) :=
    apply_twistRows_snd hf h hN fun i => labelJoin 0 (q i)
  rw [apply_const_labelJoin hf hN] at rows
  simp only [twistDegree, rows, apply_zero hf h, apply_zero hf (surjective_of_fromRows_left h)]
  simp only [labelJoin, Prod.snd_zero, zero_add, mul_zero, add_zero, sub_zero]
  field_simp
  ring

theorem exists_abs_twistDegree_sub_le [Nonempty n] (hf : IsConvexDegree f)
    (h : (fromRows k out).mulVec.Surjective) (p) {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective) :
    ∃ C, ∀ q, |twistDegree f k out p N q - f N q| ≤ C := by
  have hT := surjective_twistRows h hN
  have pos : (0 : ℝ) < card n := mod_cast Fintype.card_pos
  have bound (p p' : κ → PartitionProfile × ℝ) (q : κ' → PartitionProfile × ℝ) :
      f (twistRows k out N) (joinLabels p q) ≤ f (twistRows k out N) (joinLabels p' q) +
        ∑ c : κ × κ', (pairDegree f (p c.1) (p' c.1) - (p' c.1).2) := by
    refine (le_add_sum_pairDegree hf hT _ (joinLabels p' q)).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [joinLabels, pairDegree_labelJoin hf]
    simp [labelJoin]
  obtain ⟨A, hA⟩ : ∃ A, ∀ q, f (twistRows k out N) (joinLabels p q) ≤
    f (twistRows k out N) (joinLabels 0 q) + A := ⟨_, bound p 0⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ q, f (twistRows k out N) (joinLabels 0 q) ≤
    f (twistRows k out N) (joinLabels p q) + B := ⟨_, bound 0 p⟩
  let D : ℝ := (card κ' - card ρ') * f k p + card ρ' * f (fromRows k out) p
  refine ⟨(|A| + |B| + |D|) / card n, fun q => ?_⟩
  have diff : twistDegree f k out p N q - f N q = (f (twistRows k out N) (joinLabels p q) -
      f (twistRows k out N) (joinLabels 0 q) - D) / card n := by
    rw [← twistDegree_zero hf h hN q]
    simp only [twistDegree, apply_zero hf h, apply_zero hf (surjective_of_fromRows_left h), D]
    ring
  rw [diff, abs_div, abs_of_pos pos]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) pos.le
  · linarith [hB q, le_abs_self B, abs_nonneg A, le_abs_self D]
  · linarith [hA q, le_abs_self A, abs_nonneg B, neg_abs_le D]

theorem pairDegree_twistDegree [Nonempty n] (hf : IsConvexDegree f)
    (tail : ∀ g a, pairDegree f (frame g a) 0 ≤ laplace a)
    (h : (fromRows k out).mulVec.Surjective) (p q) :
    pairDegree (twistDegree f k out p) q 0 = pairDegree f q 0 := by
  have hg := isConvexDegree_twistDegree hf tail h p
  obtain ⟨C, hC⟩ := exists_abs_twistDegree_sub_le hf h p
    (1 : Matrix Unit Unit O).bordered_mulVec_surjective
  have near (q) : |pairDegree (twistDegree f k out p) q 0 - pairDegree f q 0| ≤ C := hC _
  exact (pairDegree_le_of_le_add_const hg hf (C := C)
      (fun q => by linarith [(abs_le.1 (near q)).2]) q).antisymm
    (pairDegree_le_of_le_add_const hf hg (C := C) (fun q => by linarith [(abs_le.1 (near q)).1]) q)

theorem twistDegree_add_le [Nonempty ε] [Nonempty n] (hf : IsConvexDegree f)
    (h : (fromRows k out).mulVec.Surjective) (eq : card ε + card n = card κ) (p)
    {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective) (q) :
    card ε * twistDegree f (0 : Matrix Empty κ O) k p N q + card n * twistDegree f k out p N q ≤
      (card ε + card n) * f N q := by
  classical
  have hk := surjective_of_fromRows_left h
  have hε : (card ε : ℝ) ≠ 0 := mod_cast Fintype.card_ne_zero
  have hn : (card n : ℝ) ≠ 0 := mod_cast Fintype.card_ne_zero
  have eq' : (card ε : ℝ) + card n = card κ := mod_cast eq
  have key := apply_twistRows_add_le hf h eq hN (joinLabels p q)
  rw [apply_kronecker_one hf hk, apply_one_kronecker hf hN] at key
  have empty : f (0 : Matrix Empty κ O) p = 0 := open Label in hf.of_isEmpty _ _
  have rows : f (twistRows (0 : Matrix Empty κ O) k N) (joinLabels p q) =
      f (k ⊗ₖ N) (joinLabels p q) := by
    rw [twistRows_eq']
    exact apply_fromRows_isEmpty hf _ (surjective_kronecker hk hN) _
  simp only [twistDegree]
  rw [mul_div_cancel₀ _ hε, mul_div_cancel₀ _ hn, empty, rows, apply_fromRows_isEmpty hf _ hk,
    apply_of_card_eq hf h (by simpa using eq), eq']
  simp only [Fintype.card_empty, Nat.cast_zero]
  linarith

end ExactProducts
