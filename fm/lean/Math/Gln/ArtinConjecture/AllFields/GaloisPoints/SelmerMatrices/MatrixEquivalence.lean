import Mathlib
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open Matrix Module
variable {k V W n : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Fintype n] [DecidableEq n]

theorem exists_of_ann [FiniteDimensional k V] (B : V →ₗ[k] W →ₗ[k] k) (L : Submodule k V) (x : V)
    (h : ∀ c, (∀ z ∈ L, B z c = 0) → B x c = 0) : ∃ z ∈ L, B z = B x := by
  show B x ∈ L.map B
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := L.map B), Submodule.mem_dualAnnihilator]
  exact fun c hc => h c fun z hz => (Submodule.mem_dualCoannihilator _).1 hc _ ⟨z, hz, rfl⟩

variable (B B' : Matrix n n k)
def matrixNullity : ℕ := finrank k (LinearMap.ker B.mulVecLin)
abbrev dbl : Matrix (n ⊕ n) (n ⊕ n) k := fromBlocks B B' 0 B
def lifted : Submodule k (n → k) := (LinearMap.ker (dbl B B').mulVecLin).map (LinearMap.funLeft k k Sum.inr)

theorem elim_zero {x y : n → k} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by simp [funext_iff]
theorem dbl_ker (x) : dbl B B' *ᵥ x = 0 ↔ B *ᵥ (x ∘ .inl) + B' *ᵥ (x ∘ .inr) = 0 ∧ B *ᵥ (x ∘ .inr) = 0 := by
  simp [fromBlocks_mulVec, elim_zero]
theorem mem_lifted {x} : x ∈ lifted B B' ↔ ∃ y, B *ᵥ y + B' *ᵥ x = 0 ∧ B *ᵥ x = 0 :=
  ⟨by rintro ⟨z, h, rfl⟩; exact ⟨_, (dbl_ker ..).1 h⟩, fun ⟨y, h⟩ => ⟨Sum.elim y x, (dbl_ker ..).2 h, rfl⟩⟩

theorem nullity_eq_card_sub_rank : matrixNullity B = Fintype.card n - B.rank := by
  have := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at this; unfold matrixNullity Matrix.rank; omega
theorem nullity_transpose : matrixNullity Bᵀ = matrixNullity B := by rw [nullity_eq_card_sub_rank, nullity_eq_card_sub_rank, rank_transpose]
theorem nullity_dbl_transpose : matrixNullity (dbl Bᵀ B'ᵀ) = matrixNullity (dbl B B') := by
  rw [← nullity_transpose, nullity_eq_card_sub_rank, nullity_eq_card_sub_rank, ← rank_submatrix (dbl B B') (.sumComm n n) (.sumComm n n)]
  congr 2; ext (i | i) (j | j) <;> rfl

theorem finrank_split [FiniteDimensional k V] (f : V →ₗ[k] W) (P : Submodule k V) :
    finrank k P = finrank k ↥(P ⊓ LinearMap.ker f) + finrank k (P.map f) := by
  rw [← (f.comp P.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, P.range_subtype, add_comm, LinearMap.ker_comp,
    ← P.finrank_map_subtype_eq, Submodule.map_comap_subtype]

theorem nullity_dbl_eq_add_finrank : matrixNullity (dbl B B') = matrixNullity B + finrank k (lifted B B') := by
  rw [matrixNullity, finrank_split (LinearMap.funLeft k k Sum.inr)]
  refine congrArg (· + _) (LinearEquiv.ofBijective ((LinearMap.funLeft k k Sum.inl).restrict fun x h => ?_) ⟨fun x y e => ?_, fun x => ?_⟩).finrank_eq
  · have := ((dbl_ker ..).1 h.1).1
    rwa [show x ∘ .inr = 0 from h.2, mulVec_zero, add_zero] at this
  · exact Subtype.ext (funext (Sum.rec (congrFun (congrArg Subtype.val e)) (congrFun (Eq.trans x.2.2 (Eq.symm y.2.2)))))
  · exact ⟨⟨Sum.elim x 0, (dbl_ker ..).2 (by simp [show B *ᵥ x.1 = 0 from x.2]), rfl⟩, rfl⟩

theorem nullity_dbl_eq_two_mul (h : ∀ x y, B *ᵥ x = 0 → y ᵥ* B = 0 → y ⬝ᵥ B' *ᵥ x = 0) : matrixNullity (dbl B B') = 2 * matrixNullity B := by
  suffices lifted B B' = LinearMap.ker B.mulVecLin by rw [nullity_dbl_eq_add_finrank, this, two_mul]; rfl
  ext x
  refine (mem_lifted ..).trans ⟨fun ⟨_, h⟩ => h.2, fun hx => ?_⟩
  obtain ⟨_, ⟨y, rfl⟩, e⟩ := exists_of_ann (dotProductEquiv k n).toLinearMap (LinearMap.range B.mulVecLin) (B' *ᵥ x) fun y hy =>
    (dotProduct_comm ..).trans (h x y hx (dotProduct_eq_zero _ fun z => by rw [← dotProduct_mulVec, dotProduct_comm]; exact hy _ ⟨z, rfl⟩))
  exact ⟨-y, by simp [← (dotProductEquiv k n).injective e, mulVec_neg], hx⟩

theorem finrank_le_mul (P Q : Submodule k (n → k)) (X : Submodule k V) (f : V →ₗ[k] Matrix n n k) (inj : ∀ x ∈ X, f x = 0 → x = 0)
    (h : ∀ x ∈ X, ∀ i, (f x)ᵀ i ∈ P ∧ f x i ∈ Q) : finrank k X ≤ finrank k P * finrank k Q := by
  have K (P : Submodule k (n → k)) : ∃ L : Matrix (Fin (finrank k P)) n k, ∀ x ∈ P, L *ᵥ x = 0 → x = 0 := by
    obtain ⟨g, hg⟩ := (finBasis k P).equivFun.toLinearMap.exists_extend
    refine ⟨LinearMap.toMatrix' g, fun x hx e => ?_⟩
    rw [LinearMap.toMatrix'_mulVec] at e
    exact congrArg Subtype.val ((finBasis k P).equivFun.map_eq_zero_iff.1 ((LinearMap.congr_fun hg ⟨x, hx⟩).symm.trans e))
  obtain ⟨L, hL⟩ := K Q
  have m (x : X) (y) : f x *ᵥ y ∈ P := by
    rw [← vecMul_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => P.smul_mem _ (h x x.2 i).1
  let g : X →ₗ[k] Fin (finrank k Q) → P := ⟨⟨fun x j => ⟨_, m x (L j)⟩, fun _ _ => by ext; simp [add_mulVec]⟩,
    fun _ _ => by ext; simp [smul_mulVec]⟩
  refine (LinearMap.finrank_le_finrank_of_injective (f := g) ((injective_iff_map_eq_zero g).2 fun x e => Subtype.ext (inj _ x.2 ?_))).trans
    (by simp [finrank_pi_fintype, mul_comm])
  exact funext fun i => hL _ (h x x.2 i).2 (funext fun j => (dotProduct_comm ..).trans (congrFun (congrArg Subtype.val (congrFun e j)) i))

def rels : Submodule k (Matrix n n k × Matrix n n k) where
  carrier := {C | C.2 * B = 0 ∧ B * C.2 = 0 ∧ C.1 * B + C.2 * B' = 0 ∧ B * C.1 + B' * C.2 = 0}
  zero_mem' := by simp
  add_mem' {x y} a b := ⟨by simp [add_mul, a.1, b.1], by simp [mul_add, a.2.1, b.2.1],
    by simp only [Prod.fst_add, Prod.snd_add, add_mul]; rw [add_add_add_comm, a.2.2.1, b.2.2.1, add_zero],
    by simp only [Prod.fst_add, Prod.snd_add, mul_add]; rw [add_add_add_comm, a.2.2.2, b.2.2.2, add_zero]⟩
  smul_mem' c x a := by simp [← smul_add, a.1, a.2.1, a.2.2.1, a.2.2.2]

theorem finrank_rels : finrank k (rels B B') ≤ matrixNullity B ^ 2 + finrank k (lifted B B') ^ 2 := by
  have t : finrank k (lifted Bᵀ B'ᵀ) = finrank k (lifted B B') := by simpa [nullity_dbl_eq_add_finrank, nullity_transpose] using nullity_dbl_transpose B B'
  rw [finrank_split (.snd k _ _), sq, sq]
  refine add_le_add ((finrank_le_mul (LinearMap.ker B.mulVecLin) (LinearMap.ker Bᵀ.mulVecLin) _ (.fst k _ _)
    (fun x h e => Prod.ext e (by exact h.2)) ?_).trans (Nat.mul_le_mul_left _ (nullity_transpose B).le))
    ((finrank_le_mul _ _ _ .id (fun _ _ => id) ?_).trans (Nat.mul_le_mul_left _ t.le))
  · rintro ⟨C, C'⟩ ⟨⟨-, -, a, b⟩, rfl : C' = 0⟩ i
    simp only [zero_mul, mul_zero, add_zero] at a b
    exact ⟨congrArg (·ᵀ i) b, (mulVec_transpose ..).trans (congrFun a i)⟩
  · rintro _ ⟨⟨C, C'⟩, ⟨a, b, c, d⟩, rfl⟩ i
    simp only [mem_lifted, mulVec_transpose]
    exact ⟨⟨Cᵀ i, congrArg (·ᵀ i) d, congrArg (·ᵀ i) b⟩, C i, congrFun c i, congrFun a i⟩

theorem lifts_of_orth {X X' : Matrix n n k} (h : ∀ C ∈ rels B B', trace (C.1 * X + C.2 * X') = 0) :
    matrixNullity (dbl B X) = 2 * matrixNullity B ∧ matrixNullity (dbl (dbl B B') (dbl X X')) = 2 * matrixNullity (dbl B B') := by
  have tr (x y : n → k) (X : Matrix n n k) : trace (vecMulVec x y * X) = y ⬝ᵥ X *ᵥ x := by
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  refine ⟨nullity_dbl_eq_two_mul _ _ fun x y a b => ?_, nullity_dbl_eq_two_mul _ _ fun x y a b => ?_⟩
  · simpa [tr] using h (vecMulVec x y, 0) (by simp [rels, vecMulVec_mul, mul_vecMulVec, a, b])
  obtain ⟨x1, x0, rfl⟩ : ∃ a b, Sum.elim a b = x := ⟨_, _, Sum.elim_comp_inl_inr x⟩
  obtain ⟨y0, y1, rfl⟩ : ∃ a b, Sum.elim a b = y := ⟨_, _, Sum.elim_comp_inl_inr y⟩
  simp [fromBlocks_mulVec, vecMul_fromBlocks, elim_zero] at a b ⊢
  rw [add_comm] at b
  have := h (vecMulVec x1 y0 + vecMulVec x0 y1, vecMulVec x0 y0)
    (by simp [rels, add_mul, mul_add, vecMulVec_mul, mul_vecMulVec, a, b, ← vecMulVec_add, ← add_vecMulVec])
  simp only [add_mul, trace_add, tr] at this
  linear_combination this

theorem rel_eq_zero (X X' : V →ₗ[k] Matrix n n k) {m m' : ℕ} (h1 : matrixNullity B = m) (h2 : matrixNullity (dbl B B') = m + m')
    (hV : finrank k V = m ^ 2 + m' ^ 2)
    (h : ∀ v, matrixNullity (dbl B (X v)) = 2 * m → matrixNullity (dbl (dbl B B') (dbl (X v) (X' v))) = 2 * (m + m') → v = 0)
    {C} (hC : C ∈ rels B B') (o : ∀ v, trace (C.1 * X v + C.2 * X' v) = 0) : C = 0 := by
  let Ψ : V →ₗ[k] Dual k (rels B B') := .mk₂ k (fun v C => trace (C.1.1 * X v + C.1.2 * X' v))
    (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp [add_mul]; ring) fun _ _ _ => by simp [mul_add]
  have inj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun v e => by
    have := lifts_of_orth B B' (X := X v) (X' := X' v) fun C hC => LinearMap.congr_fun e ⟨C, hC⟩
    rw [h1, h2] at this; exact h v this.1 this.2
  have le := finrank_rels B B'
  rw [nullity_dbl_eq_add_finrank, h1, add_right_inj] at h2
  rw [h1, h2, ← hV, ← LinearMap.finrank_range_of_inj inj, ← Subspace.dual_finrank_eq] at le
  have top := Submodule.eq_top_of_finrank_eq (le.antisymm' (Submodule.finrank_le _))
  refine congrArg Subtype.val ((forall_dual_apply_eq_zero_iff k (⟨C, hC⟩ : rels B B')).1 fun f => ?_)
  obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.1 top f
  exact o v

end ArtinAllFields.Gal.Mx
