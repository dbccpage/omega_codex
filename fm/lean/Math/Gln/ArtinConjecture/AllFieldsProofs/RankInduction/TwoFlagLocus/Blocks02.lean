import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.UniversalLocalPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ} {R R' : Type} [CommRing R] [CommRing R']

abbrev SquareBlock (k : ℕ) (R : Type) : Type := Matrix (Fin (k + 1)) (Fin (k + 1)) R

variable (k) in
def ee : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (k + k + 1 + 1) := finSumFinEquiv.trans (finCongr (by omega))
theorem val_ee_inl_eq (i : Fin (k + 1)) : (ee k (.inl i)).1 = i := by simp [ee]
theorem val_ee_inr_eq_add (i : Fin (k + 1)) : (ee k (.inr i)).1 = k + 1 + i := by simp [ee, add_comm]
theorem ee_inl_eq_sh_zero (i : Fin (k + 1)) : ee k (.inl i) = sh 0 i := Fin.ext (by rw [val_ee_inl_eq, FlaggedLoci.sh_val i (by omega), zero_add])
theorem ee_inr_eq_sh_succ (i : Fin (k + 1)) : ee k (.inr i) = sh (k + 1) i := Fin.ext (by rw [val_ee_inr_eq_add, FlaggedLoci.sh_val i (by omega)])

variable (v : WildPrime D.K)

def full (y : Mat (k + k + 1) R) : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) R := (hat k v y).submatrix (ee k) (ee k)
def fullInv (M : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) R) : Mat (k + k + 1) R :=
  hat k v (M.submatrix (ee k).symm (ee k).symm)
theorem full_fullInv (M) : full v (fullInv (R := R) (k := k) v M) = M := by
  unfold full fullInv hat; split_ifs <;> ext <;> simp
theorem fullInv_full (y : Mat (k + k + 1) R) : fullInv v (full v y) = y := by
  unfold full fullInv hat; split_ifs <;> ext <;> simp
theorem full_inj {y y' : Mat (k + k + 1) R} (h : full v y = full v y') : y = y' := by rw [← fullInv_full v y, h, fullInv_full]
theorem full_V (y : Mat (k + k + 1) R) (i l) : full v y (.inl i) (.inl l) = upperLeftBlock₃ k v y i l := by simp [full, upperLeftBlock₃, ee_inl_eq_sh_zero]
theorem full_X (y : Mat (k + k + 1) R) (i l) : full v y (.inl i) (.inr l) = upperRightBlock₆ k v y i l := by simp [full, upperRightBlock₆, ee_inl_eq_sh_zero, ee_inr_eq_sh_succ]
theorem full_V' (y : Mat (k + k + 1) R) (i l) : full v y (.inr i) (.inr l) = lowerRightBlock₃ k v y i l := by simp [full, lowerRightBlock₃, ee_inr_eq_sh_succ]
theorem full_apply (y : Mat (k + k + 1) R) (a b) : full v y a b = if up v.1 then y (ee k a) (ee k b) else y (ee k b) (ee k a) := by
  unfold full hat; split_ifs <;> rfl
theorem full_mul (y y' : Mat (k + k + 1) R) : full v (y * y') = if up v.1 then full v y * full v y' else full v y' * full v y := by
  unfold full hat; split_ifs
  · exact (submatrix_mul_equiv _ _ _ _ _).symm
  · rw [transpose_mul]; exact (submatrix_mul_equiv _ _ _ _ _).symm
theorem full_add (y y' : Mat (k + k + 1) R) : full v (y + y') = full v y + full v y' := by ext; simp only [full_apply, Matrix.add_apply]; split_ifs <;> rfl
theorem full_one : full v (1 : Mat (k + k + 1) R) = 1 := by
  ext a b; simp only [full_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, eq_comm (a := b)]; split_ifs <;> rfl
theorem full_map (f : R → R') (y : Mat (k + k + 1) R) : full v (y.map f) = (full v y).map f := by
  ext; simp only [full_apply, Matrix.map_apply]; split_ifs <;> rfl
theorem entry (i j : Fin (k + k + 1 + 1)) : ∃ a b, (∀ (R : Type) [CommRing R] (y : Mat (k + k + 1) R), y i j = full v y a b) ∧
    (Out (up v.1) i j ↔ (ee k b).1 < (ee k a).1) ∧ (i = j ↔ a = b) := by
  by_cases u : up v.1
  · exact ⟨(ee k).symm i, (ee k).symm j, fun R _ y => by simp [full_apply, u], by simp [Out, u], by simp⟩
  · exact ⟨(ee k).symm j, (ee k).symm i, fun R _ y => by simp [full_apply, u], by simp [Out, u], by simp [eq_comm]⟩
theorem entry' (a b : Fin (k + 1) ⊕ Fin (k + 1)) : ∃ i j, (∀ (R : Type) [CommRing R] (y : Mat (k + k + 1) R), full v y a b = y i j) ∧
    (Out (up v.1) i j ↔ (ee k b).1 < (ee k a).1) ∧ (i = j ↔ a = b) := by
  by_cases u : up v.1
  · exact ⟨ee k a, ee k b, fun R _ y => by simp [full_apply, u], by simp [Out, u], by simp⟩
  · exact ⟨ee k b, ee k a, fun R _ y => by simp [full_apply, u], by simp [Out, u], by simp [eq_comm]⟩
theorem full_diag (y : Mat (k + k + 1) R) (a) : full v y a a = y (ee k a) (ee k a) := by simp [full_apply]
theorem tri_iff {y : Mat (k + k + 1) R} : y ∈ tri _ R (up v.1) ↔ ∀ a b, (ee k b).1 < (ee k a).1 → full v y a b = 0 := by
  refine ⟨fun h a b o => ?_, fun h i j o => ?_⟩
  · obtain ⟨i, j, e, c, -⟩ := entry' v a b
    rw [e]; exact h i j (c.2 o)
  · obtain ⟨a, b, e, c, -⟩ := entry v i j
    exact (e R y).trans (h a b (c.1 o))
theorem full_tri {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1)) : full v y = fromBlocks (upperLeftBlock₃ k v y) (upperRightBlock₆ k v y) 0 (lowerRightBlock₃ k v y) := by
  ext (a | a) (b | b)
  · exact full_V ..
  · exact full_X ..
  · exact (tri_iff v).1 h _ _ (by rw [val_ee_inl_eq, val_ee_inr_eq_add]; have := b.2; omega)
  · exact full_V' ..
theorem V_tri {y : Mat (k + k + 1) R} (h : y ∈ tri _ R (up v.1)) (i l : Fin (k + 1)) (o : l < i) : upperLeftBlock₃ k v y i l = 0 ∧ lowerRightBlock₃ k v y i l = 0 :=
  ⟨(full_V ..).symm.trans ((tri_iff v).1 h _ _ (by rw [val_ee_inl_eq, val_ee_inl_eq]; exact o)),
    (full_V' ..).symm.trans ((tri_iff v).1 h _ _ (by rw [val_ee_inr_eq_add, val_ee_inr_eq_add]; exact Nat.add_lt_add_left o _))⟩

def replaceUpperRightBlock (N : SquareBlock k R) (y : Mat (k + k + 1) R) : Mat (k + k + 1) R :=
  fullInv v (.of fun a b => match a, b with | .inl i, .inr l => N i l | a, b => full v y a b)
theorem full_replaceUpperRightBlock (N : SquareBlock k R) (y : Mat (k + k + 1) R) (a b) :
    full v (replaceUpperRightBlock v N y) a b = match a, b with | .inl i, .inr l => N i l | a, b => full v y a b := by rw [replaceUpperRightBlock, full_fullInv]; rfl
theorem replaceUpperRightBlock_V (N : SquareBlock k R) (y) : upperLeftBlock₃ k v (replaceUpperRightBlock v N y) = upperLeftBlock₃ k v y := by ext; rw [← full_V, full_replaceUpperRightBlock, ← full_V]
theorem replaceUpperRightBlock_V' (N : SquareBlock k R) (y) : lowerRightBlock₃ k v (replaceUpperRightBlock v N y) = lowerRightBlock₃ k v y := by ext; rw [← full_V', full_replaceUpperRightBlock, ← full_V']
theorem replaceUpperRightBlock_X (N : SquareBlock k R) (y) : upperRightBlock₆ k v (replaceUpperRightBlock v N y) = N := by ext; rw [← full_X, full_replaceUpperRightBlock]
theorem replaceUpperRightBlock_replaceUpperRightBlock (N N' : SquareBlock k R) (y) : replaceUpperRightBlock v N (replaceUpperRightBlock v N' y) = replaceUpperRightBlock v N y :=
  full_inj v (by ext (a | a) (b | b) <;> simp only [full_replaceUpperRightBlock])
theorem replaceUpperRightBlock_self (y : Mat (k + k + 1) R) : replaceUpperRightBlock v (upperRightBlock₆ k v y) y = y :=
  full_inj v (by ext (a | a) (b | b) <;> rw [full_replaceUpperRightBlock]; exact (full_X ..).symm)
theorem replaceUpperRightBlock_map (f : R → R') (N : SquareBlock k R) (y) : (replaceUpperRightBlock v N y).map f = replaceUpperRightBlock v (N.map f) (y.map f) :=
  full_inj v (by ext (a | a) (b | b) <;> simp only [full_replaceUpperRightBlock, full_map, Matrix.map_apply])
theorem replaceUpperRightBlock_cases (i j : Fin (k + k + 1 + 1)) : (∀ (R : Type) [CommRing R] (N : SquareBlock k R) y, replaceUpperRightBlock v N y i j = y i j) ∨
    (i ≠ j ∧ ¬ Out (up v.1) i j ∧ ∃ a b, ∀ (R : Type) [CommRing R] (N : SquareBlock k R) y, replaceUpperRightBlock v N y i j = N a b) := by
  obtain ⟨a, b, e, c, d⟩ := entry v i j
  rcases a with a | a <;> rcases b with b | b
  · exact .inl fun R _ N y => by rw [e R (replaceUpperRightBlock v N y), e R y, full_replaceUpperRightBlock]
  · exact .inr ⟨by simp [d], by rw [c, val_ee_inl_eq, val_ee_inr_eq_add]; have := a.2; omega, a, b, fun R _ N y => by rw [e R (replaceUpperRightBlock v N y), full_replaceUpperRightBlock]⟩
  · exact .inl fun R _ N y => by rw [e R (replaceUpperRightBlock v N y), e R y, full_replaceUpperRightBlock]
  · exact .inl fun R _ N y => by rw [e R (replaceUpperRightBlock v N y), e R y, full_replaceUpperRightBlock]
theorem replaceUpperRightBlock_same (N : SquareBlock k R) (y) {i j} (h : i = j ∨ Out (up v.1) i j) : replaceUpperRightBlock v N y i j = y i j := by
  rcases replaceUpperRightBlock_cases v i j with e | ⟨a, b, -⟩
  · exact e ..
  · exact (h.elim a b).elim

def replaceLocalBlocks (N : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → SquareBlock k R) (P : Loc D.K (k + k + 1) R) : Loc D.K (k + k + 1) R :=
  { P with c := fun v g => ⟨if h : v ∈ DistinguishedWildPrimes D then replaceUpperRightBlock v (N ⟨v, h⟩ g) (P.c v g).y else (P.c v g).y, (P.c v g).e⟩ }
def offDiagonalBlocks (P : Loc D.K (k + k + 1) R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : SquareBlock k R := upperRightBlock₆ k v.1 (P.c v.1 g).y

variable (N N' : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → SquareBlock k R) (P : Loc D.K (k + k + 1) R)
theorem replaceLocalBlocks_y (v : DistinguishedWildPrimes D) (g) : ((replaceLocalBlocks N P).c v.1 g).y = replaceUpperRightBlock v.1 (N v g) (P.c v.1 g).y := dif_pos v.2
theorem getX_replaceLocalBlocks : offDiagonalBlocks (replaceLocalBlocks N P) = N := funext₂ fun v g => by rw [offDiagonalBlocks, replaceLocalBlocks_y, replaceUpperRightBlock_X]
theorem replaceLocalBlocks_replaceLocalBlocks : replaceLocalBlocks N (replaceLocalBlocks N' P) = replaceLocalBlocks N P := by
  refine Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ rfl) <;> simp only [replaceLocalBlocks]; split_ifs <;> simp [replaceUpperRightBlock_replaceUpperRightBlock]
theorem replaceLocalBlocks_self : replaceLocalBlocks (offDiagonalBlocks P) P = P := by
  refine Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ rfl) <;> simp only [replaceLocalBlocks, offDiagonalBlocks]; split_ifs <;> simp [replaceUpperRightBlock_self]
theorem replaceLocalBlocks_map (f : R → R') : (replaceLocalBlocks N P).map f = replaceLocalBlocks (fun v g => (N v g).map f) (P.map f) := by
  refine Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ rfl)
  change Matrix.map (dite _ _ _) f = dite _ _ _
  split_ifs
  · exact replaceUpperRightBlock_map ..
  · rfl
theorem replaceLocalBlocks_same (v g) {i j} (h : i = j ∨ Out (up v.1) i j) : ((replaceLocalBlocks N P).c v g).y i j = (P.c v g).y i j := by
  simp only [replaceLocalBlocks]; split_ifs
  · exact replaceUpperRightBlock_same _ _ _ h
  · rfl
theorem replaceLocalBlocks_co_mem {I : Ideal R} (h : ∀ a, P.co a ∈ I) (hN : ∀ v g i l, N v g i l ∈ I) (a) : (replaceLocalBlocks N P).co a ∈ I := by
  rcases a with a | j | ⟨v, g, ⟨i, j⟩ | j⟩
  · exact h (.par a)
  · exact h (.t j)
  · have := h (.c v g (.y i j))
    simp only [Loc.co, ElementCoordinate.val, replaceLocalBlocks, Matrix.sub_apply] at this ⊢
    split_ifs
    · rcases replaceUpperRightBlock_cases v i j with e | ⟨a, -, c, d, e⟩
      · rwa [e]
      · rw [e, Matrix.one_apply_ne a, sub_zero]; exact hN ..
    · exact this
  · exact h (.c v g (.e j))

theorem blk_replaceLocalBlocks [Algebra O R] (b₀ : ℕ) : (blk D b₀).ideal O (replaceLocalBlocks N P) ≤ (blk D b₀).ideal O P := by
  refine Ideal.span_le.2 fun r h => ?_
  cases h with
  | w => exact Cond.Eqn.mem .w
  | tri v g i j h => rw [replaceLocalBlocks_same _ _ _ _ (.inr h)]; exact (Cond.Eqn.tri v g i j h).mem
  | chr v g i => rw [replaceLocalBlocks_same _ _ _ _ (.inl rfl)]; exact (Cond.Eqn.chr v g i).mem
  | tors v g j h => exact (Cond.Eqn.tors v g j h).mem
  | wt v g i h a b => exact (Cond.Eqn.wt v g i h a b).mem
  | zero j h => exact h.elim
  | cut v g i j h => obtain ⟨_, h, -⟩ := h; exact h.elim
  | half v g i j h => exact h.elim
  | tie v g i j h => exact h.elim
  | modp a h => exact h.elim
theorem blk_replaceLocalBlocks_eq [Algebra O R] (b₀ : ℕ) : (blk D b₀).ideal O (replaceLocalBlocks N P) = (blk D b₀).ideal O P :=
  (blk_replaceLocalBlocks N P b₀).antisymm (by have := blk_replaceLocalBlocks (O := O) (offDiagonalBlocks P) (replaceLocalBlocks N P) b₀; rwa [replaceLocalBlocks_replaceLocalBlocks, replaceLocalBlocks_self] at this)

variable {N P}
theorem loc_full (H : IsLoc P) (t : ∀ v g, (P.c v g).y ∈ tri _ R (up v.1)) (v g h) :
    full v (P.c v (g * h)).y = if up v.1 then full v (P.c v g).y * full v (P.c v h).y else full v (P.c v h).y * full v (P.c v g).y := by
  rw [← full_mul, ← triangularAlgebraMul_eq_mul_of_triangular P.t (t v g) (t v h)]; exact congrArg (fun x => full v x.y) ((H.comp v).mul g h)
theorem loc_cont (H : IsLoc P) (v i j) : IsCont R fun g => (P.c v g).y i j :=
  (((H.comp v).cont (.y i j)).add (.const ((1 : Mat _ R) i j))).congr fun _ => sub_add_cancel ..
theorem full_cont (H : IsLoc P) (v a b) : IsCont R fun g => full v (P.c v g).y a b := by
  obtain ⟨i, j, e, -⟩ := entry' v a b
  simp only [e]; exact loc_cont H v i j

def Coc (P : Loc D.K (k + k + 1) R) (N : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → SquareBlock k R) : Prop := ∀ v g h, N v (g * h) =
  if up v.1.1 then upperLeftBlock₃ k v.1 (P.c v.1 g).y * N v h + N v g * lowerRightBlock₃ k v.1 (P.c v.1 h).y
  else upperLeftBlock₃ k v.1 (P.c v.1 h).y * N v g + N v h * lowerRightBlock₃ k v.1 (P.c v.1 g).y

theorem loc_blocks (H : IsLoc P) (t : ∀ v g, (P.c v g).y ∈ tri _ R (up v.1)) : Coc P (offDiagonalBlocks P) ∧ ∀ v g h,
    upperLeftBlock₃ k v (P.c v (g * h)).y = (if up v.1 then upperLeftBlock₃ k v (P.c v g).y * upperLeftBlock₃ k v (P.c v h).y else upperLeftBlock₃ k v (P.c v h).y * upperLeftBlock₃ k v (P.c v g).y) ∧
    lowerRightBlock₃ k v (P.c v (g * h)).y = (if up v.1 then lowerRightBlock₃ k v (P.c v g).y * lowerRightBlock₃ k v (P.c v h).y else lowerRightBlock₃ k v (P.c v h).y * lowerRightBlock₃ k v (P.c v g).y) := by
  refine ⟨fun v g h => ?_, fun v g h => ?_⟩
  · have := loc_full H t v.1 g h
    simp only [full_tri _ (t _ _), fromBlocks_multiply] at this
    split_ifs at this ⊢ <;> exact (fromBlocks_inj.1 this).2.1
  · have := loc_full H t v g h
    simp only [full_tri _ (t _ _), fromBlocks_multiply] at this
    split_ifs at this ⊢ <;> exact ⟨by simpa using (fromBlocks_inj.1 this).1, by simpa using (fromBlocks_inj.1 this).2.2.2⟩

theorem replaceLocalBlocks_tri (t : ∀ v g, (P.c v g).y ∈ tri _ R (up v.1)) (v g) : ((replaceLocalBlocks N P).c v g).y ∈ tri _ R (up v.1) :=
  fun i j o => (replaceLocalBlocks_same _ _ _ _ (.inr o)).trans (t v g i j o)

theorem isLoc_replaceLocalBlocks (H : IsLoc P) (t : ∀ v g, (P.c v g).y ∈ tri _ R (up v.1)) (c : Coc P N) (cn : ∀ v i l, IsCont R fun g => N v g i l) :
    IsLoc (replaceLocalBlocks N P) := by
  have y1 (v) : (P.c v 1).y = 1 := congrArg El.y (H.comp v).one
  refine FlaggedLoci.isLoc_congr H t (replaceLocalBlocks_tri t) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun v g i => replaceLocalBlocks_same _ _ _ _ (.inl rfl))
    (fun v => ?_) (fun v g h => ?_) fun v i j => ?_
  · simp only [replaceLocalBlocks]; split_ifs with m
    · have z : N ⟨v, m⟩ 1 = 0 := by simpa [y1, blocks_one₂] using c ⟨v, m⟩ 1 1
      rw [z, y1, ← (blocks_one₂ v).2.2, replaceUpperRightBlock_self]
    · exact y1 v
  · by_cases m : v ∈ DistinguishedWildPrimes D
    · refine full_inj v ?_
      have e (g) : full v ((replaceLocalBlocks N P).c v g).y = fromBlocks (upperLeftBlock₃ k v (P.c v g).y) (N ⟨v, m⟩ g) 0 (lowerRightBlock₃ k v (P.c v g).y) := by
        rw [full_tri _ (replaceLocalBlocks_tri t v g), replaceLocalBlocks_y N P ⟨v, m⟩, replaceUpperRightBlock_V, replaceUpperRightBlock_V', replaceUpperRightBlock_X]
      obtain ⟨a, b⟩ := (loc_blocks H t).2 v g h
      simp only [full_mul, e, fromBlocks_multiply, a, b, c ⟨v, m⟩ g h]
      split_ifs <;> simp
    · simp only [replaceLocalBlocks, dif_neg m]
      exact (congrArg El.y ((H.comp v).mul g h)).trans (triangularAlgebraMul_eq_mul_of_triangular _ (t v g) (t v h))
  · simp only [replaceLocalBlocks]; split_ifs with m
    · rcases replaceUpperRightBlock_cases v i j with e | ⟨-, -, a, b, e⟩
      · exact (loc_cont H v i j).congr fun g => (e R _ _).symm
      · exact (cn ⟨v, m⟩ a b).congr fun g => (e R _ _).symm
    · exact loc_cont H v i j

end ArtinAllFieldsProofs.TwoFlagLocus.L
