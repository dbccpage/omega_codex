import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ}
  {R R' : Type} [CommRing R] [CommRing R']

theorem omul_eq_mul_of_mem_tri {m : ℕ} (t : Fin m → R) {up : Bool} {x y : Mat m R} (hx : x ∈ ArtinAllFields.Gal.tri m R up) (hy : y ∈ ArtinAllFields.Gal.tri m R up) :
    triangularAlgebraMul t x y = x * y := by
  ext i l
  rw [orderMul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : Out up i a
  · simp [hx i a h]
  by_cases h' : Out up a l
  · simp [hy a l h']
  rw [cst_of_btw t (by cases up <;> simp [Out] at h h' <;> omega), one_mul]

structure IsFlaggedLocalData (P : Loc F n R) : Prop where
  w : P.w = 0
  tri : ∀ v g, (P.c v g).y ∈ ArtinAllFields.Gal.tri n R (up v.1)
  chr : ∀ v g i, (P.c v g).y i i = P.δ v g i
  tors : ∀ (v : WildPrime F) (g : Dec v.1) j, ↑g ∈ Tors v.1 → (P.c v g).e j = 0

theorem eqn_zero [Algebra O R] {𝔠 : Cond F} {P : Loc F n R} (h : 𝔠.ideal O P = ⊥) {r : R} (e : 𝔠.Eqn O P r) : r = 0 :=
  (Submodule.mem_bot R).1 (h ▸ e.mem)
theorem IsFlaggedLocalData.of_ideal [Algebra O R] {𝔠 : Cond F} {P : Loc F n R} (h : 𝔠.ideal O P = ⊥) : IsFlaggedLocalData P where
  w := eqn_zero h .w
  tri v g i k o := eqn_zero h (.tri v g i k o)
  chr v g i := sub_eq_zero.1 (eqn_zero h (.chr v g i))
  tors v g j o := eqn_zero h (.tors v g j o)

variable {P : Loc F n R} (fP : IsFlaggedLocalData P) (lP : IsLoc P)
include fP lP
theorem IsFlaggedLocalData.one_δ (v i) : P.δ v 1 i = 1 := by rw [← fP.chr, (lP.comp v).one]; simp
theorem IsFlaggedLocalData.δ_inv (v g i) : P.δ v g i * P.δ v g⁻¹ i = 1 := by
  rw [← (lP.chr v i).mul, mul_inv_cancel, fP.one_δ lP]
theorem IsFlaggedLocalData.y_mul (v g h) : (P.c v (g * h)).y = (P.c v g).y * (P.c v h).y := by
  rw [(lP.comp v).mul, groupMul_y_eq_algebraMul, omul_eq_mul_of_mem_tri _ (fP.tri v g) (fP.tri v h)]
theorem IsFlaggedLocalData.minor_eq (v g) (j : Fin n) : minor P.t j (P.c v g).y = ∏ i : Fin (n + 1) with j.1 < i.1, P.δ v g i := by
  rw [minor_tri _ (fP.tri v g)]; exact Finset.prod_congr rfl fun i _ => fP.chr v g i
theorem IsFlaggedLocalData.e_mul (v g h) (j : Fin n) : (P.c v (g * h)).e j =
    (∏ i : Fin (n + 1) with j.1 < i.1, P.δ v g i) * (P.c v h).e j
      + (P.c v g).e j * (∏ i : Fin (n + 1) with j.1 < i.1, P.δ v h i) - P.t j * (P.c v g).e j * (P.c v h).e j := by
  rw [(lP.comp v).mul]
  simp only [groupLaw₂, defect_tri _ (fP.tri v g) (fP.tri v h), zero_add, fP.minor_eq lP]
omit fP in
theorem IsFlaggedLocalData.cont_y (v i l) : IsCont R fun g => (P.c v g).y i l :=
  (((lP.comp v).cont (.y i l)).add (IsCont.const ((1 : Mat n R) i l))).congr fun g => by simp [ElementCoordinate.val]
omit fP in
theorem IsFlaggedLocalData.cont_e (v j) : IsCont R fun g => (P.c v g).e j := (lP.comp v).cont (.e j)
omit fP lP

section
variable {k : ℕ}

def e2 (k : ℕ) : Fin (k + k + 1 + 1) ≃ Fin (k + 1) ⊕ Fin (k + 1) := (finCongr (by omega)).trans finSumFinEquiv.symm
def pos (s : Bool) (a : Fin (k + 1)) : Fin (k + k + 1 + 1) := (e2 k).symm (bif s then .inl a else .inr a)
def st (k : ℕ) (s : Bool) : ℕ := bif s then 0 else k + 1
theorem pos_val (s : Bool) (a : Fin (k + 1)) : (pos s a).1 = st k s + a.1 := by
  cases s <;> simp [pos, st, e2] <;> omega
theorem st_le (s : Bool) : st k s + k ≤ k + k + 1 := by cases s <;> simp [st] <;> omega
theorem sh_st (s : Bool) (a : Fin (k + 1)) : (sh (st k s) a : Fin (k + k + 1 + 1)) = pos s a :=
  Fin.ext (by rw [FlaggedLoci.sh_val a (st_le s), pos_val])
theorem exists_pos (i : Fin (k + k + 1 + 1)) : ∃ s a, i = pos s a := by
  obtain ⟨x, rfl⟩ := (e2 k).symm.surjective i
  rcases x with a | a
  exacts [⟨true, a, rfl⟩, ⟨false, a, rfl⟩]
theorem pos_inj {s : Bool} {a b : Fin (k + 1)} : pos s a = pos s b ↔ a = b := by
  simp [Fin.ext_iff, pos_val]
theorem across_pos {s s' : Bool} {a b : Fin (k + 1)} : Across {k} (pos s a).1 (pos s' b).1 ↔ s ≠ s' := by
  simp only [Across, Set.mem_singleton_iff, exists_eq_left, pos_val]
  cases s <;> cases s' <;> simp [st] <;> omega
theorem prod_pos (j : ℕ) (d : Fin (k + k + 1 + 1) → R) : (∏ i with j < i.1, d i) =
    (∏ a : Fin (k + 1) with j < (pos true a).1, d (pos true a)) * ∏ a : Fin (k + 1) with j < (pos false a).1, d (pos false a) := by
  rw [Finset.prod_filter, ← (e2 k).symm.prod_comp, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (Finset.prod_filter ..).symm (Finset.prod_filter ..).symm
theorem prod_inner (s : Bool) (d : Fin (k + k + 1 + 1) → R) (a : Fin k) :
    (∏ i with st k s + a.1 < i.1, d i) =
      (∏ b : Fin (k + 1) with a.1 < b.1, d (pos s b)) * (bif s then ∏ b, d (pos false b) else 1) := by
  rw [prod_pos]
  cases s
  · rw [Finset.prod_eq_one (s := Finset.univ.filter fun b : Fin (k + 1) => st k false + a.1 < (pos true b).1)]
    · simp [pos_val, st]
    · intro b hb
      simp [pos_val, st] at hb
      omega
  · rw [Finset.filter_true_of_mem (s := Finset.univ) (p := fun b : Fin (k + 1) => st k true + a.1 < (pos false b).1)
      fun b _ => by simp [pos_val, st]; omega]
    simp [pos_val, st]
theorem prod_edge (d : Fin (k + k + 1 + 1) → R) : (∏ i with k < i.1, d i) = ∏ b, d (pos false b) := by
  rw [prod_pos, Finset.filter_true_of_mem (s := Finset.univ) (p := fun b : Fin (k + 1) => k < (pos false b).1)
    fun b _ => by simp [pos_val, st]; omega, Finset.prod_eq_one, one_mul]
  intro b hb
  simp [pos_val, st] at hb
  omega

variable (s : Bool) (T : Set (WildPrime F)) (A : Loc F k R) (Q : Loc F (k + k + 1) R)

def gy (v : WildPrime F) (g : Dec v.1) (r : Bool) : Mat k R :=
  if r = s ∨ v ∈ T then (A.c v g).y else (Q.c v g).y.submatrix (pos r) (pos r)
def gd (v : WildPrime F) (g : Dec v.1) (r : Bool) (a : Fin (k + 1)) : R :=
  if r = s ∨ v ∈ T then A.δ v g a else Q.δ v g (pos r a)
def gδ (v : WildPrime F) (g : Dec v.1) (i : Fin (k + k + 1 + 1)) : R :=
  Sum.elim (gd s T A Q v g true) (gd s T A Q v g false) (e2 k i)
def gluedLocalMatrix (v : WildPrime F) (g : Dec v.1) : Mat (k + k + 1) R :=
  (Matrix.fromBlocks (gy s T A Q v g true) 0 0 (gy s T A Q v g false)).submatrix (e2 k) (e2 k)
def gR (v : WildPrime F) (g : Dec v.1) : R := bif s then ∏ b, gd s T A Q v g false b else 1
def ge (v : WildPrime F) (g : Dec v.1) (j : Fin (k + k + 1)) : R :=
  if h : st k s ≤ j.1 ∧ j.1 < st k s + k then (A.c v g).e ⟨j.1 - st k s, by omega⟩ * gR s T A Q v g
  else (Q.c v g).e j * ((∏ i with j.1 < i.1, gδ s T A Q v g i) * ∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v g⁻¹ i)
def glue : Loc F (k + k + 1) R where
  w := Q.w
  δ := gδ s T A Q
  t j := if h : st k s ≤ j.1 ∧ j.1 < st k s + k then A.t ⟨j.1 - st k s, by omega⟩ else Q.t j
  c v g := ⟨gluedLocalMatrix s T A Q v g, ge s T A Q v g⟩

variable {s T A Q}

@[simp] theorem gδ_pos (v g) (r : Bool) (a : Fin (k + 1)) : gδ s T A Q v g (pos r a) = gd s T A Q v g r a := by
  cases r <;> simp [gδ, pos]
theorem gluedMatrix_apply_pos (v g) (r r' : Bool) (a b : Fin (k + 1)) :
    gluedLocalMatrix s T A Q v g (pos r a) (pos r' b) = if r = r' then gy s T A Q v g r a b else 0 := by
  cases r <;> cases r' <;> simp [gluedLocalMatrix, pos]

variable (fA : IsFlaggedLocalData A) (lA : IsLoc A) (fQ : IsFlaggedLocalData Q) (lQ : IsLoc Q)
  (hQ : ∀ (v : WildPrime F) (g : Dec v.1) (r : Bool) (a b : Fin (k + 1)), (Q.c v g).y (pos r a) (pos (!r) b) = 0)

include fA fQ in
theorem gluedBlock_mem_tri (v g r) : gy s T A Q v g r ∈ ArtinAllFields.Gal.tri k R (up v.1) := fun i l o => by
  unfold gy; split_ifs
  · exact fA.tri v g i l o
  · refine fQ.tri v g _ _ ?_
    revert o; cases up v.1 <;> simp [Out, -Fin.val_fin_lt, Fin.lt_def, pos_val]
include fA fQ in
theorem gluedBlock_diag (v g r a) : gy s T A Q v g r a a = gd s T A Q v g r a := by
  unfold gy gd; split_ifs
  exacts [fA.chr v g a, fQ.chr v g _]
include fA lA fQ lQ in
theorem gluedCharacter_mul (v g h r a) : gd s T A Q v (g * h) r a = gd s T A Q v g r a * gd s T A Q v h r a := by
  unfold gd; split_ifs
  exacts [(lA.chr v a).mul g h, (lQ.chr v _).mul g h]
include fA lA fQ lQ in
theorem gδ_mul (v g h i) : gδ s T A Q v (g * h) i = gδ s T A Q v g i * gδ s T A Q v h i := by
  obtain ⟨r, a, rfl⟩ := exists_pos i; simp [gluedCharacter_mul fA lA fQ lQ]
include fA lA fQ lQ in
theorem gR_mul (v g h) : gR s T A Q v (g * h) = gR s T A Q v g * gR s T A Q v h := by
  cases s <;> simp [gR, gluedCharacter_mul fA lA fQ lQ, Finset.prod_mul_distrib]
include fA lA fQ lQ in
theorem gR_mul_gR_inv (v g) : gR s T A Q v g * gR s T A Q v g⁻¹ = 1 := by
  have this : ∀ b, gd s T A Q v g false b * gd s T A Q v g⁻¹ false b = 1 := by
    intro b
    unfold gd; split_ifs
    exacts [fA.δ_inv lA v g b, fQ.δ_inv lQ v g _]
  cases s <;> simp [gR, ← Finset.prod_mul_distrib, this]
include hQ in
theorem split_y (v : WildPrime F) (g : Dec v.1) : (Q.c v g).y = (Matrix.fromBlocks ((Q.c v g).y.submatrix (pos true) (pos true)) 0 0
    ((Q.c v g).y.submatrix (pos false) (pos false))).submatrix (e2 k) (e2 k) := by
  ext i l
  obtain ⟨r, a, rfl⟩ := exists_pos i; obtain ⟨r', b, rfl⟩ := exists_pos l
  cases r <;> cases r' <;> simp [pos]
  exacts [hQ v g false a b, hQ v g true a b]
include fA lA fQ lQ hQ in
theorem gluedBlock_mul (v g h r) : gy s T A Q v (g * h) r = gy s T A Q v g r * gy s T A Q v h r := by
  unfold gy; split_ifs
  · exact fA.y_mul lA v g h
  · rw [fQ.y_mul lQ]
    conv_lhs => rw [split_y hQ v g, split_y hQ v h, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    ext a b; cases r <;> simp [pos]
include lA lQ in
theorem gluedBlock_one (v r) : gy s T A Q v 1 r = 1 := by
  unfold gy; split_ifs
  · rw [(lA.comp v).one]; rfl
  · rw [(lQ.comp v).one, El.one_y, Matrix.submatrix_one _ fun a b => pos_inj.1]
include fA lA fQ lQ hQ in
theorem gluedLocalMatrix_mul (v g h) : gluedLocalMatrix s T A Q v (g * h) = gluedLocalMatrix s T A Q v g * gluedLocalMatrix s T A Q v h := by
  simp [gluedLocalMatrix, gluedBlock_mul fA lA fQ lQ hQ, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
include fA fQ in
theorem gluedMatrix_mem_tri (v g) : gluedLocalMatrix s T A Q v g ∈ ArtinAllFields.Gal.tri _ R (up v.1) := fun i l o => by
  obtain ⟨r, a, rfl⟩ := exists_pos i; obtain ⟨r', b, rfl⟩ := exists_pos l
  rw [gluedMatrix_apply_pos]; split_ifs with e
  · subst e; refine gluedBlock_mem_tri fA fQ v g r a b ?_
    revert o; cases up v.1 <;> simp [Out, -Fin.val_fin_lt, Fin.lt_def, pos_val]
  · rfl
include fA fQ in
theorem gluedMatrix_diag (v g i) : gluedLocalMatrix s T A Q v g i i = gδ s T A Q v g i := by
  obtain ⟨r, a, rfl⟩ := exists_pos i; simp [gluedMatrix_apply_pos, gluedBlock_diag fA fQ]
include fA fQ in
theorem glue_minor (v g) (j : Fin (k + k + 1)) :
    minor (glue s T A Q).t j (gluedLocalMatrix s T A Q v g) = ∏ i with j.1 < i.1, gδ s T A Q v g i := by
  rw [minor_tri _ (gluedMatrix_mem_tri fA fQ v g)]; exact Finset.prod_congr rfl fun i _ => gluedMatrix_diag fA fQ v g i
theorem gluedCharacter_self (v g a) : gd s T A Q v g s a = A.δ v g a := if_pos (.inl rfl)

include fA lA fQ lQ in
theorem ge_mul (v g h) (j : Fin (k + k + 1)) : ge s T A Q v (g * h) j =
    (∏ i with j.1 < i.1, gδ s T A Q v g i) * ge s T A Q v h j + ge s T A Q v g j * (∏ i with j.1 < i.1, gδ s T A Q v h i)
      - (glue s T A Q).t j * ge s T A Q v g j * ge s T A Q v h j := by
  simp only [glue, ge]
  by_cases hj : st k s ≤ j.1 ∧ j.1 < st k s + k
  · simp only [dif_pos hj]
    obtain ⟨a, rfl⟩ : ∃ a : Fin k, a = ⟨j.1 - st k s, by omega⟩ := ⟨_, rfl⟩
    have e (g : Dec v.1) : (∏ i with j.1 < i.1, gδ s T A Q v g i) =
        (∏ b : Fin (k + 1) with j.1 - st k s < b.1, A.δ v g b) * gR s T A Q v g := by
      have := prod_inner s (gδ s T A Q v g) ⟨j.1 - st k s, by omega⟩
      rw [show st k s + (j.1 - st k s) = j.1 by omega] at this
      simpa [gluedCharacter_self, gR] using this
    rw [e, e, fA.e_mul lA, gR_mul fA lA fQ lQ]; ring
  · simp only [dif_neg hj]
    have e (g : Dec v.1) : (∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v g i) *
        ∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v g⁻¹ i = 1 := by
      simp [← Finset.prod_mul_distrib, fQ.δ_inv lQ]
    have m (g h : Dec v.1) : (∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v (g * h)⁻¹ i) =
        (∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v g⁻¹ i) * ∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v h⁻¹ i := by
      simp [(lQ.chr v _).mul, Finset.prod_mul_distrib, mul_comm]
    simp only [gδ_mul fA lA fQ lQ, Finset.prod_mul_distrib, fQ.e_mul lQ, m]
    generalize hg : (∏ i with j.1 < i.1, gδ s T A Q v g i) = X
    generalize hh : (∏ i with j.1 < i.1, gδ s T A Q v h i) = Y
    have eg := e g
    have eh := e h
    generalize (∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v g⁻¹ i) = X' at eg ⊢
    generalize (∏ i : Fin (k + k + 1 + 1) with j.1 < i.1, Q.δ v h⁻¹ i) = Y' at eh ⊢
    linear_combination X * Y * (Q.c v h).e j * Y' * eg + X * Y * (Q.c v g).e j * X' * eh

include fA lA fQ lQ hQ in
theorem isFlaggedLocalData_and_isLoc_glue : IsFlaggedLocalData (glue s T A Q) ∧ IsLoc (glue s T A Q) := by
  have c1 (v r a) : IsCont R fun g => gd s T A Q v g r a := by
    unfold gd; split_ifs
    exacts [(lA.chr v a).cont, (lQ.chr v _).cont]
  have c2 (v i) : IsCont R fun g => gδ s T A Q v g i := by
    obtain ⟨r, a, rfl⟩ := exists_pos i; simpa using c1 v r a
  have c3 (v i l) : IsCont R fun g => gluedLocalMatrix s T A Q v g i l := by
    obtain ⟨r, a, rfl⟩ := exists_pos i; obtain ⟨r', b, rfl⟩ := exists_pos l
    simp only [gluedMatrix_apply_pos]; split_ifs
    · unfold gy; split_ifs
      exacts [IsFlaggedLocalData.cont_y lA v a b, IsFlaggedLocalData.cont_y lQ v _ _]
    · exact IsCont.const 0
  have tA {v : WildPrime F} {g : Dec v.1} (o : ↑g ∈ Tors v.1) (r a) : gd s T A Q v g r a = 1 := by
    unfold gd; split_ifs
    exacts [(lA.chr v a).tors g o, (lQ.chr v _).tors g o]
  have tδ {v : WildPrime F} {g : Dec v.1} (o : ↑g ∈ Tors v.1) (i) : gδ s T A Q v g i = 1 := by
    obtain ⟨r, a, rfl⟩ := exists_pos i; simpa using tA o r a
  have f : IsFlaggedLocalData (glue s T A Q) :=
    { w := fQ.w
      tri := gluedMatrix_mem_tri fA fQ
      chr := gluedMatrix_diag fA fQ
      tors := fun v g j o => by simp [glue, ge, fA.tors v g _ o, fQ.tors v g j o] }
  refine ⟨f, ⟨fun v i => ⟨fun g h => gδ_mul fA lA fQ lQ v g h i, c2 v i, fun g o => tδ o i⟩, fun v => ⟨?_, ?_, ?_⟩, fun v g o => ⟨?_, fun j => ?_⟩⟩⟩
  · refine El.ext ?_ (funext fun j => ?_)
    · simp [glue, gluedLocalMatrix, gluedBlock_one lA lQ]
    · simp [glue, ge, (lA.comp v).one, (lQ.comp v).one]
  · intro g h
    refine El.ext ?_ (funext fun j => ?_)
    · rw [groupMul_y_eq_algebraMul, omul_eq_mul_of_mem_tri _ (f.tri v g) (f.tri v h)]
      exact gluedLocalMatrix_mul fA lA fQ lQ hQ v g h
    · simp only [groupLaw₂, defect_tri _ (f.tri v g) (f.tri v h), zero_add]
      show ge s T A Q v (g * h) j = _
      rw [ge_mul fA lA fQ lQ, ← glue_minor fA fQ, ← glue_minor fA fQ]
      rfl
  · intro a
    rcases a with ⟨i, l⟩ | j
    · exact ((c3 v i l).sub (IsCont.const ((1 : Mat _ R) i l))).congr fun g => by simp [glue, ElementCoordinate.val]
    · show IsCont R fun g => ge s T A Q v g j
      unfold ge; split_ifs with hj
      · refine (IsFlaggedLocalData.cont_e lA v _).mul ?_
        unfold gR; cases s
        · exact IsCont.const 1
        · exact IsCont.prod _ fun b _ => c1 v false b
      · exact (IsFlaggedLocalData.cont_e lQ v j).mul ((IsCont.prod _ fun i _ => c2 v i).mul
          ((IsCont.prod _ fun i _ => (lQ.chr v i).cont).comp continuous_inv))
  · have e : (toMat (glue s T A Q).t ((glue s T A Q).c v g).y).charpoly =
        (toMat (glue s T A Q).t (1 : Mat (k + k + 1) R)).charpoly := by
      rw [charpoly_tri _ (f.tri v g), charpoly_tri _ (up := up v.1) (fun i l o => Matrix.one_apply_ne (by
        rintro rfl; revert o; cases up v.1 <;> simp [Out]))]
      exact Finset.prod_congr rfl fun i _ => by rw [f.chr v g i, show (glue s T A Q).δ v g i = 1 from tδ o i, Matrix.one_apply_eq]
    rw [Matrix.det_eq_sign_charpoly_coeff, e, ← Matrix.det_eq_sign_charpoly_coeff, toMat_one, Matrix.det_one]
  · have : minor (glue s T A Q).t j ((glue s T A Q).c v g).y = 1 :=
      (glue_minor fA fQ v g j).trans (Finset.prod_eq_one fun i _ => tδ o i)
    simp [El.a, this, f.tors v g j o]

include fA lA fQ lQ in
theorem glue_sub : (glue s T A Q).sub (st k s) k = A := by
  have t (j : Fin k) : st k s ≤ st k s + j.1 ∧ st k s + j.1 < st k s + k := ⟨by omega, by omega⟩
  have l := st_le (k := k) s
  refine Loc.ext ?_ (funext fun v => funext fun g => funext fun a => ?_) (funext fun j => ?_)
    (funext fun v => funext fun g => El.ext ?_ (funext fun j => ?_))
  · exact fQ.w.trans fA.w.symm
  · simp [Loc.sub, Par.sub, glue, sh_st, gluedCharacter_self]
  · simp [Loc.sub, blockParameter₂, glue, show st k s + j.1 < k + k + 1 by omega]
  · ext a b
    simp [Loc.sub, submatrixElement, glue, sh_st, gluedMatrix_apply_pos, gy]
  · simp only [Loc.sub, submatrixElement, blockParameter₂, dif_pos (show st k s + j.1 < k + k + 1 by omega)]
    show ge s T A Q v g _ * _ = _
    rw [ge, dif_pos (t j)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]
    cases s
    · rw [dif_neg (by simp [st] <;> omega)]; simp [gR]
    · rw [dif_pos (by simp [st] <;> omega)]
      rw [show minor (glue true T A Q).t _ ((glue true T A Q).c v g).y = _ from glue_minor fA fQ v g _]
      simp only [st, cond_true, zero_add]
      rw [prod_edge, mul_assoc]
      simp only [gδ_pos]
      rw [show (∏ b, gd true T A Q v g false b) = gR true T A Q v g from rfl,
        Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ (gR_mul_gR_inv fA lA fQ lQ v g)), mul_one]

include fA lA fQ lQ in
theorem glue_map (f : R →+* R') (hA : A.map f = (Q.map f).sub (st k s) k)
    (hT : ∀ v ∈ T, ∀ g, ∀ r r' : Bool, ∀ a b, f ((Q.c v g).y (pos r a) (pos r b)) = f ((Q.c v g).y (pos r' a) (pos r' b)))
    (hQ : ∀ (v : WildPrime F) (g : Dec v.1) (r : Bool) (a b : Fin (k + 1)), (Q.c v g).y (pos r a) (pos (!r) b) = 0) :
    (glue s T A Q).map f = Q.map f := by
  have y (v g a b) : f ((A.c v g).y a b) = f ((Q.c v g).y (pos s a) (pos s b)) := by
    have := congrArg (fun P => (P.c v g).y a b) hA
    simpa [Loc.sub, submatrixElement, sh_st] using this
  have gy' (v g r a b) : f (gy s T A Q v g r a b) = f ((Q.c v g).y (pos r a) (pos r b)) := by
    unfold gy; split_ifs with h
    · rcases h with rfl | h
      exacts [y v g a b, (y v g a b).trans (hT v h g s r a b)]
    · rfl
  have d (v g i) : f (gδ s T A Q v g i) = f (Q.δ v g i) := by
    obtain ⟨r, a, rfl⟩ := exists_pos i
    rw [gδ_pos, ← gluedBlock_diag fA fQ, gy', fQ.chr]
  refine Loc.ext ?_ (funext fun v => funext fun g => funext fun i => ?_) (funext fun j => ?_)
    (funext fun v => funext fun g => El.ext ?_ (funext fun j => ?_))
  · rfl
  · exact d v g i
  · show f ((glue s T A Q).t j) = f (Q.t j)
    simp only [glue]; split_ifs with hj
    · have := congrArg (fun P => P.t ⟨j.1 - st k s, by omega⟩) hA
      simpa [Loc.sub, blockParameter₂, show st k s + (j.1 - st k s) = j.1 by omega, Nat.lt_succ_iff.1 j.2] using this
    · rfl
  · ext i l
    obtain ⟨r, a, rfl⟩ := exists_pos i; obtain ⟨r', b, rfl⟩ := exists_pos l
    show f (gluedLocalMatrix s T A Q v g _ _) = f ((Q.c v g).y _ _)
    rw [gluedMatrix_apply_pos]; split_ifs with e
    · subst e; exact gy' v g r a b
    · rw [show r' = !r by cases r <;> cases r' <;> simp_all, hQ]
  · show f (ge s T A Q v g j) = f ((Q.c v g).e j)
    unfold ge; split_ifs with hj
    · have := congrArg (fun P => (P.c v g).e ⟨j.1 - st k s, by omega⟩) hA
      simp [Loc.sub, submatrixElement, blockParameter₂, show st k s + (j.1 - st k s) = j.1 by omega, Nat.lt_succ_iff.1 j.2, Loc.map_t] at this
      rw [map_mul, this]
      cases s
      · rw [dif_neg (by simp [st] <;> omega)]; simp [gR]
      · rw [dif_pos (by simp [st] <;> omega)]
        have m (h : k < k + k + 1) : minor (f ∘ Q.t) ⟨k, h⟩ ((Q.c v g).y.map f) = f (gR true T A Q v g) := by
          rw [← map_minor, fQ.minor_eq lQ, map_prod, ← Finset.prod_congr rfl fun i _ => d v g i, ← map_prod, prod_edge]
          simp [gR]
        simp only [st, cond_true, zero_add]
        erw [m]; rw [mul_assoc, Ring.inverse_mul_cancel _ ((IsUnit.of_mul_eq_one _ (gR_mul_gR_inv fA lA fQ lQ v g)).map f), mul_one]
    · rw [map_mul, map_mul, map_prod, map_prod, Finset.prod_congr rfl fun i _ => d v g i, ← Finset.prod_mul_distrib]
      simp [← map_mul, fQ.δ_inv lQ]

variable [Algebra O R] {𝔠 : Cond F}
include fA lA fQ lQ hQ in
theorem glue_ideal (tie : 𝔠.tie ⊆ T) (modp : ¬ 𝔠.modp) (cut : ∀ v, 𝔠.cut v ⊆ {k})
    (zero : ∀ j : Fin (k + k + 1), j.1 ∈ 𝔠.zero → ¬ (st k s ≤ j.1 ∧ j.1 < st k s + k) ∧ Q.t j = 0)
    (wt : ∀ (v : WildPrime F) (i : Fin (k + k + 1 + 1)) h, 𝔠.wt v i = some h →
      ∃ a, i = pos s a ∧ ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → A.δ v g a = epow O g.1 h) :
    𝔠.ideal O (glue s T A Q) = ⊥ := by
  have f := (isFlaggedLocalData_and_isLoc_glue (s := s) (T := T) fA lA fQ lQ hQ).1
  have half (v g) (i l : Fin (k + k + 1 + 1)) (a : Across {k} i l) : gluedLocalMatrix s T A Q v g i l = 0 := by
    obtain ⟨r, x, rfl⟩ := exists_pos i; obtain ⟨r', y, rfl⟩ := exists_pos l
    rw [gluedMatrix_apply_pos, if_neg (across_pos.1 a)]
  refine eq_bot_iff.2 (Ideal.span_le.2 fun r h => ?_)
  show r ∈ (⊥ : Ideal R)
  rw [Submodule.mem_bot]
  cases h with
  | w => exact f.w
  | tri v g i l o => exact f.tri v g i l o
  | chr v g i => exact sub_eq_zero.2 (f.chr v g i)
  | tors v g j o => exact f.tors v g j o
  | wt v g i h a b =>
    obtain ⟨x, rfl, e⟩ := wt v i h a
    exact sub_eq_zero.2 ((gδ_pos v g s x).trans ((gluedCharacter_self v g x).trans (e g b)))
  | zero j hj =>
    obtain ⟨a, b⟩ := zero j hj
    exact (dif_neg a).trans b
  | cut v g i l a =>
    exact half v g i l (by obtain ⟨j, m, hj⟩ := a; exact ⟨j, cut v m, hj⟩)
  | half v g i l m a =>
    rw [show (k + k + 1) / 2 = k by omega] at a
    exact half v g i l a
  | tie v g i l m =>
    have e : (k + k + 1) / 2 = k := by omega
    have p0 (x : Fin ((k + k + 1) / 2 + 1)) : (sh 0 x : Fin (k + k + 1 + 1)) = pos true ⟨x.1, lt_of_lt_of_eq x.2 (by rw [e])⟩ :=
      Fin.ext ((FlaggedLoci.sh_val x (show 0 + (k + k + 1) / 2 ≤ k + k + 1 by rw [e]; omega)).trans (by rw [pos_val]; simp [st]))
    have p1 (x : Fin ((k + k + 1) / 2 + 1)) : (sh ((k + k + 1) / 2 + 1) x : Fin (k + k + 1 + 1)) = pos false ⟨x.1, lt_of_lt_of_eq x.2 (by rw [e])⟩ :=
      Fin.ext ((FlaggedLoci.sh_val x (show (k + k + 1) / 2 + 1 + (k + k + 1) / 2 ≤ k + k + 1 by rw [e]; omega)).trans (by rw [pos_val]; simp [st, e]))
    show gluedLocalMatrix s T A Q v g _ _ - gluedLocalMatrix s T A Q v g _ _ = 0
    simp [p0, p1, gluedMatrix_apply_pos, gy, tie m]
  | modp a b c => exact absurd b modp

end
end ArtinAllFieldsProofs.DualNumberChain
