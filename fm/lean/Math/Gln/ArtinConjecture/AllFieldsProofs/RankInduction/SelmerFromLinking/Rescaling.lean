import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.DerivationCocycles
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockSelmerTransfer
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient ArtinAllFieldsProofs.TwoBlockLinking

section Blk
variable {n : ℕ} {R : Type} [CommRing R]

def intervalBlock (c k : ℕ) (a : MatrixVectorAlgebra n R) : MatrixVectorAlgebra k R := MatrixVectorAlgebra.mk (a.y.submatrix (sh c) (sh c)) (blockParameter₂ c k a.u)

def joinTwoBlocks (C : Cut n) (a₁ : MatrixVectorAlgebra C.k R) (a₂ : MatrixVectorAlgebra C.k' R) : MatrixVectorAlgebra n R :=
  MatrixVectorAlgebra.mk (Matrix.of fun i l => if InCutBlock C i ∧ InCutBlock C l then a₁.y (Fin.ofNat _ (i.1 - C.c)) (Fin.ofNat _ (l.1 - C.c))
      else if ¬ InCutBlock C i ∧ ¬ InCutBlock C l then a₂.y (Fin.ofNat _ (i.1 - C.c')) (Fin.ofNat _ (l.1 - C.c')) else 0)
    fun j => if j.1 = C.edge then 0 else if InCutBlock C j.castSucc then
      (if h : j.1 - C.c < C.k then a₁.u ⟨j.1 - C.c, h⟩ else 0) else (if h : j.1 - C.c' < C.k' then a₂.u ⟨j.1 - C.c', h⟩ else 0)

def algebraPart {k : Type} [Field k] (w : EntryCentralTwistIndex n → k) : MatrixVectorAlgebra n k := MatrixVectorAlgebra.mk (Matrix.of fun i l => w (.inl (i, l))) fun j => w (.inr (.inl j))
end Blk

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

theorem solAlg_sub {R : Type} [CommRing R] (P : Sol D.K n R) (c k : ℕ) (hck : c + k ≤ n) (hP0 : ∀ j, P.t j = 0) (g : D.K.G)
    (hdiag : ∀ i : Fin (n + 1), c + k < i.1 → (P.x g).y i i * (P.x g⁻¹).y i i = 1) :
    solAlg (P.sub c k) g = intervalBlock c k (solAlg P g) := by
  have ht : P.t = 0 := funext hP0
  refine MatrixVectorAlgebra.ext rfl fun j => ?_
  have hj : c + j.1 < n := by omega
  set y := (P.x g).y
  set y' := (P.x g⁻¹).y
  have split : tail (⟨c + j.1, hj⟩ : Fin n) y' =
      (∏ i : Fin (n + 1) with c + j.1 + 1 < i.1 ∧ i.1 ≤ c + k, y' i i) * ∏ i : Fin (n + 1) with c + k < i.1, y' i i := by
    rw [tail, ← Finset.prod_filter_mul_prod_filter_not _ (fun i : Fin (n + 1) => i.1 ≤ c + k), Finset.filter_filter,
      Finset.filter_filter]
    congr 1 <;> (apply Finset.prod_congr _ fun _ _ => rfl; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  have hsub : tail j (y'.submatrix (sh c) (sh c)) = ∏ i : Fin (n + 1) with c + j.1 + 1 < i.1 ∧ i.1 ≤ c + k, y' i i := by
    rw [tail]
    simp only [Matrix.submatrix_apply]
    have hsh : ∀ i : Fin (k + 1), (sh c i : Fin (n + 1)).1 = c + i.1 := fun i => by
      simp only [sh, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine Finset.prod_nbij' (sh c) (fun i => Fin.ofNat (k + 1) (i.1 - c)) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rw [hsh]; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro i hi; apply Fin.ext; rw [Fin.val_ofNat, hsh, Nat.mod_eq_of_lt (by omega)]; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply Fin.ext; rw [hsh, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro i _; rfl
  have hinv : (if h : c + k < n then Ring.inverse (minor 0 (⟨c + k, h⟩ : Fin n) y) else 1) =
      ∏ i : Fin (n + 1) with c + k < i.1, y' i i := by
    split_ifs with h
    · rw [minor_zero]
      have hu : (∏ i : Fin (n + 1) with c + k < i.1, y i i) * ∏ i : Fin (n + 1) with c + k < i.1, y' i i = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i hi => hdiag i (by simpa using hi)
      have hU : IsUnit (∏ i : Fin (n + 1) with c + k < i.1, y i i) := ⟨Units.mkOfMulEqOne _ _ hu, rfl⟩
      calc Ring.inverse (∏ i : Fin (n + 1) with (⟨c + k, h⟩ : Fin n).1 < i.1, y i i)
          = Ring.inverse (∏ i : Fin (n + 1) with c + k < i.1, y i i) := rfl
        _ = Ring.inverse (∏ i : Fin (n + 1) with c + k < i.1, y i i) *
            ((∏ i : Fin (n + 1) with c + k < i.1, y i i) * ∏ i : Fin (n + 1) with c + k < i.1, y' i i) := by rw [hu, mul_one]
        _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hU, one_mul]
    · symm; apply Finset.prod_eq_one; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := i.isLt; omega
  simp only [solAlg, intervalBlock, Sol.sub, submatrixElement, blockParameter₂, MatrixVectorAlgebra.mk_u, dif_pos hj, ht]
  rw [mul_assoc, hinv, hsub, split, mul_comm (∏ i : Fin (n + 1) with c + j.1 + 1 < i.1 ∧ i.1 ≤ c + k, y' i i)]

theorem diag_inv {R : Type} [CommRing R] {x : D.K.G → El n R} (h1 : x 1 = 1) (hmul : ∀ g h, x (g * h) = groupLaw₂ 0 (x g) (x h))
    (g : D.K.G) (i : Fin (n + 1)) : (x g).y i i * (x g⁻¹).y i i = 1 := by
  have e := congrArg (fun x : El n R => x.y i i) (hmul g g⁻¹)
  simp only [mul_inv_cancel, h1, El.one_y, groupLaw₂, triangularAlgebraMul_zero_apply_diag] at e
  simpa using e.symm

def dualHom {L U : Type} [CommRing L] [CommRing U] [Algebra O L] [Algebra O U] (f : L →ₐ[O] U) {s : Set L} (d : L →ₗ[O] U)
    (hd : d ∈ Tan f s) : L →ₐ[O] DualNumber U where
  toFun r := dl (f r) (d r)
  map_one' := by
    have h1 : d 1 = 0 := by
      have := hd.1 1 1
      simp only [mul_one, map_one, one_mul] at this
      simpa using this
    simp [dl, h1]
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [dl]
    · simp only [dl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, hd.1 a b]
      ring
  map_zero' := by simp [dl]
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [dl]
  commutes' r := by
    have h1 : d 1 = 0 := by
      have := hd.1 1 1
      simp only [mul_one, map_one, one_mul] at this
      simpa using this
    have : d (algebraMap O L r) = 0 := by rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp only [dl, this, AlgHom.commutes, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero] <;> rfl

theorem dualSolution_map_eq_map_dualHom {m : ℕ} {U : Type} [CommRing U] [Algebra O U] (f : 𝒰 O D.K m →ₐ[O] U) {s : Set (𝒰 O D.K m)}
    (d : 𝒰 O D.K m →ₗ[O] U) (hd : d ∈ Tan f s) :
    dualSolution ((uS O D.K m).map f) ((uS O D.K m).map d) = (uS O D.K m).map (dualHom f d hd) := rfl


section SubAny
open IsLocalRing Polynomial

theorem map_ringInverse {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {m : R} (hu : IsUnit m) :
    f (Ring.inverse m) = Ring.inverse (f m) := by
  have hfu : IsUnit (f m) := hu.map f
  refine (hfu.mul_left_inj).1 ?_
  rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one, Ring.inverse_mul_cancel _ hfu]

theorem minor_unit {m : ℕ} {R : Type} [CommRing R] [IsLocalRing R] {t : Fin m → R} (ht : ∀ j, t j ∈ maximalIdeal R)
    {g : El m R} (hg : ∀ a : ElementCoordinate m, a.val g ∈ maximalIdeal R) (j : Fin m) : IsUnit (minor t j g.y) := by
  by_contra hn
  have h0 : residue R (minor t j g.y) = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hn)
  have ht0 : (⇑(residue R) ∘ t) = 0 := funext fun j => (residue_eq_zero_iff _).2 (ht j)
  have hy : g.y.map (residue R) = 1 := by
    ext i l
    have := (residue_eq_zero_iff _).2 (hg (.y i l))
    simp only [ElementCoordinate.val, Matrix.sub_apply, map_sub] at this
    rw [Matrix.map_apply, sub_eq_zero.1 this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [map_minor, ht0, hy, minor_zero] at h0
  simp at h0

theorem map_submatrixElement_any {m c k : ℕ} {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] (f : R →+* R') {t : Fin m → R}
    (ht : ∀ j, t j ∈ maximalIdeal R) {g : El m R} (hg : ∀ a : ElementCoordinate m, a.val g ∈ maximalIdeal R) :
    El.map f (submatrixElement c k t g) = submatrixElement c k (f ∘ t) (El.map f g) := by
  refine El.ext rfl (funext fun j => ?_)
  simp only [El.map, submatrixElement, Function.comp_apply, map_mul]
  congr 1
  · simp only [blockParameter₂, apply_dite f, map_zero, Function.comp_apply]
  · split_ifs with h
    · rw [map_ringInverse f (minor_unit ht hg _), map_minor]
    · exact map_one f

theorem sub_map_any {m c k : ℕ} {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] (f : R →+* R')
    (P : Sol D.K m R) (hP : ∀ a, P.co a ∈ maximalIdeal R) : (P.sub c k).map f = (P.map f).sub c k := by
  have ht : ∀ j, P.t j ∈ maximalIdeal R := fun j => hP (.loc (.t j))
  have hc : ∀ v g (a : ElementCoordinate m), a.val (P.c v g) ∈ maximalIdeal R := fun v g a => hP (.loc (.c v g a))
  have hx : ∀ g (a : ElementCoordinate m), a.val (P.x g) ∈ maximalIdeal R := fun g a => hP (.x g a)
  have hj : ∀ v (a : ElementCoordinate m), a.val (P.j v) ∈ maximalIdeal R := fun v a => hP (.j v a)
  refine Sol.ext rfl rfl (Summands₂.map_blockParameter f _) (funext₂ fun v g => map_submatrixElement_any f ht (hc v g))
    (funext fun g => map_submatrixElement_any f ht (hx g)) (funext₂ fun v i => ?_) (funext fun v => map_submatrixElement_any f ht (hj v))
  simp only [Sol.map, Sol.sub, Loc.map, Function.comp_apply]
  rw [← coeff_map, map_modByMonic _ (Matrix.charpoly_monic _), Summands₂.map_poly, ← Matrix.charpoly_map, Matrix.map_sub _ (map_sub f),
    map_toMat, Summands₂.map_blockParameter, Matrix.map_one _ f.map_zero f.map_one, ← map_submatrixElement_any f ht (hx _), El.map_y]
end SubAny

theorem map_comp_summand_eq_sub {U : Type} [CommRing U] [Algebra O U] (C : Cut n) (f : 𝒰 O D.K n →ₐ[O] U) :
    (uS O D.K C.k).map (f.comp (C.constituentSubMap O D.K)) = ((uS O D.K n).map f).sub C.c C.k := by
  change ((uS O D.K C.k).map (C.constituentSubMap O D.K)).map f.toRingHom = _
  rw [map_subMap (Summands₂.cut_le C)]
  exact sub_map_any f.toRingHom _ Summands₂.universalSolution_coord_mem
theorem map_other {U : Type} [CommRing U] [Algebra O U] (C : Cut n) (f : 𝒰 O D.K n →ₐ[O] U) :
    (uS O D.K C.k').map (f.comp (C.other O D.K)) = { ((uS O D.K n).map f).sub C.c' C.k' with w := 0 } := by
  change ((uS O D.K C.k').map (C.other O D.K)).map f.toRingHom = _
  rw [Cut.map_other]
  have e := sub_map_any (c := C.c') (k := C.k') f.toRingHom _ (Summands₂.universalSolution_coord_mem (O := O) (D := D) (n := n))
  exact Sol.ext (map_zero f) (congrArg (fun P => P.δ) e) (congrArg (fun P => P.t) e) (congrArg (fun P => P.c) e)
    (congrArg (fun P => P.x) e) (congrArg (fun P => P.η) e) (congrArg (fun P => P.j) e)

theorem qB_coord_eq_iff_intervalBlock {k : Type} [Field k] (C : Cut n) (a : MatrixVectorAlgebra n k) (ψ : k) (c₁ : MatrixVectorAlgebra C.k k) (c₂ : MatrixVectorAlgebra C.k' k) :
    twoBlockCoordMap C (coord (a, ψ)) = twoBlockCoordMap C (coord (joinTwoBlocks C c₁ c₂, (0 : k))) ↔
      intervalBlock C.c C.k a = c₁ ∧ intervalBlock C.c' C.k' a = c₂ + ψ • (1 : MatrixVectorAlgebra C.k' k) := by
  have hs := C.sum
  have key : (C.c = 0 ∧ C.c' = C.k + 1 ∧ C.edge = C.k) ∨ (C.c = C.k' + 1 ∧ C.c' = 0 ∧ C.edge = C.k') := by
    cases h : C.first <;> simp [Cut.c, Cut.c', Cut.edge, h]
  have hsh : ∀ {m : ℕ} (c : ℕ) (i : Fin (m + 1)), c + m ≤ n → (sh c i : Fin (n + 1)).1 = c + i.1 := fun c i h => by
    simp only [sh, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hofn : ∀ {m : ℕ} (x : ℕ), x ≤ m → ((Fin.ofNat (m + 1) x : Fin (m + 1))).1 = x := fun x h => by
    simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hck : C.c + C.k ≤ n := by rcases key with h | h <;> omega
  have hck' : C.c' + C.k' ≤ n := by rcases key with h | h <;> omega
  have hours : ∀ x : Fin (n + 1), InCutBlock C x ↔ C.c ≤ x.1 ∧ x.1 ≤ C.c + C.k := fun x => Iff.rfl
  have jumpPattern_of_ne : ∀ x : Fin (n + 1), ¬ InCutBlock C x ↔ C.c' ≤ x.1 ∧ x.1 ≤ C.c' + C.k' := fun x => by
    rw [hours]; have := x.isLt; rcases key with h | h <;> omega
  have jy : ∀ i l, (joinTwoBlocks C c₁ c₂).y i l = if InCutBlock C i ∧ InCutBlock C l then c₁.y (Fin.ofNat _ (i.1 - C.c)) (Fin.ofNat _ (l.1 - C.c))
      else if ¬ InCutBlock C i ∧ ¬ InCutBlock C l then c₂.y (Fin.ofNat _ (i.1 - C.c')) (Fin.ofNat _ (l.1 - C.c')) else 0 := fun _ _ => rfl
  have ju : ∀ j : Fin n, (joinTwoBlocks C c₁ c₂).u j = if j.1 = C.edge then 0 else if InCutBlock C j.castSucc then
      (if h : j.1 - C.c < C.k then c₁.u ⟨j.1 - C.c, h⟩ else 0) else (if h : j.1 - C.c' < C.k' then c₂.u ⟨j.1 - C.c', h⟩ else 0) :=
    fun _ => rfl
  have bu : ∀ {m : ℕ} (c : ℕ) (b : MatrixVectorAlgebra n k) (j : Fin m) (h : c + j.1 < n), (intervalBlock c m b).u j = b.u ⟨c + j.1, h⟩ := fun c b j h => by
    simp only [intervalBlock, MatrixVectorAlgebra.mk_u, blockParameter₂, dif_pos h]
  have by' : ∀ {m : ℕ} (c : ℕ) (b : MatrixVectorAlgebra n k) (i l : Fin (m + 1)), (intervalBlock c m b).y i l = b.y (sh c i) (sh c l) := fun _ _ _ _ => rfl
  constructor
  · intro H
    have Hy : ∀ i l, (InCutBlock C i ↔ InCutBlock C l) → a.y i l - (if i = l ∧ ¬ InCutBlock C i then ψ else 0) = (joinTwoBlocks C c₁ c₂).y i l := by
      intro i l hil
      have := congrFun H (.inl ⟨(i, l), hil⟩)
      change a.y i l - (if i = l ∧ ¬ InCutBlock C i then ψ else 0) =
        (joinTwoBlocks C c₁ c₂).y i l - (if i = l ∧ ¬ InCutBlock C i then (0 : k) else 0) at this
      rw [this, ite_self, sub_zero]
    have Hu : ∀ j : Fin n, j.1 ≠ C.edge → a.u j = (joinTwoBlocks C c₁ c₂).u j := fun j hj =>
      congrFun H (.inr ⟨j, fun e => hj (congrArg Fin.val e)⟩)
    refine ⟨MatrixVectorAlgebra.ext ?_ fun j => ?_, MatrixVectorAlgebra.ext ?_ fun j => ?_⟩
    · ext i l
      have hi := hsh C.c i hck
      have hl := hsh C.c l hck
      have hoi : InCutBlock C (sh C.c i) := by rw [hours, hi]; omega
      have hol : InCutBlock C (sh C.c l) := by rw [hours, hl]; omega
      have := Hy _ _ (iff_of_true hoi hol)
      rw [if_neg (show ¬ (sh C.c i = sh C.c l ∧ ¬ InCutBlock C (sh C.c i)) from fun h => h.2 hoi), sub_zero, jy,
        if_pos (show InCutBlock C (sh C.c i) ∧ InCutBlock C (sh C.c l) from ⟨hoi, hol⟩)] at this
      rw [by', this]
      congr 1 <;> [congr 1; skip] <;> apply Fin.ext <;> rw [hofn _ (by omega)] <;> omega
    · have hj : C.c + j.1 < n := by rcases key with h | h <;> omega
      have hne : C.c + j.1 ≠ C.edge := by have := j.isLt; rcases key with h | h <;> omega
      have ho : InCutBlock C (Fin.castSucc (⟨C.c + j.1, hj⟩ : Fin n)) := by
        rw [hours]; simp only [Fin.val_castSucc]; have := j.isLt; omega
      have hlt : C.c + j.1 - C.c < C.k := by have := j.isLt; omega
      rw [bu C.c a j hj, Hu ⟨C.c + j.1, hj⟩ hne, ju]
      rw [if_neg (show ¬ ((⟨C.c + j.1, hj⟩ : Fin n).1 = C.edge) from hne), if_pos ho,
        dif_pos (show (⟨C.c + j.1, hj⟩ : Fin n).1 - C.c < C.k from hlt)]
      congr 1; ext; simp
    · ext i l
      have hi := hsh C.c' i hck'
      have hl := hsh C.c' l hck'
      have hoi : ¬ InCutBlock C (sh C.c' i) := by rw [jumpPattern_of_ne, hi]; omega
      have hol : ¬ InCutBlock C (sh C.c' l) := by rw [jumpPattern_of_ne, hl]; omega
      have := Hy _ _ (iff_of_false hoi hol)
      rw [jy, if_neg (show ¬ (InCutBlock C (sh C.c' i) ∧ InCutBlock C (sh C.c' l)) from fun h => hoi h.1),
        if_pos (show ¬ InCutBlock C (sh C.c' i) ∧ ¬ InCutBlock C (sh C.c' l) from ⟨hoi, hol⟩)] at this
      have e1 : (Fin.ofNat (C.k' + 1) ((sh C.c' i : Fin (n + 1)).1 - C.c')) = i := Fin.ext (by rw [hofn _ (by omega)]; omega)
      have e2 : (Fin.ofNat (C.k' + 1) ((sh C.c' l : Fin (n + 1)).1 - C.c')) = l := Fin.ext (by rw [hofn _ (by omega)]; omega)
      rw [e1, e2] at this
      rw [by', MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.smul_y, MatrixVectorAlgebra.one_y, Matrix.add_apply, Matrix.smul_apply, ← this]
      by_cases e : i = l
      · subst e; simp [hoi]
      · have : sh C.c' i ≠ (sh C.c' l : Fin (n + 1)) := fun h => e (Fin.ext (by have := congrArg Fin.val h; omega))
        simp [e, this]
    · have hj : C.c' + j.1 < n := by rcases key with h | h <;> omega
      have hne : C.c' + j.1 ≠ C.edge := by have := j.isLt; rcases key with h | h <;> omega
      have ho : ¬ InCutBlock C (Fin.castSucc (⟨C.c' + j.1, hj⟩ : Fin n)) := by
        rw [hours]; simp only [Fin.val_castSucc]; have := j.isLt; rcases key with h | h <;> omega
      have hlt : C.c' + j.1 - C.c' < C.k' := by have := j.isLt; omega
      rw [bu C.c' a j hj, Hu ⟨C.c' + j.1, hj⟩ hne, ju, MatrixVectorAlgebra.add_u, MatrixVectorAlgebra.smul_u, MatrixVectorAlgebra.one_u]
      rw [if_neg (show ¬ ((⟨C.c' + j.1, hj⟩ : Fin n).1 = C.edge) from hne), if_neg ho,
        dif_pos (show (⟨C.c' + j.1, hj⟩ : Fin n).1 - C.c' < C.k' from hlt)]
      simp
  · rintro ⟨H1, H2⟩
    funext b
    rcases b with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩
    · change a.y i l - (if i = l ∧ ¬ InCutBlock C i then ψ else 0) =
        (joinTwoBlocks C c₁ c₂).y i l - (if i = l ∧ ¬ InCutBlock C i then (0 : k) else 0)
      rw [ite_self, sub_zero, jy]
      by_cases hi : InCutBlock C i
      · have hl : InCutBlock C l := hil.1 hi
        have ei : sh C.c (Fin.ofNat (C.k + 1) (i.1 - C.c)) = i := Fin.ext (by
          rw [hsh _ _ hck, hofn _ (by rw [hours] at hi; omega)]; rw [hours] at hi; omega)
        have el : sh C.c (Fin.ofNat (C.k + 1) (l.1 - C.c)) = l := Fin.ext (by
          rw [hsh _ _ hck, hofn _ (by rw [hours] at hl; omega)]; rw [hours] at hl; omega)
        have := congrArg (fun x => x.y (Fin.ofNat (C.k + 1) (i.1 - C.c)) (Fin.ofNat (C.k + 1) (l.1 - C.c))) H1
        simp only [by', ei, el] at this
        rw [if_neg (show ¬ (i = l ∧ ¬ InCutBlock C i) from fun h => h.2 hi), sub_zero,
          if_pos (show InCutBlock C i ∧ InCutBlock C l from ⟨hi, hl⟩), this]
      · have hl : ¬ InCutBlock C l := fun h => hi (hil.2 h)
        have hi' := (jumpPattern_of_ne i).1 hi
        have hl' := (jumpPattern_of_ne l).1 hl
        have ei : sh C.c' (Fin.ofNat (C.k' + 1) (i.1 - C.c')) = i := Fin.ext (by rw [hsh _ _ hck', hofn _ (by omega)]; omega)
        have el : sh C.c' (Fin.ofNat (C.k' + 1) (l.1 - C.c')) = l := Fin.ext (by rw [hsh _ _ hck', hofn _ (by omega)]; omega)
        have := congrArg (fun x => x.y (Fin.ofNat (C.k' + 1) (i.1 - C.c')) (Fin.ofNat (C.k' + 1) (l.1 - C.c'))) H2
        simp only [by', ei, el, MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.smul_y, MatrixVectorAlgebra.one_y, Matrix.add_apply, Matrix.smul_apply] at this
        rw [if_neg (show ¬ (InCutBlock C i ∧ InCutBlock C l) from fun h => hi h.1),
          if_pos (show ¬ InCutBlock C i ∧ ¬ InCutBlock C l from ⟨hi, hl⟩), this]
        by_cases e : i = l
        · subst e; simp [hi]
        · have : (Fin.ofNat (C.k' + 1) (i.1 - C.c')) ≠ Fin.ofNat (C.k' + 1) (l.1 - C.c') := fun h =>
            e (by rw [← ei, ← el, h])
          simp [e, Matrix.one_apply_ne this]
    · change a.u j = (joinTwoBlocks C c₁ c₂).u j
      have hj' : j.1 ≠ C.edge := fun h => hj (Fin.ext h)
      rw [ju, if_neg hj']
      by_cases ho : InCutBlock C j.castSucc
      · rw [hours] at ho; simp only [Fin.val_castSucc] at ho
        have hlt : j.1 - C.c < C.k := by have := j.isLt; rcases key with h | h <;> omega
        rw [if_pos (by rw [hours]; simpa using ho), dif_pos hlt]
        have := congrArg (fun x => x.u ⟨j.1 - C.c, hlt⟩) H1
        rw [← this, bu C.c a _ (show C.c + (j.1 - C.c) < n by omega)]
        congr 1; ext; show j.1 = C.c + (j.1 - C.c); omega
      · have ho' : C.c' ≤ j.1 ∧ j.1 + 1 ≤ C.c' + C.k' := by
          rw [hours] at ho; simp only [Fin.val_castSucc] at ho; have := j.isLt; rcases key with h | h <;> omega
        have hlt : j.1 - C.c' < C.k' := by omega
        rw [if_neg ho, dif_pos hlt]
        have := congrArg (fun x => x.u ⟨j.1 - C.c', hlt⟩) H2
        simp only [MatrixVectorAlgebra.add_u, MatrixVectorAlgebra.smul_u, MatrixVectorAlgebra.one_u, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero] at this
        rw [← this, bu C.c' a _ (show C.c' + (j.1 - C.c') < n by omega)]
        congr 1; ext; show j.1 = C.c' + (j.1 - C.c'); omega

def hTwo [𝔶.IsPrime] (C : Cut n) (d₁ : 𝒰 O D.K C.k →ₗ[O] Kap 𝔶) (d₂ : 𝒰 O D.K C.k' →ₗ[O] Kap 𝔶) (g : D.K.G) : IxB C → Kap 𝔶 :=
  twoBlockCoordMap C (coord (joinTwoBlocks C (tangentCocycle ((uS O D.K C.k).map ((toKap 𝔶).comp (C.constituentSubMap O _))) ((uS O D.K C.k).map d₁) g)
    (tangentCocycle ((uS O D.K C.k').map ((toKap 𝔶).comp (C.other O _))) ((uS O D.K C.k').map d₂) g), (0 : Kap 𝔶)))

end ArtinAllFieldsProofs.BlockSelmerTransfer
