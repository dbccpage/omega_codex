import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.Blocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints.ErasedPointMembership
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Matrix Finset ArtinAllFieldsProofs.DecompositionCharFormalGroup ArtinAllFieldsProofs.LocalBlockTriangular

theorem det_tri {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (f : ι → ℤ) {M M' : Matrix ι ι R}
    (h : BlockTriangular M f) (h' : BlockTriangular M' f) (e : ∀ i k, f i = f k → M i k = M' i k) : M.det = M'.det := by
  rw [h.det, h'.det]
  refine Finset.prod_congr rfl fun a _ => congrArg Matrix.det ?_
  ext i k
  exact e _ _ (i.2.trans k.2.symm)

section
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (f : Fin (n + 1) → ℤ)

def er (y : Mat n R) : Mat n R := Matrix.of fun i k => if f i = f k then y i k else 0

variable {f} {y y' : Mat n R}

theorem term {a m c : ℤ} (u w : R) (hu : m < a → u = 0) (hw : c < m → w = 0) (e : a = c) :
    (if a = m then u else 0) * (if m = c then w else 0) = u * w := by
  rcases lt_trichotomy m a with k | k | k
  · simp [hu k]
  · rw [if_pos k.symm, if_pos (k.trans e)]
  · simp [hw (e ▸ k)]

theorem blockTriangular_erase : BlockTriangular (er f y) f := fun i k h => if_neg h.ne'

theorem omul_erase (hy : BlockTriangular y f) (hy' : BlockTriangular y' f) :
    triangularAlgebraMul t (er f y) (er f y') = er f (triangularAlgebraMul t y y') := by
  ext i k
  simp only [triangularAlgebraMul, er, Matrix.of_apply]
  split_ifs with e
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, mul_assoc, term (y i m) (y' m k) (fun h => hy h) (fun h => hy' h) e]
  · refine (Finset.sum_eq_zero fun m _ => ?_).trans rfl
    by_cases a : f i = f m
    · rw [if_neg (fun c : f m = f k => e (a.trans c)), mul_zero]
    · rw [if_neg a, mul_zero, zero_mul]

variable (j : Fin n)

theorem blk_tri (hy : BlockTriangular y f) : BlockTriangular (Gal.blk t j y) (fun i => f i.1) := fun i k h => by
  simp [Gal.blk, toMat_apply, hy h]

theorem block_erase_of_eq {i k : {i : Fin (n + 1) // j.1 < i.1}} (e : f i.1 = f k.1) : Gal.blk t j (er f y) i k = Gal.blk t j y i k := by
  simp [Gal.blk, toMat_apply, er, e]

theorem minor_erase (hy : BlockTriangular y f) : minor t j (er f y) = minor t j y :=
  det_tri _ (blk_tri t j blockTriangular_erase) (blk_tri t j hy) fun _ _ e => block_erase_of_eq t j e

theorem defect_erase (hy : BlockTriangular y f) (hy' : BlockTriangular y' f) :
    defect t j (er f y) (er f y') = defect t j y y' := by
  have cr {z z' : Mat n R} (hz : BlockTriangular z f) (hz' : BlockTriangular z' f) :
      BlockTriangular (cross t j z z') (fun i => f i.1) := fun i k h => by
    simp only [cross, Matrix.of_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases lt_or_ge (f m.1) (f i.1) with a | a
    · simp [hz a]
    · simp [hz' (lt_of_lt_of_le h a)]
  have bl {z z' : Mat n R} (hz : BlockTriangular z f) (hz' : BlockTriangular z' f) :
      BlockTriangular (Gal.blk t j z * Gal.blk t j z') (fun i => f i.1) := (blk_tri t j hz).mul (blk_tri t j hz')
  have T {z z' : Mat n R} (hz : BlockTriangular z f) (hz' : BlockTriangular z' f) : BlockTriangular
      (Matrix.of fun i k => Polynomial.C ((Gal.blk t j z * Gal.blk t j z') i k) +
        Polynomial.X * Polynomial.C (cross t j z z' i k)) (fun i => f i.1) := fun i k h => by
    simp [bl hz hz' h, cr hz hz' h]
  unfold defect detDifferenceQuotient
  rw [det_tri _ (T blockTriangular_erase blockTriangular_erase) (T hy hy')]
  intro i k e
  simp only [Matrix.of_apply]
  congr 3
  · simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← term (Gal.blk t j y i m) (Gal.blk t j y' m k) (fun h => blk_tri t j hy h) (fun h => blk_tri t j hy' h) e]
    simp only [Gal.blk, toMat_apply, er, Matrix.of_apply, mul_ite, mul_zero]
  · simp only [cross, Matrix.of_apply, er]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, mul_assoc, term (y i.1 m.1) (y' m.1 k.1) (fun h => hy h) (fun h => hy' h) e]

theorem det_toMat_erase (hy : BlockTriangular y f) : (toMat t (er f y)).det = (toMat t y).det :=
  det_tri f (fun i k h => by simp [toMat_apply, blockTriangular_erase h]) (fun i k h => by simp [toMat_apply, hy h])
    fun i k e => by simp [toMat_apply, er, e]

theorem erase_one : er f (1 : Mat n R) = 1 := by
  ext i k; rcases eq_or_ne i k with rfl | h <;> simp [er, *]
end

section
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n b : ℕ}

open Classical in
def cls (D : Setting p) (b : ℕ) (v : WildPrime D.K) (i : Fin (n + 1)) : ℤ :=
  (if up v.1 then 1 else -1) * (if IsInsideBlock D b v i then (b : ℤ) else (i.1 : ℤ))

theorem cls_eq_iff {v : WildPrime D.K} {i k : Fin (n + 1)} : cls D b v i = cls D b v k ↔ ¬ Across (Zer D b v) i k := by
  rw [across_iff, Fin.ne_iff_vne]
  by_cases hv : v ∈ DistinguishedWildPrimes D <;> simp only [cls, IsInsideBlock, hv, true_and, false_and, if_false, not_false_eq_true, and_true] <;>
    split_ifs <;> omega

variable {R : Type} [CommRing R] {P : Loc D.K n R}

theorem tri (hB : ∀ r, BlockTri D b P r → r = 0) (v : WildPrime D.K) (g : Dec v.1) :
    BlockTriangular (P.c v g).y (cls D b v) := fun i k h => by
  refine hB _ (.tri v g i k ?_ ?_)
  · show if _ then _ else _
    rw [Fin.lt_def, Fin.lt_def]
    by_cases hv : v ∈ DistinguishedWildPrimes D <;> simp only [cls, IsInsideBlock, hv, true_and, false_and, if_false] at h <;>
      split_ifs at h ⊢ <;> omega
  · rw [wt_none_iff, wt_none_iff]
    by_contra o
    push Not at o
    simp [cls, o.1, o.2] at h

variable (b P) in
open Classical in
def ErasedLocalData : Loc D.K n R := { P with c := fun v g => ⟨.of fun i k => if Across (Zer D b v) i k then 0 else (P.c v g).y i k, (P.c v g).e⟩ }

theorem erasedPoint_c (v : WildPrime D.K) (g : Dec v.1) : (ErasedLocalData b P).c v g = ⟨er (cls D b v) (P.c v g).y, (P.c v g).e⟩ := by
  simp only [ErasedLocalData]
  congr 1
  ext i k
  by_cases a : Across (Zer D b v) i k <;> simp [er, a, cls_eq_iff]

theorem isLoc_erasedLocalData [IsCNL R] (hP : IsLoc P) (hB : ∀ r, BlockTri D b P r → r = 0) : IsLoc (ErasedLocalData b P) := by
  refine ⟨hP.chr, fun v => ⟨?_, fun g g' => ?_, ?_⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩
  · rw [erasedPoint_c, (hP.comp v).one]
    refine El.ext erase_one rfl
  · rw [erasedPoint_c, erasedPoint_c, erasedPoint_c, (hP.comp v).mul g g']
    refine El.ext (omul_erase _ (tri hB v g) (tri hB v g')).symm (funext fun j => ?_)
    show _ = defect P.t j _ _ + _ + _ - _
    simp only [groupLaw₂, defect_erase _ j (tri hB v g) (tri hB v g'), minor_erase _ j (tri hB v g), minor_erase _ j (tri hB v g')]
    rfl
  · have H := isCont_coord_val_iff.1 (hP.comp v).cont
    refine isCont_coord_val_iff.2 ⟨fun i k => ?_, fun j => ?_⟩
    · simp only [erasedPoint_c, er, Matrix.of_apply]
      split_ifs
      · exact H.1 i k
      · exact IsContinuousModMaximalIdealPow.const _
    · simpa only [erasedPoint_c] using H.2 j
  · rw [erasedPoint_c]
    exact (det_toMat_erase _ (tri hB v g)).trans (hP.tors v g hg).1
  · rw [erasedPoint_c]
    have := (hP.tors v g hg).2 j
    show minor P.t j _ - _ = 1
    rw [minor_erase _ j (tri hB v g)]
    exact this

variable {O : Type} [CommRing O] [IsScal p O]

theorem erase_map : (uL O D.K n).map (erase O n (Zer D b)) = ErasedLocalData b (uL O D.K n) := by
  classical
  have X (a : LCo D.K n) : (uL O D.K n).co a = Ser.X O a := by rw [uL, Rep.loc_co_of]
  have mem : ∀ a, (ErasedLocalData b (uL O D.K n)).co a ∈ maximalIdeal (𝕃 O D.K n) := by
    rintro (a | j | ⟨v, g, ⟨i, k⟩ | j⟩)
    · exact X (.par a) ▸ Ser.X_mem _
    · exact X (.t j) ▸ Ser.X_mem _
    · by_cases hik : Across (Zer D b v) i k
      · have : i ≠ k := (across_iff.1 hik).1
        simp [ErasedLocalData, Loc.co, ElementCoordinate.val, hik, this]
      · have := X (.c v g (.y i k)) ▸ Ser.X_mem (LCo.c v g (.y i k))
        simpa [ErasedLocalData, Loc.co, ElementCoordinate.val, hik] using this
    · exact X (.c v g (.e j)) ▸ Ser.X_mem _
  have e2 : (uL O D.K n).map (erase O n (Zer D b)) = ErasedLocalData b (uL O D.K n) := Loc.map_hom mem
  exact e2

theorem le_comap (h : b + 2 * D.b ≤ n) {Zt : Set ℕ} {𝔮 : Ideal (𝕃 O D.K n)} (hq : Pt O D n b Zt 𝔮) :
    K0 O D n b Zt ≤ 𝔮.comap (erase O n (Zer D b)) := by
  classical
  have : Nontrivial (𝕃 O D.K n ⧸ 𝔮) := Ideal.Quotient.nontrivial_iff.2 hq.prime.ne_top
  have : IsCNL (𝕃 O D.K n ⧸ 𝔮) := Smo.isCompleteNoetherianLocal_quotient_of_le ((le_sup_left : locs O D.K n ≤ _).trans hq.le) le_rfl hq.prime
  set f := Ideal.Quotient.mkₐ O 𝔮
  have : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom Ideal.Quotient.mk_surjective).1⟩
  have : IsLocalHom (f.comp (erase O n (Zer D b))) := Rep.local_comp f _
  have e2 := erase_map (O := O) (n := n) (b := b) (D := D)
  have l0 : locs O D.K n ⊔ blockTriangularLocalIdeal O D n b Zt ≤ RingHom.ker f := hq.le.trans (Ideal.mk_ker (I := 𝔮)).ge
  have l1 := sup_le_iff.1 l0
  have hP := (locs_le_ker_iff_isLoc f).1 l1.1
  have hB : ∀ r, BlockTri D b ((uL O D.K n).map f) r → r = 0 := fun r hr => by
    have := Ideal.map_mono (f := f) (((le_sup_left.trans le_sup_left).trans l1.2) : blockTriIdeal O D n b ≤ _)
    rw [blockTriIdeal, map_blockTri, Ideal.map_eq_bot_iff_le_ker (f := f) |>.2 le_rfl] at this
    exact Ideal.mem_bot.1 (this (Ideal.subset_span hr))
  refine sup_le (sup_le ?_ (sup_le (sup_le ?_ ?_) ?_)) ?_
  · refine ((locs_le_ker_iff_isLoc (f.comp (erase O n (Zer D b)))).2 ?_).trans fun x hx => Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
    convert isLoc_erasedLocalData hP hB using 1
    show ((uL O D.K n).map (erase O n (Zer D b))).map f = _
    rw [e2]
    ext <;> first | rfl | simp [ErasedLocalData, Loc.map, El.map, apply_ite f]
  · refine Ideal.span_le.2 fun r hr => ?_
    have k : erase O n (Zer D b) r = r ∨ erase O n (Zer D b) r = 0 := by
      cases hr with
      | tri v g i k _ _ =>
        rw [show erase O n (Zer D b) ((uL O D.K n).c v g |>.y i k) = _ from congrArg (fun L => (L.c v g).y i k) e2]
        by_cases hik : Across (Zer D b v) i k <;> simp [ErasedLocalData, hik]
      | chr v g i _ =>
        left
        rw [map_sub, show erase O n (Zer D b) ((uL O D.K n).c v g |>.y i i) = _ from congrArg (fun L => (L.c v g).y i i) e2,
          show erase O n (Zer D b) ((uL O D.K n).δ v g i) = _ from congrArg (fun L => L.δ v g i) e2]
        simp [ErasedLocalData, show ¬ Across (Zer D b v) i i from fun a => (across_iff.1 a).1 rfl]
      | tors v g j _ _ => exact .inl (congrArg (fun L => (L.c v g).e j) e2)
    rcases k with k | k
    · show erase O n (Zer D b) r ∈ 𝔮
      rw [k]; exact (le_sup_left.trans (le_sup_left.trans (le_sup_right.trans hq.le))) (Ideal.subset_span hr)
    · show erase O n (Zer D b) r ∈ 𝔮
      rw [k]; exact zero_mem _
  · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    show erase O n (Zer D b) (gL O D n b x) ∈ 𝔮
    rw [← AlgHom.comp_apply, erase_gL h]
    exact (le_sup_right.trans (le_sup_left.trans (le_sup_right.trans hq.le))) (Ideal.mem_map_of_mem _ hx)
  · refine Ideal.span_le.2 ?_
    rintro r ⟨j, hj, rfl⟩
    show erase O n (Zer D b) ((uL O D.K n).t j) ∈ 𝔮
    rw [show erase O n (Zer D b) ((uL O D.K n).t j) = _ from congrArg (fun L => L.t j) e2]
    exact (le_sup_right.trans (le_sup_right.trans hq.le)) (Ideal.subset_span ⟨j, hj, rfl⟩)
  · refine Ideal.span_le.2 ?_
    rintro r ⟨v, g, i, k, a, rfl⟩
    show erase O n (Zer D b) _ ∈ 𝔮
    rw [show erase O n (Zer D b) ((uL O D.K n).c v g |>.y i k) = _ from congrArg (fun L => (L.c v g).y i k) e2]
    simp [ErasedLocalData, a]
end
end ArtinAllFieldsProofs.BlockDiagonalPoints.ErasedPointMembership
