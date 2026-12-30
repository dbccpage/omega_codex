import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing

section dual
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B]

def dualHom (f : A →ₐ[O] B) (d : A →ₗ[O] B) {s : Set A} (hd : d ∈ Tan f s) : A →ₐ[O] DualNumber B where
  toFun r := TrivSqZeroExt.inl (f r) + TrivSqZeroExt.inr (d r)
  map_one' := by
    have : d 1 = 0 := by simpa using hd.1 1 1
    ext <;> simp [this]
  map_mul' x y := by
    ext
    · simp
    · simp [hd.1 x y]; ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by
    have h1 : d 1 = 0 := by simpa using hd.1 1 1
    have : d (algebraMap O A c) = 0 := by rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    ext <;> simp [this] <;> rfl

theorem dualHom_fst (f : A →ₐ[O] B) (d : A →ₗ[O] B) {s : Set A} (hd : d ∈ Tan f s) (r : A) :
    (dualHom f d hd r).fst = f r := by simp [dualHom]
theorem dualHom_snd (f : A →ₐ[O] B) (d : A →ₗ[O] B) {s : Set A} (hd : d ∈ Tan f s) (r : A) :
    (dualHom f d hd r).snd = d r := by simp [dualHom]
end dual

section blk
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem comp_subtuple {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c k : ℕ) (t : Fin n → R) :
    f ∘ blockParameter₂ c k t = blockParameter₂ c k (f ∘ t) := by
  funext j; simp only [Function.comp, blockParameter₂]; split_ifs <;> simp

theorem block_map {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (P : Loc D.K n R) (f : R →+* R') (b : ℕ) :
    (P.block D b).map f = (P.map f).block D b := by
  refine Blk.ext rfl rfl ?_
  funext v g
  simp only [Blk.map_c, Loc.block, Loc.map_c, El.map_y]
  split_ifs
  · rw [map_toMat, comp_subtuple]; rfl
  · rw [Matrix.transpose_map, map_toMat, comp_subtuple, Matrix.transpose_map]; rfl

theorem sh_zero (i : Fin (2 * D.b + 1)) : (sh 0 i : Fin (2 * D.b + 1)) = i := by
  ext; simp [sh]

theorem block_c {R : Type} [CommRing R] (P : Loc D.K (2 * D.b) R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) :
    (P.block D 0).c v g = if up v.1.1 then toMat P.t (P.c v g).y else Matrix.transpose (toMat P.t (Matrix.transpose (P.c v g).y)) := by
  have e2 : blockParameter₂ 0 (2 * D.b) P.t = P.t := funext fun j => by
    simp only [blockParameter₂, zero_add, j.2, dif_pos]
  have e1 : (P.c v g).y.submatrix (sh 0) (sh 0) = (P.c v g).y := by
    ext i k; simp [sh_zero]
  simp only [Loc.block, e1, e2]

theorem trace_toMat {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (y : Mat n R) : (toMat t y).trace = y.trace := by
  simp [Matrix.trace, toMat_apply]

theorem trace_block {R : Type} [CommRing R] (P : Loc D.K (2 * D.b) R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) :
    ((P.block D 0).c v g).trace = (P.c v g).y.trace := by
  rw [block_c]; split_ifs <;> simp [trace_toMat, Matrix.trace_transpose]

theorem trace_mat_eq {n : ℕ} {R : Type} [CommRing R] {S : D.K.Lev} {P : Sol D.K n R} (hs : IsSol S P) (v : WildPrime D.K) (g : Dec v.1)
    (hJ : IsUnit (toMat P.t (P.j v).y).det) : (P.mat g.1).trace = (P.c v g).y.trace := by
  have e := congrArg (fun x => toMat P.t (El.y x)) (hs.frame v g)
  simp only [groupMul_y_eq_algebraMul, toMat_orderMul] at e
  set J := toMat P.t (P.j v).y
  have hA : P.mat g.1 = J * toMat P.t (P.c v g).y * J⁻¹ := by
    rw [← e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]; rfl
  rw [hA, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul, trace_toMat]

theorem isUnit_det_frame {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] (t : Fin n → R) (J : El n R)
    (h : ∀ i k, (J.y - 1) i k ∈ maximalIdeal R) : IsUnit (toMat t J.y).det := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
  have : (IsLocalRing.residue R).mapMatrix (toMat t J.y) = 1 := by
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, map_mul]
    have hy : J.y i k = (J.y - 1) i k + (1 : Mat n R) i k := by simp
    rw [hy, map_add, (IsLocalRing.residue_eq_zero_iff _).2 (h i k), zero_add]
    by_cases e : i = k
    · subst e; simp
    · simp [Matrix.one_apply_ne e]
  rw [this, Matrix.det_one]; exact one_ne_zero

theorem isBlk_block {R : Type} [CommRing R] [Algebra O R] {S : D.K.Lev} {P : Sol D.K (2 * D.b) R} (hs : IsSol S P)
    (hw : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) (h : ℤ), (blk D 0).wt v i = some h → g.1.1 ∈ v.1.1.place.I →
      P.δ v g i = epow O g.1 h) : IsBlk O (P.toLoc.block D 0) := by
  refine ⟨fun v i => ?_, fun v g i h hh hI => ?_, fun v g h => ?_, fun v i k => ?_⟩
  · have := hs.toIsLoc.chr v.1 (sh 0 i)
    simpa only [Loc.block] using this
  · show P.δ v g (sh 0 i) = _
    rw [sh_zero]; exact hw v g i h hh hI
  · have m := (hs.toIsLoc.comp v.1).mul g h
    rw [block_c, block_c, block_c]
    split_ifs
    · rw [m, groupMul_y_eq_algebraMul, toMat_orderMul]
    · rw [m, groupMul_y_eq_algebraMul, orderMul_transpose, toMat_orderMul, Matrix.transpose_mul]
  · have hc := (hs.toIsLoc.comp v.1).cont (.y i k)
    by_cases hu : up v.1.1
    · refine ((IsCont.const (wt P.t i k)).mul (hc.add (IsCont.const ((1 : Mat (2 * D.b) R) i k)))).congr fun g => ?_
      simp only [block_c, hu, if_true, toMat_apply, ElementCoordinate.val, Matrix.sub_apply, sub_add_cancel]
    · refine ((IsCont.const (wt P.t k i)).mul (hc.add (IsCont.const ((1 : Mat (2 * D.b) R) i k)))).congr fun g => ?_
      simp only [block_c, hu, if_false, Bool.false_eq_true, Matrix.transpose_apply, toMat_apply, ElementCoordinate.val, Matrix.sub_apply,
        sub_add_cancel]
end blk

end ArtinAllFieldsProofs.DualNumberNormalField
