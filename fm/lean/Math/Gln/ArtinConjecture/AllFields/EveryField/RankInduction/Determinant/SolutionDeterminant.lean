import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LocusDeterminant
open Gal IsLocalRing ArtinSoluble.CA
variable {p n b k : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {O R : Type} [CommRing O] [IsScal p O] [CommRing R]

theorem rev_top (P : Dat D.K n R) (v) : P.rev v (n + 1) = (P.Q v).eval (-1) := by
  rw [Dat.rev, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]; simp

theorem rev_dat (P : Sol D.K n R) (v) : (-1) ^ (n + 1) * P.dat.rev v (n + 1) = (P.mat (frob v.1)).det := by
  rw [rev_top, Summands₂.Q_dat, Matrix.eval_charpoly, map_neg, map_one, show ∀ M : Mat n R, -1 - (M - 1) = -M from fun _ => by abel, Matrix.det_neg]
  simp [← mul_assoc, ← mul_pow]

theorem det_mark [IsCNL R] {P : Sol D.K n R} (h : IsSol S P) (hp : (p : R) ∈ maximalIdeal R) (m : ∀ a, P.co a ∈ maximalIdeal R) {v : WildPrime D.K} {g : Dec v.1} {q}
    (e : (Mark.tame q 0 0).IsConjugateAtLevel S g) : (P.mat (frob q.1)).det = (toMat P.t (P.c v g).y).det := by
  let d : D.K.G →* R := ⟨⟨fun g => (P.mat g).det, by rw [Sol.mat, h.rep.one]; simp⟩, fun _ _ => by simp [Sol.mat, h.rep.mul, toMat_orderMul]⟩
  obtain ⟨x, e⟩ := e
  have a : d.toHomUnits (g.1⁻¹ * (x * (Mark.tame q 0 0).el * x⁻¹)) = 1 := Units.ext <| by
    rw [MonoidHom.coe_toHomUnits, show ∀ g, d g = (toMat P.t (P.x g).y).det from fun _ => rfl, h.pKer hp m e]; simp
  simp only [Mark.el, zero_add, pow_one, pow_zero, mul_one, map_mul, map_inv, mul_inv_cancel_comm, inv_mul_eq_one] at a
  have u : IsUnit (toMat P.t (P.j v).y).det := by
    have : (P.j v).y.map (residue R) = (1 : Mat n R).map (residue R) := Matrix.ext fun i k => Ideal.Quotient.eq.2 (m (.j v (.y i k)))
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, this]; simp
  have := congrArg (fun x => (toMat P.t x.y).det) (h.frame v g)
  simp only [groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul] at this
  exact (congrArg Units.val a).symm.trans (u.mul_right_cancel (this.trans (mul_comm ..)))

open scoped ArtinAllFields.EF.RankInduction₂.Rep in
theorem data_rev {v : WildPrime D.K} {g : Dec v.1} {q} (e : (Mark.tame q 0 0).IsConjugateAtLevel S g) (f : 𝒰 O D.K n →+* R) (k : sols O n S ≤ RingHom.ker f) :
    (-1) ^ (n + 1) * f (data O _ n ((uT O _ n).rev q (n + 1))) = (toMat (f ∘ (uS O D.K n).t) (((uS O _ n).c v g).y.map f)).det := by
  have (R : Type) [CommRing R] (f : 𝒰 O D.K n →+* R) :
      (-1) ^ (n + 1) * data O _ n ((uT O _ n).rev q (n + 1)) - (toMat (uS O D.K n).t ((uS O _ n).c v g).y).det ∈ RingHom.ker f ↔
      (-1) ^ (n + 1) * f (data O _ n ((uT O _ n).rev q (n + 1))) = (toMat (f ∘ (uS O D.K n).t) (((uS O _ n).c v g).y.map f)).det := by
    rw [RingHom.sub_mem_ker_iff, map_mul, map_pow, map_neg, map_one, f.map_det, RingHom.mapMatrix_apply, map_toMat]
  refine (this R f).1 (k (Ideal.mk_ker.le ((this _ _).2 ?_)))
  have l := IsLocalHom.of_surjective (Ideal.Quotient.mk (sols O n S)) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mkₐ O (sols O n S)) := ⟨l.1⟩
  have s : IsSol S ((uS O _ n).map (Ideal.Quotient.mk (sols O n S))) := (sols_le_ker (Ideal.Quotient.mkₐ O (sols O n S))).1 Ideal.mk_ker.ge
  generalize Ideal.Quotient.mk (sols O n S) = π at l s
  refine .trans ?_ (det_mark s ?_ (fun a => ?_) e)
  · rw [← rev_dat, Sol.dat_map, ← map_data]
    exact congrArg _ (Fr.map_rev (π.comp (data O _ n).toRingHom) (fun _ => rfl) _)
  · exact map_natCast π p ▸ map_nonunit π _ (Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem))
  · rw [Rep.sol_co_map]; exact map_nonunit π _ (Rep.universalSolution_coord_mem_maximalIdeal a)

theorem det_transpose (t : Fin n → R) (y : Mat n R) : (toMat t y.transpose).det = (toMat t y).det := by
  rw [← (toMat t y).det_transpose, Matrix.det_apply, Matrix.det_apply]
  refine Fintype.sum_congr _ _ fun σ => ?_
  simp only [Matrix.transpose_apply, toMat_apply, Finset.prod_mul_distrib, wt, ← pow_boole]
  congr 2
  refine Finset.prod_comm.trans (.trans (Fintype.prod_congr _ _ fun j => ?_) Finset.prod_comm)
  simp only [Finset.prod_pow_eq_pow_sum]
  refine congrArg _ (add_right_cancel (.trans ?_ (congrArg (_ + ·) (Equiv.sum_comp σ fun i => if i.1 ≤ j then 0 else 1))))
  simp only [← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun i => by split_ifs <;> omega

theorem det_block (h : b + k ≤ n) (M : Mat n R) (d : Fin (n + 1) → R) (z : ∀ i j : Fin (n + 1), j < i → j < b ∨ b + k < i → M i j = 0)
    (e : ∀ i : Fin (n + 1), ¬ (b ≤ i ∧ i ≤ b + k) → M i i = d i) : M.det * ∏ i : Fin (k + 1), d (sh b i) = (Summands₂.sm b k M).det * ∏ i, d i := by
  let P (i : Fin (n + 1)) := b ≤ i ∧ i ≤ b + k
  let l (i : Fin (n + 1)) : ℕ := if P i then b else i
  let M' : Mat n R := .of fun i j => if l i = l j then M i j else 0
  have a : M.det = M'.det := by
    rw [Matrix.BlockTriangular.det (M := M) (b := l) fun i j o => z i j (by grind) (by grind), Matrix.BlockTriangular.det (M := M') (b := l) fun i j o => if_neg o.ne']
    exact Finset.prod_congr rfl fun _ _ => congrArg _ (Matrix.ext fun i j => (if_pos (i.2.trans j.2.symm)).symm)
  have m (i : Fin (k + 1)) : P (sh b i) := by simp only [P, Summands₂.sh_val h]; omega
  let s : Fin (k + 1) ≃ {i // P i} := .ofBijective (fun i => ⟨_, m i⟩)
    ⟨fun _ _ e => Summands₂.sh_inj h (congrArg Subtype.val e), fun i => (Summands₂.sh_surj h i i.2.1 i.2.2).imp fun _ e => Subtype.ext e⟩
  rw [a, M'.twoBlockTriangular_det P fun i _ j _ => if_neg (by grind), ← Fintype.prod_subtype_mul_prod_subtype P d, ← s.prod_comp, mul_right_comm, mul_assoc,
    ← Matrix.det_submatrix_equiv_self s]
  refine congrArg₂ _ (congrArg _ (Matrix.ext fun i j => if_pos ((if_pos (m i)).trans (if_pos (m j)).symm))) (congrArg _ ?_)
  rw [← Matrix.det_diagonal]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  obtain rfl | ne := eq_or_ne i j
  · rw [Matrix.diagonal_apply_eq]; exact (if_pos rfl).trans (e _ i.2)
  · rw [Matrix.diagonal_apply_ne _ ne]; exact if_neg (by simpa only [l, if_neg i.2, if_neg j.2, Fin.val_inj, Subtype.val_inj])

theorem det_mul_prod_eq_block_det_mul_prod {A : Type} [CommRing A] (h : b + 2 * D.b ≤ n) (P : Loc D.K n A) (f : A →+* R) (z : ∀ r, BlockTri D b P r → f r = 0) (v : DistinguishedWildPrimes D) (g) :
    (toMat (f ∘ P.t) ((P.c v g).y.map f)).det * ∏ i, f ((P.block D b).δ v g i) = f ((P.block D b).c v g).det * ∏ i, f (P.δ v g i) := by
  have no (i : ℕ) (o : ¬ (b ≤ i ∧ i ≤ b + 2 * D.b)) : (blk D b).wt v i = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => by
    have := (FlaggedLoci.blk_wt.1 e).1.2; omega
  have key (y : Mat n A) (a : ∀ i j : Fin (n + 1), j < i → (blk D b).wt v j = none ∨ (blk D b).wt v i = none → f (y i j) = 0) (d : ∀ i, y i i = (P.c v g).y i i) :
      f (toMat P.t y).det * ∏ i, f ((P.block D b).δ v g i) = f (toMat (blockParameter₂ b _ P.t) (Summands₂.sm b (2 * D.b) y)).det * ∏ i, f (P.δ v g i) := by
    rw [Summands₂.toMat_sub h, f.map_det, f.map_det]
    refine det_block h ((toMat P.t y).map f) (fun i => f (P.δ v g i)) (fun i j l o => ?_) fun i o => ?_
    · simp [toMat_apply, a i j l (o.imp (fun _ => no _ (by omega)) fun _ => no _ (by omega))]
    · rw [Matrix.map_apply, toMat_apply, wt, Fintype.prod_eq_one _ fun _ => if_neg (by omega), one_mul, d, ← sub_eq_zero, ← map_sub]
      exact z _ (.chr _ _ _ (no _ o))
  rw [← map_toMat, ← RingHom.mapMatrix_apply, ← f.map_det]
  simp only [Loc.block]
  split_ifs with u
  · exact key _ (fun i j l o => z _ (.tri _ _ _ _ (by simpa [Out, u]) o.symm)) fun _ => rfl
  · rw [Matrix.det_transpose, ← det_transpose]
    exact key (P.c v g).y.transpose (fun i j l o => z _ (.tri _ _ _ _ (by simpa [Out, u]) o)) fun _ => rfl

end ArtinAllFields.EF.RankInduction₂.LocusDeterminant
