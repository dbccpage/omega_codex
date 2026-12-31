import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockReduction.Reduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalBlockTriangular
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient

section mat
variable {R : Type} [CommRing R] {n : ℕ}

def T (u : Bool) (y : Mat n R) : Prop := ∀ i k, Out u i k → y i k = 0

theorem omul_eq_mul_of_triangular {u : Bool} (t : Fin n → R) {y y' : Mat n R} (hy : T u y) (hy' : T u y') : triangularAlgebraMul t y y' = y * y' := by
  ext i k
  rw [orderMul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases a : Out u i m
  · simp [hy i m a]
  by_cases c : Out u m k
  · simp [hy' m k c]
  rw [cst_of_btw t (by cases u <;> simp [Out] at a c <;> omega), one_mul]

theorem toMat_tri {t : Fin n → R} {y : Mat n R} (hy : T true y) : toMat t y = y := by
  ext i k
  rw [toMat_apply]
  by_cases a : k < i
  · simp [hy i k (by simp [Out, a])]
  · rw [wt_of_le t (by omega), one_mul]

theorem triangular_submatrix {u : Bool} {c k : ℕ} (h : c + k ≤ n) {y : Mat n R} (hy : T u y) : T u (Summands₂.sm c k y) := fun i l o =>
  hy _ _ (by cases u <;> simp only [Out, Bool.false_eq_true, if_true, if_false] at o ⊢ <;> rw [Fin.lt_def, Summands₂.sh_val h, Summands₂.sh_val h] <;> omega)

theorem T_transpose {y : Mat n R} (hy : T false y) : T true y.transpose := fun i k o =>
  hy k i (by simpa [Out] using o)

theorem submatrix_mul_of_triangular {u : Bool} {c k : ℕ} (h : c + k ≤ n) {y y' : Mat n R} (hy : T u y) (hy' : T u y') :
    Summands₂.sm c k (y * y') = Summands₂.sm c k y * Summands₂.sm c k y' := by
  ext i l
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective _ (Summands₂.sh_inj h) _ _ (fun m hm => ?_) fun _ => rfl).symm
  by_cases a : c ≤ m.1
  · have : ¬ m.1 ≤ c + k := fun b => hm (Summands₂.sh_surj h m a b)
    cases u
    · rw [hy _ m (by simp only [Out, Bool.false_eq_true, if_false]; rw [Fin.lt_def, Summands₂.sh_val h]; omega), zero_mul]
    · rw [hy' m _ (by simp only [Out, if_true]; rw [Fin.lt_def, Summands₂.sh_val h]; omega), mul_zero]
  · cases u
    · rw [hy' m _ (by simp only [Out, Bool.false_eq_true, if_false]; rw [Fin.lt_def, Summands₂.sh_val h]; omega), mul_zero]
    · rw [hy _ m (by simp only [Out, if_true]; rw [Fin.lt_def, Summands₂.sh_val h]; omega), zero_mul]
end mat

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

section
variable {B : Type} [CommRing B] [Algebra O B] {P : Loc D.K n B}

theorem block_c_of_tri (h : b + 2 * D.b ≤ n) (v : DistinguishedWildPrimes D) (g) (hy : T (up v.1.1) (P.c v g).y) :
    (P.block D b).c v g = Summands₂.sm b (2 * D.b) (P.c v g).y := by
  simp only [Loc.block]
  split_ifs with u
  · rw [u] at hy; exact toMat_tri (triangular_submatrix h hy)
  · rw [Bool.not_eq_true] at u; rw [u] at hy
    rw [toMat_tri (T_transpose (triangular_submatrix h hy)), Matrix.transpose_transpose]

theorem isBlk_block (hP : IsLoc P) (h : b + 2 * D.b ≤ n) (E : ∀ r, (blk D b).Eqn O P r → r = 0) :
    IsBlk O (P.block D b) := by
  have tri (v : DistinguishedWildPrimes D) (g) : T (up v.1.1) (P.c v g).y := fun i k o => E _ (.tri v.1 g i k o)
  refine ⟨fun v i => hP.chr v.1 _, fun v g i hh hw hg => ?_, fun v g g' => ?_, fun v i k => ?_⟩
  · have hw' : (blk D b).wt v.1 (sh b i : Fin (n + 1)) = some hh := by
      rw [FlaggedLoci.blk_wt] at hw ⊢
      obtain ⟨⟨m, -, c⟩, e⟩ := hw
      rw [FlaggedLoci.sh_val i h]
      refine ⟨⟨m, by omega, by omega⟩, ?_⟩
      rw [← e]; push_cast; ring
    exact sub_eq_zero.1 (E _ (.wt v.1 g _ hh hw' hg))
  · rw [block_c_of_tri h v _ (tri v _), block_c_of_tri h v _ (tri v _), block_c_of_tri h v _ (tri v _), (hP.comp v.1).mul]
    simp only [groupLaw₂]
    rw [omul_eq_mul_of_triangular _ (tri v g) (tri v g'), submatrix_mul_of_triangular h (tri v g) (tri v g')]
  · have e (g) : (P.block D b).c v g i k = ElementCoordinate.val (P.c v.1 g) (.y (sh b i) (sh b k)) + (1 : Mat n B) (sh b i) (sh b k) := by
      rw [block_c_of_tri h v _ (tri v _)]; simp [ElementCoordinate.val]
    simp only [e]
    exact ((hP.comp v.1).cont _).add (.const _)
end

theorem map_blocks_le_of_nice {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (h : b + 2 * D.b ≤ n)
    (N : Nice ((blk D b).all O n S) 𝔭 𝔶) : (blks O D).map (blockMap O D n b) ≤ 𝔭 := by
  set J := (blk D b).all O n S
  have q := N.prime
  have : IsCNL (𝒰 O D.K n ⧸ J) := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) le_sup_left N.ge q
  have : IsLocalHom (mkₐ O J) := Summands₂.mk_local (ne_top_of_le_ne_top q.ne_top N.ge)
  let f := (mkₐ O J).comp (blockMap O D n b)
  have : IsLocalHom f := Rep.local_comp _ _
  have l1 : sols O n S ≤ J := le_sup_left
  have l2 : (blk D b).ideal O (uS O D.K n).toLoc ≤ J := le_sup_right
  have sol : IsSol S ((uS O D.K n).map (mkₐ O J)) := (sols_le_ker (mkₐ O J)).1 fun x m => by
    rw [RingHom.mem_ker]; exact eq_zero_iff_mem.2 (l1 m)
  have E : ∀ r, (blk D b).Eqn O ((uS O D.K n).toLoc.map (mkₐ O J)) r → r = 0 := fun r e => by
    have m : r ∈ ((blk D b).ideal O (uS O D.K n).toLoc).map (mkₐ O J) := by
      rw [Cond.map_ideal]; exact Ideal.subset_span e
    have : ((blk D b).ideal O (uS O D.K n).toLoc).map (mkₐ O J) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker]
      intro x hx
      rw [RingHom.mem_ker]; exact eq_zero_iff_mem.2 (l2 hx)
    rw [this] at m; exact m
  have hb : IsBlk O ((uB O D).map f) := by
    have e : (uB O D).map f = ((uS O D.K n).toLoc.map (mkₐ O J)).block D b := by
      have k := block_map (b := b) (uS O D.K n).toLoc (mkₐ O J).toRingHom
      rw [← map_blockMap (O := O) h] at k
      exact k.symm
    rw [e]; exact isBlk_block sol.toIsLoc h E
  have l := (blks_le_ker_iff_isBlk f).2 hb
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact N.ge (eq_zero_iff_mem.1 (l hx))
