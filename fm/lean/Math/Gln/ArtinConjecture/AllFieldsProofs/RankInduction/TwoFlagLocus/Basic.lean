import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwoFlags
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothAdjoinEquations
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Ideal.Quotient
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {𝔶 𝔭 : Ideal (𝒰 O D.K n)} {R R' : Type} [CommRing R] [CommRing R'] {b B c k : ℕ}

theorem sat_sat {U : Type} [CommRing U] {I P : Ideal U} (q : P.IsPrime) : sat (sat I P) P ≤ sat I P :=
  fun _ m => let ⟨_, hu, a⟩ := (mem_sat q).1 m; Smo.sat_cancel (pr := q) hu a

theorem wt_none {v : WildPrime D.K} {b i : ℕ} : (RankInduction₂.blk D b).wt v i = none ↔ ¬ (v ∈ DistinguishedWildPrimes D ∧ b ≤ i ∧ i < b + (2 * D.b + 1)) := by
  refine ⟨fun e a => ?_, fun a => ?_⟩
  · have := FlaggedLoci.blk_wt.2 ⟨a, rfl⟩
    rw [e] at this
    exact absurd this (by simp)
  · cases e : (RankInduction₂.blk D b).wt v i with
    | none => rfl
    | some x => exact absurd (FlaggedLoci.blk_wt.1 e).1 a

theorem blk_ideal_le [Algebra O R] {𝔠 : Cond D.K} (hw : 𝔠.wt = (RankInduction₂.blk D b).wt) (P : Loc D.K n R) :
    (RankInduction₂.blk D b).ideal O P ≤ 𝔠.ideal O P := by
  refine Ideal.span_le.2 fun r e => ?_
  have m {r} (e : 𝔠.Eqn O P r) := e.mem
  cases e with
  | w => exact m .w
  | tri v g i k a => exact m (.tri v g i k a)
  | chr v g i => exact m (.chr v g i)
  | tors v g j a => exact m (.tors v g j a)
  | wt v g i h a c => exact m (.wt v g i h (hw ▸ a) c)
  | zero j a => exact a.elim
  | cut v g i k a => exact absurd a (by simp [RankInduction₂.blk, Across])
  | half v g i k a c => exact a.elim
  | tie v g i k a => exact a.elim
  | modp x a c => exact a.elim

theorem all_mono {𝔠 𝔠' : Cond D.K} (l : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔠'.ideal O (uS O D.K n).toLoc) :
    𝔠.all O n S ≤ 𝔠'.all O n S ∧ 𝔠.diag.all O n S ≤ 𝔠'.diag.all O n S :=
  ⟨sup_le_sup_left l _, sup_le_sup_left (by rw [FlaggedLoci.diag_ideal, FlaggedLoci.diag_ideal]; exact sup_le_sup_right l _) _⟩

theorem locus_le (U : IsUnobstructed₃ 𝔶 S) {𝔠 𝔠' : Cond D.K} (a : 𝔠.At 𝔶) (a' : 𝔠'.At 𝔶)
    (l : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔠'.ideal O (uS O D.K n).toLoc) : 𝔠.locus 𝔶 S ≤ 𝔠'.locus 𝔶 S := by
  obtain ⟨l₁, l₂⟩ := all_mono (S := S) l
  have N := U.nice_diag a'
  have M : Nice (𝔠.all O n S) _ 𝔶 := { N with ge := l₁.trans N.ge }
  have N₀ := U.nice_diag a
  have e := (U.regAt_all a M).sat_eq N₀.prime N₀.ge (sat_mono l₂ le_rfl)
  rw [Cond.locus, Cond.locus, e]
  exact sat_mono l₁ le_rfl

theorem blockTriangular_le_all {𝔠 : Cond D.K} : blockTriangularIdeal O D n b S ≤ 𝔠.all O n S := by
  refine sup_le le_sup_left (Ideal.span_le.2 fun r e => Ideal.mem_sup_right ?_)
  cases e with
  | tri v g i k o _ => exact (Cond.Eqn.tri v g i k o).mem
  | chr v g i _ => exact (Cond.Eqn.chr v g i).mem
  | tors v g j a _ => exact (Cond.Eqn.tors v g j a).mem

theorem blockTri_map (f : R →+* R') {P : Loc D.K n R} {r} (h : BlockTri D b P r) : BlockTri D b (P.map f) (f r) := by
  cases h with
  | tri v g i k o w => exact (BlockTri.tri v g i k o w : BlockTri D b (P.map f) _)
  | chr v g i w =>
    rw [map_sub]
    exact (BlockTri.chr v g i w : BlockTri D b (P.map f) _)
  | tors v g j a w => exact (BlockTri.tors v g j a w : BlockTri D b (P.map f) _)

theorem blockTri_w {P : Loc D.K n R} (w : R) {x} (h : BlockTri D b P x) : BlockTri D b { P with w := w } x := by
  cases h with
  | tri v g i k o a => exact (BlockTri.tri v g i k o a : BlockTri D b { P with w := w } _)
  | chr v g i a => exact (BlockTri.chr v g i a : BlockTri D b { P with w := w } _)
  | tors v g j a c => exact (BlockTri.tors v g j a c : BlockTri D b { P with w := w } _)

theorem tri_sub (h : c + k ≤ n) (hw : ∀ v, ∀ i ≤ k, (RankInduction₂.blk D b).wt v i = none → (RankInduction₂.blk D B).wt v (c + i) = none)
    {P : Loc D.K n R} {r} (e : BlockTri D b (P.sub c k) r) : r ∈ Ideal.span {r | BlockTri D B P r} := by
  have w {v} (i : Fin (k + 1)) (a : (RankInduction₂.blk D b).wt v i = none) : (RankInduction₂.blk D B).wt v (sh c i : Fin (n + 1)) = none := by
    rw [Summands₂.sh_val h]; exact hw v i i.is_le a
  cases e with
  | tri v g i l o a =>
    exact Ideal.subset_span (BlockTri.tri v g (sh c i) (sh c l)
      (by simpa only [Out, Fin.lt_def, Summands₂.sh_val h, add_lt_add_iff_left] using o) (a.imp (w i) (w l)))
  | chr v g i a => exact Ideal.subset_span (BlockTri.chr v g (sh c i) (w i a))
  | tors v g j a ha =>
    refine Ideal.mul_mem_right _ _ ?_
    rw [Summands₂.blockParameter_eq h]
    refine Ideal.subset_span (BlockTri.tors v g (Summands₂.ed h j) a (ha.imp (fun e => hw v j (by omega) e) fun e => ?_))
    have := hw v (j + 1) (by omega) e
    rwa [← Nat.add_assoc] at this

theorem block_map (f : R →+* R') (P : Loc D.K n R) : (P.block D b).map f = (P.map f).block D b := by
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  simp only [Blk.map, Loc.block, Loc.map]
  split_ifs <;> simp [map_toMat, Summands₂.map_blockParameter, Matrix.transpose_map, Matrix.submatrix_map, map_toMat, Matrix.transpose_submatrix] <;> rfl

theorem block_sub (h' : b + 2 * D.b ≤ k) (P : Loc D.K n R) : (P.sub c k).block D b = P.block D (c + b) := by
  refine Blk.ext rfl (funext₂ fun v g => funext fun i => ?_) (funext₂ fun v g => ?_)
  · exact congrArg (P.δ v g) (Summands₂.sh_sh h' i)
  · simp only [Loc.block, Loc.sub, submatrixElement, ← Summands₂.blockParameter_blockParameter h', Matrix.submatrix_submatrix]
    rw [show (sh c ∘ sh b : Fin (2 * D.b + 1) → Fin (n + 1)) = sh (c + b) from funext (Summands₂.sh_sh h')]

theorem subMap_comp_blockMap (h : c + k ≤ n) (h' : b + 2 * D.b ≤ k) :
    (subMap O D.K n c k).comp (blockMap O D k b) = blockMap O D n (c + b) := by
  rw [← Blk.hom_map ((subMap O D.K n c k).comp (blockMap O D k b)), ← Blk.hom_map (blockMap O D n (c + b))]
  refine congrArg (Blk.hom O) ?_
  rw [map_blockMap (by omega)]
  have e : (uB O D).map ((subMap O D.K n c k).comp (blockMap O D k b)) = ((uB O D).map (blockMap O D k b)).map (subMap O D.K n c k) := rfl
  rw [e, map_blockMap h']
  refine (block_map (subMap O D.K n c k).toRingHom (uS O D.K k).toLoc).trans ?_
  rw [← block_sub (c := c) h']
  exact congrArg (fun P : Sol D.K k (𝒰 O D.K n) => P.toLoc.block D b) (map_subMap h)

theorem other_all_le (C : Cut n) (h : B + 2 * D.b ≤ C.c + C.k ∧ C.c ≤ B) {G : Ideal (𝒰 O D.K n)}
    (hs : sols O n S ≤ G) (ht : tIdeal O D n {C.edge} ≤ G) (hB : Ideal.span {r | BlockTri D B (uS O D.K n).toLoc r} ≤ G) :
    Cond.all O C.k' {} S ≤ G.comap (C.other O _) := by
  have lo : C.c' + C.k' ≤ n := Summands₂.cut_le' C
  refine sup_le ?_ (Ideal.span_le.2 fun r e => ?_)
  · rcases eq_or_ne G ⊤ with rfl | ne
    · simp
    have := isNoetherianRing_of_surjective _ _ _ (factor_surjective hs)
    have := Ser.isCompleteNoetherianLocal_series_quotient ne
    have := Summands₂.mk_local ne
    have : IsLocalHom ((mkₐ O G).comp (C.other O D.K)) := ⟨fun _ u => .of_map (C.other O D.K) _ (.of_map (mkₐ O G) _ u)⟩
    have H := ((sols_le_ker (mkₐ O G)).1 fun r a => eq_zero_iff_mem.2 (hs a)).sub
      (fun a => by rw [Summands₂.co_map]; exact fun u => Summands₂.universalSolution_coord_mem a (.of_map (mkₐ O G) _ u)) lo (Summands₂.t_zero (fun _ m => ht (by
        refine Ideal.span_mono ?_ m
        rintro _ ⟨j, a, rfl⟩
        refine ⟨j, ?_, rfl⟩
        obtain ⟨_, _, _ | _, _⟩ := C <;> simp only [ends, Cut.c', Cut.edge, cond, Set.mem_setOf_eq, Set.mem_singleton_iff] at a ⊢ <;> omega)))
    rw [← Summands₂.sub_map] at H
    have H' : IsSol S ((uS O D.K C.k').map ((mkₐ O G).comp (C.other O D.K))) := by
      rw [show (uS O D.K C.k').map ((mkₐ O G).comp (C.other O D.K)) = ((uS O D.K C.k').map (C.other O D.K)).map (mkₐ O G) from rfl, C.map_other]
      exact { H with }
    exact fun r a => Ideal.mem_comap.2 (eq_zero_iff_mem.1 ((sols_le_ker _).2 H' a))
  · have key {r} (e : BlockTri D (C.k' + 1) (uS O D.K C.k').toLoc r) : C.other O D.K r ∈ G := by
      have e' : BlockTri D (C.k' + 1) ((uS O D.K C.k').map (C.other O D.K)).toLoc (C.other O D.K r) :=
        blockTri_map (C.other O D.K).toRingHom e
      rw [C.map_other] at e'
      have a := blockTri_w ((uS O D.K n).sub C.c' C.k').w e'
      exact hB (tri_sub lo (fun v i hi _ => wt_none.2 fun x => by
        obtain ⟨_, _, _ | _, _⟩ := C <;> simp only [Cut.c, Cut.c', cond] at * <;> omega) a)
    have nw {v : WildPrime D.K} {i : Fin (C.k' + 1)} : (RankInduction₂.blk D (C.k' + 1)).wt v i = none := wt_none.2 fun x => by omega
    cases e with
    | w =>
      have := congrArg (fun P : Sol D.K C.k' (𝒰 O D.K n) => P.w) (C.map_other (O := O))
      exact Ideal.mem_comap.2 (by rw [show C.other O D.K (uS O D.K C.k').w = 0 from this]; exact zero_mem _)
    | tri v g i l o => exact key (.tri v g i l o (.inl nw))
    | chr v g i => exact key (.chr v g i nw)
    | tors v g j a => exact key (.tors v g j a (.inl (wt_none.2 fun x => by omega)))
    | wt v g i x a _ => exact absurd a (by simp)
    | zero j a => exact a.elim
    | cut v g i l a => exact absurd a (by simp [Across])
    | half v g i l a _ => exact a.elim
    | tie v g i l a => exact a.elim
    | modp x a _ => exact a.elim

theorem blockMap_X (h : b + 2 * D.b ≤ n) (a : BlockCoordinate D) :
    blockMap O D n b (Ser.X O a) = ((uS O D.K n).block D b).co a := by
  rw [← map_blockMap h]
  cases a <;> simp [Blk.co, uB, Blk.of, Blk.map, Matrix.one_apply, apply_ite]
  intro e; simp [e]

end ArtinAllFieldsProofs.SmoothAdjoinEquations
