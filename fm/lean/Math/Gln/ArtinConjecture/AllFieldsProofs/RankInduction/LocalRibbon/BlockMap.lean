import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FamilyPseudocharacter
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalRibbon.RationalFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonLocalGluing
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n k c b : ℕ}

theorem blk_co_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : Blk D R) (a : BlockCoordinate D) :
    (P.map f).co a = f (P.co a) := by
  cases a with
  | w => rfl
  | δ v g i => simp [Blk.co, Blk.map]
  | c v g i k => simp [Blk.co, Blk.map, Matrix.sub_apply, Matrix.one_apply] <;> split_ifs <;> simp

theorem universalBlock_coord (a : BlockCoordinate D) : (uB O D).co a = Ser.X O a := by
  cases a with
  | w => rfl
  | δ v g i => simp [uB, Blk.of, Blk.co]
  | c v g i k => simp [uB, Blk.of, Blk.co, Matrix.sub_apply, Matrix.add_apply]

theorem blockMap_X (h : b + 2 * D.b ≤ n) (a : BlockCoordinate D) :
    blockMap O D n b (Ser.X O a) = ((uS O D.K n).block D b).co a := by
  rw [← map_blockMap h, ← universalBlock_coord]
  exact (blk_co_map (blockMap O D n b).toRingHom (uB O D) a).symm


theorem subtuple_comp {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (t : Fin n → R) :
    blockParameter₂ c k (⇑f ∘ t) = ⇑f ∘ blockParameter₂ c k t := by
  funext j
  simp only [blockParameter₂, Function.comp]
  split_ifs <;> simp

theorem block_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : Loc D.K n R) :
    (P.map f).block D b = (P.block D b).map f := by
  refine Blk.ext rfl rfl (funext fun v => funext fun g => ?_)
  simp only [Loc.block, Blk.map_c, Loc.map_c, Gal.El.map_y]
  rw [show (P.map ⇑f).t = ⇑f ∘ P.t from rfl, subtuple_comp]
  split_ifs
  · rw [Gal.map_toMat, Matrix.submatrix_map]
  · rw [Matrix.transpose_map, Gal.map_toMat, Matrix.transpose_map, Matrix.submatrix_map]

theorem sh_sh {c k b : ℕ} (hc : c + k ≤ n) (hb : b + 2 * D.b ≤ k) (i : Fin (2 * D.b + 1)) :
    (sh c (sh b i : Fin (k + 1)) : Fin (n + 1)) = sh (c + b) i := by
  have := i.2
  ext
  rw [FlaggedLoci.sh_val _ hc, FlaggedLoci.sh_val _ hb, FlaggedLoci.sh_val _ (by omega)]
  omega

theorem subtuple_subtuple {R : Type} [CommRing R] {c k b : ℕ} (hc : c + k ≤ n) (hb : b + 2 * D.b ≤ k) (t : Fin n → R) :
    blockParameter₂ b (2 * D.b) (blockParameter₂ c k t) = blockParameter₂ (c + b) (2 * D.b) t := by
  funext j
  have := j.2
  simp only [blockParameter₂]
  split_ifs <;> first | rfl | (congr 1; ext; simp; omega) | omega

theorem block_sub {R : Type} [CommRing R] (P : Loc D.K n R) (hc : c + k ≤ n) (hb : b + 2 * D.b ≤ k) :
    (P.sub c k).block D b = P.block D (c + b) := by
  refine Blk.ext rfl (funext fun v => funext fun g => funext fun i => ?_) (funext fun v => funext fun g => ?_)
  · exact congrArg (P.δ v.1 g) (sh_sh hc hb i)
  · simp only [Loc.block, Loc.sub, submatrixElement]
    rw [subtuple_subtuple hc hb]
    have e : (((P.c v g).y.submatrix (sh c) (sh c) : Gal.Mat k R).submatrix (sh b) (sh b) : Gal.Mat (2 * D.b) R) =
        ((P.c v g).y.submatrix (sh (c + b)) (sh (c + b)) : Gal.Mat (2 * D.b) R) := by
      ext i l
      simp only [Matrix.submatrix_apply]
      rw [sh_sh hc hb, sh_sh hc hb]
    rw [e]

theorem subMap_blockMap (hc : c + k ≤ n) (hb : b + 2 * D.b ≤ k) (z : 𝔹 O D) :
    subMap O D.K n c k (blockMap O D k b z) = blockMap O D n (c + b) z := by
  have e : (subMap O D.K n c k).comp (blockMap O D k b) = blockMap O D n (c + b) := by
    refine Ser.hom_ext _ _ fun a => ?_
    rw [AlgHom.comp_apply, blockMap_X hb, blockMap_X (by omega)]
    have h1 := blk_co_map (subMap O D.K n c k).toRingHom ((uS O D.K k).toLoc.block D b) a
    have h2 := block_map (b := b) (subMap O D.K n c k).toRingHom (uS O D.K k).toLoc
    refine h1.symm.trans ?_
    rw [← h2]
    have h3 : (uS O D.K k).toLoc.map ⇑(subMap O D.K n c k).toRingHom = (uS O D.K n).toLoc.sub c k := by
      have := congrArg Sol.toLoc (map_subMap (O := O) (D := D) hc)
      rw [Sol.map_toLoc] at this
      exact this
    rw [h3, block_sub _ hc hb]
  exact congrArg (fun f => f z) e


theorem sh_val {c m : ℕ} (i : Fin (m + 1)) (h : c + m ≤ n) : (sh c i : Fin (n + 1)).val = c + i.val := FlaggedLoci.sh_val i h

theorem std_blk (n b : ℕ) : (RankInduction₂.blk D b).Std n b := ⟨fun _ _ _ => rfl, fun v hv => by simp [RankInduction₂.blk] at hv⟩
theorem std_edgeDivisor (n b j : ℕ) : (edgeDivisor D b j).Std n b := ⟨fun _ _ _ => rfl, fun v hv => by simp [edgeDivisor, RankInduction₂.blk] at hv⟩
theorem std_tied₀ (hb : b + 2 * D.b ≤ k) : (tied₀ D b k).Std (k + k + 1) b :=
  ⟨fun _ _ _ => rfl, fun v hv => ⟨hv, ⟨k, by ring⟩, by simp [tied₀, RankInduction₂.blk], Or.inl (by omega)⟩⟩

section
variable {𝔶 : Ideal (𝒰 O D.K n)} {S : D.K.Lev}

theorem eqn_mem {𝔠 : Cond D.K} (U : IsUnobstructed₃ 𝔶 S) (h𝔠 : 𝔠.At 𝔶) {r : 𝒰 O D.K n} (hr : 𝔠.Eqn O (uS O D.K n).toLoc r) :
    r ∈ 𝔠.locus 𝔶 S :=
  (U.nice h𝔠).ge (Ideal.mem_sup_right (Ideal.subset_span hr))

theorem comap_blockMap_locus_eq_ordinary {𝔠 : Cond D.K} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (s : 𝔠.Std n b) (h0 : ¬ 𝔠.modp)
    (hc : ∀ v, 𝔠.cut v = ∅) : (𝔠.locus 𝔶 S).comap (blockMap O D n b) = ordinaryBlockComponent O D :=
  U.comap_blockMap h s h0 fun v _ j hj => by rw [hc v] at hj; exact absurd hj (Set.notMem_empty j)

end

theorem sh_eq {c c' k k' : ℕ} (i : Fin (k + 1)) (i' : Fin (k' + 1)) (h : c + k ≤ n) (h' : c' + k' ≤ n)
    (e : c + i.val = c' + i'.val) : (sh c i : Fin (n + 1)) = sh c' i' :=
  Fin.ext (by rw [FlaggedLoci.sh_val i h, FlaggedLoci.sh_val i' h']; exact e)

theorem blockMap_sub_mem_tied_locus {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ k) (z : 𝔹 O D) :
    blockMap O D (k + k + 1) b z - blockMap O D (k + k + 1) (k + 1 + b) z ∈ (tied₀ D b k).locus 𝔶 S := by
  have hA : (tied₀ D b k).At 𝔶 := U.at_of_std (std_tied₀ hb)
  have mem : ∀ r, (tied₀ D b k).Eqn O (uS O D.K (k + k + 1)).toLoc r → r ∈ (tied₀ D b k).locus 𝔶 S := fun r hr => eqn_mem U hA hr
  have tie : ∀ (v : DistinguishedWildPrimes D) (g : Gal.Dec v.1.1) (i l : Fin (2 * D.b + 1)),
      ((uS O D.K (k + k + 1)).c v.1 g).y (sh b i) (sh b l) - ((uS O D.K (k + k + 1)).c v.1 g).y (sh (k + 1 + b) i) (sh (k + 1 + b) l)
        ∈ (tied₀ D b k).locus 𝔶 S := by
    intro v g i l
    have hi := i.2
    have hl := l.2
    have e := mem _ (Cond.Eqn.tie v.1 g (⟨b + i, by omega⟩ : Fin ((k + k + 1) / 2 + 1)) ⟨b + l, by omega⟩ v.2)
    have s1 : ∀ x : Fin (2 * D.b + 1), (sh 0 (⟨b + x, by omega⟩ : Fin ((k + k + 1) / 2 + 1)) : Fin (k + k + 1 + 1)) = sh b x := by
      intro x; have := x.2; exact sh_eq _ _ (by omega) (by omega) (by dsimp only; omega)
    have s2 : ∀ x : Fin (2 * D.b + 1), (sh ((k + k + 1) / 2 + 1) (⟨b + x, by omega⟩ : Fin ((k + k + 1) / 2 + 1)) : Fin (k + k + 1 + 1)) = sh (k + 1 + b) x := by
      intro x; have := x.2; exact sh_eq _ _ (by omega) (by omega) (by dsimp only; omega)
    rwa [s1, s1, s2, s2] at e
  refine Ser.sub_mem (blockMap O D (k + k + 1) b) (blockMap O D (k + k + 1) (k + 1 + b)) (fun a => ?_) z
  rw [blockMap_X (by omega), blockMap_X (by omega)]
  cases a with
  | w => simp [Blk.co, Loc.block]
  | δ v g i =>
    simp only [Blk.co, Loc.block]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have c1 := Ideal.Quotient.eq_zero_iff_mem.2 (mem _ (Cond.Eqn.chr v.1 g (sh b i)))
    have c2 := Ideal.Quotient.eq_zero_iff_mem.2 (mem _ (Cond.Eqn.chr v.1 g (sh (k + 1 + b) i)))
    have t1 := Ideal.Quotient.eq_zero_iff_mem.2 (tie v g i i)
    simp only [map_sub] at c1 c2 t1 ⊢
    linear_combination t1 - c1 + c2
  | c v g i l =>
    have hi := i.2
    have hl := l.2
    have v1 := sh_val (n := k + k + 1) (c := b) i (by omega)
    have v2 := sh_val (n := k + k + 1) (c := b) l (by omega)
    have v3 := sh_val (n := k + k + 1) (c := k + 1 + b) i (by omega)
    have v4 := sh_val (n := k + k + 1) (c := k + 1 + b) l (by omega)
    simp only [Blk.co, Loc.block, Matrix.sub_apply]
    rw [sub_sub_sub_cancel_right, ← Ideal.Quotient.eq_zero_iff_mem]
    have t := Ideal.Quotient.eq_zero_iff_mem.2 (tie v g i l)
    simp only [map_sub] at t
    split_ifs with hup
    · simp only [Gal.toMat_apply, Matrix.submatrix_apply, map_sub, map_mul]
      by_cases hil : l < i
      · have y1 := Ideal.Quotient.eq_zero_iff_mem.2 (mem _ (Cond.Eqn.tri v.1 g (sh b i) (sh b l) (by
          simp only [Gal.Out, hup, if_true, Fin.lt_iff_val_lt_val, v1, v2]; omega)))
        have y2 := Ideal.Quotient.eq_zero_iff_mem.2 (mem _ (Cond.Eqn.tri v.1 g (sh (k + 1 + b) i) (sh (k + 1 + b) l) (by
          simp only [Gal.Out, hup, if_true, Fin.lt_iff_val_lt_val, v3, v4]; omega)))
        rw [y1, y2, mul_zero, mul_zero, sub_zero]
      · rw [Gal.wt_of_le _ (not_lt.1 hil), Gal.wt_of_le _ (not_lt.1 hil), map_one, one_mul, one_mul]
        exact t
    · simp only [Matrix.transpose_apply, Gal.toMat_apply, Matrix.submatrix_apply, map_sub, map_mul]
      by_cases hil : i < l
      · have y1 := Ideal.Quotient.eq_zero_iff_mem.2 (mem _ (Cond.Eqn.tri v.1 g (sh b i) (sh b l) (by
          simp only [Gal.Out, hup, Bool.false_eq_true, if_false, Fin.lt_iff_val_lt_val, v1, v2]; omega)))
        have y2 := Ideal.Quotient.eq_zero_iff_mem.2 (mem _ (Cond.Eqn.tri v.1 g (sh (k + 1 + b) i) (sh (k + 1 + b) l) (by
          simp only [Gal.Out, hup, Bool.false_eq_true, if_false, Fin.lt_iff_val_lt_val, v3, v4]; omega)))
        rw [y1, y2, mul_zero, mul_zero, sub_zero]
      · rw [Gal.wt_of_le _ (not_lt.1 hil), Gal.wt_of_le _ (not_lt.1 hil), map_one, one_mul, one_mul]
        exact t


theorem deriv_blockMap {𝔶 : Ideal (𝒰 O D.K n)} {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ n)
    {d : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ (RankInduction₂.blk D b).locus 𝔶 S} (hd : d ∈ Tan (mkₐ O ((RankInduction₂.blk D b).locus 𝔶 S)) ((RankInduction₂.blk D b).locus 𝔶 S))
    (hv : ∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d (((uS O D.K n).c v g).y i l) = 0) (z : 𝔹 O D) : d (blockMap O D n b z) = 0 := by
  have hA : (RankInduction₂.blk D b).At 𝔶 := U.at_of_std (std_blk n b)
  haveI := U.isCompleteNoetherianLocal_locus hA
  have q := (U.nice hA).prime
  haveI : Nontrivial (𝒰 O D.K n ⧸ (RankInduction₂.blk D b).locus 𝔶 S) := Ideal.Quotient.nontrivial_iff.2 q.ne_top
  haveI := FlaggedLoci.local_mk (O := O) ((RankInduction₂.blk D b).locus 𝔶 S)
  let f := (mkₐ O ((RankInduction₂.blk D b).locus 𝔶 S)).comp (blockMap O D n b)
  haveI hf : IsLocalHom f := ⟨fun _ x => .of_map (blockMap O D n b) _ (.of_map (mkₐ O ((RankInduction₂.blk D b).locus 𝔶 S)) _ x)⟩
  haveI : AnalyticLocalRing O (𝒰 O D.K n ⧸ ((RankInduction₂.blk D b).locus 𝔶 S)) := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  let d' : 𝔹 O D →ₗ[O] 𝒰 O D.K n ⧸ ((RankInduction₂.blk D b).locus 𝔶 S) := d ∘ₗ (blockMap O D n b).toLinearMap
  have hd' : d' ∈ Tan f ∅ := ⟨fun x y => by
    simp only [d', f, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, AlgHom.comp_apply]
    exact hd.1 _ _, fun _ h => h.elim⟩
  have h1 : d 1 = 0 := FlaggedLoci.tan_one hd
  have hY0 : ∀ r ∈ ((RankInduction₂.blk D b).locus 𝔶 S), d r = 0 := hd.2
  have mem : ∀ r, (RankInduction₂.blk D b).Eqn O (uS O D.K n).toLoc r → r ∈ ((RankInduction₂.blk D b).locus 𝔶 S) := fun r hr => eqn_mem U hA hr
  have key := Ser.tan_mem f hd' (I := ⊥) (fun a => ?_) z
  · simpa [d'] using key
  rw [Ideal.mem_bot]
  show d (blockMap O D n b (Ser.X O a)) = 0
  rw [blockMap_X hb]
  cases a with
  | w => exact hY0 _ (mem _ Cond.Eqn.w)
  | δ v g i =>
    simp only [Blk.co, Loc.block, map_sub, h1, sub_zero]
    have c := hY0 _ (mem _ (Cond.Eqn.chr v.1 g (sh b i)))
    rw [map_sub, hv _ v.2, zero_sub, neg_eq_zero] at c
    exact c
  | c v g i l =>
    have hi := i.2
    have hl := l.2
    have v1 := sh_val (n := n) (c := b) i (by omega)
    have v2 := sh_val (n := n) (c := b) l (by omega)
    have hone : d ((1 : Gal.Mat (2 * D.b) (𝒰 O D.K n)) i l) = 0 := by
      rw [Matrix.one_apply]; split_ifs
      · exact h1
      · exact map_zero d
    simp only [Blk.co, Loc.block, Matrix.sub_apply, map_sub]
    rw [hone, sub_zero]
    split_ifs with hup
    · simp only [Gal.toMat_apply, Matrix.submatrix_apply]
      rw [hd.1, hv _ v.2, mul_zero, zero_add]
      by_cases hil : l < i
      · have y1 := mem _ (Cond.Eqn.tri v.1 g (sh b i) (sh b l) (by
          simp only [Gal.Out, hup, if_true, Fin.lt_iff_val_lt_val, v1, v2]; omega))
        rw [show mkₐ O ((RankInduction₂.blk D b).locus 𝔶 S) (((uS O D.K n).c v.1 g).y (sh b i) (sh b l)) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 y1, zero_mul]
      · rw [Gal.wt_of_le _ (not_lt.1 hil), h1, mul_zero]
    · simp only [Matrix.transpose_apply, Gal.toMat_apply, Matrix.submatrix_apply]
      rw [hd.1, hv _ v.2, mul_zero, zero_add]
      by_cases hil : i < l
      · have y1 := mem _ (Cond.Eqn.tri v.1 g (sh b i) (sh b l) (by
          simp only [Gal.Out, hup, Bool.false_eq_true, if_false, Fin.lt_iff_val_lt_val, v1, v2]; omega))
        rw [show mkₐ O ((RankInduction₂.blk D b).locus 𝔶 S) (((uS O D.K n).c v.1 g).y (sh b i) (sh b l)) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 y1, zero_mul]
      · rw [Gal.wt_of_le _ (not_lt.1 hil), h1, mul_zero]

theorem ideal_blk_le_edgeDivisor {R : Type} [CommRing R] [Algebra O R] (P : Loc D.K n R) (j : ℕ) :
    (RankInduction₂.blk D b).ideal O P ≤ (edgeDivisor D b j).ideal O P := by
  refine Ideal.span_le.2 fun r hr => ?_
  cases hr with
  | w => exact Ideal.subset_span Cond.Eqn.w
  | tri v g i k h => exact Ideal.subset_span (Cond.Eqn.tri v g i k h)
  | chr v g i => exact Ideal.subset_span (Cond.Eqn.chr v g i)
  | tors v g j h => exact Ideal.subset_span (Cond.Eqn.tors v g j h)
  | wt v g i x a hg => exact Ideal.subset_span (Cond.Eqn.wt v g i x a hg)
  | zero j' h => exact absurd h (by simp [RankInduction₂.blk])
  | cut v g i k h => exact Ideal.subset_span (Cond.Eqn.cut v g i k h)
  | half v g i k a c => exact Ideal.subset_span (Cond.Eqn.half v g i k a c)
  | tie v g i k a => exact Ideal.subset_span (Cond.Eqn.tie v g i k a)
  | modp a h c => exact Ideal.subset_span (Cond.Eqn.modp a h c)

theorem ideal_edgeDivisor_le {R : Type} [CommRing R] [Algebra O R] (P : Loc D.K n R) {j : ℕ} (hj : j < n) :
    (edgeDivisor D b j).ideal O P ≤ (RankInduction₂.blk D b).ideal O P ⊔ Ideal.span {P.t ⟨j, hj⟩} := by
  refine Ideal.span_le.2 fun r hr => ?_
  cases hr with
  | w => exact Ideal.mem_sup_left (Ideal.subset_span Cond.Eqn.w)
  | tri v g i k h => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.tri v g i k h))
  | chr v g i => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.chr v g i))
  | tors v g j h => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.tors v g j h))
  | wt v g i x a hg => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.wt v g i x a hg))
  | zero j' h =>
    have e : j' = ⟨j, hj⟩ := Fin.ext (Set.mem_singleton_iff.1 h)
    subst e
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  | cut v g i k h => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.cut v g i k h))
  | half v g i k a c => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.half v g i k a c))
  | tie v g i k a => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.tie v g i k a))
  | modp a h c => exact Ideal.mem_sup_left (Ideal.subset_span (Cond.Eqn.modp a h c))

theorem natCast_succ_notMem_prime {R : Type} [CommRing R] [Algebra O R] {Z : Ideal R} [hZ : Z.IsPrime] (hp : (p : R) ∉ Z) (e : ℕ) :
    ((e + 1 : ℕ) : R) ∉ Z := by
  have hp' : p.Prime := Fact.out
  obtain ⟨v, q, hq, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero e) p hp'.one_lt.ne'
  rw [show e + 1 = p ^ v * q from he, Nat.cast_mul, Nat.cast_pow]
  intro hm
  rcases hZ.mem_or_mem hm with h | h
  · exact hp (hZ.mem_of_pow_mem _ h)
  · have hcop : IsCoprime (p : O) (q : O) := by
      have c : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp').2 hq
      have h2 : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 c
      simpa using h2.map (Int.castRingHom O)
    have hq' : IsUnit (q : O) := by
      by_contra hnu
      have hqm : (q : O) ∈ maximalIdeal O := hnu
      obtain ⟨x, y, hxy⟩ := hcop
      have h1 : (1 : O) ∈ maximalIdeal O := hxy ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ x IsScal.p_mem) (Ideal.mul_mem_left _ y hqm)
      exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hu := hq'.map (algebraMap O R)
    rw [map_natCast] at hu
    exact hZ.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)


theorem blockMap_f_mem {𝔶 : Ideal (𝒰 O D.K n)} {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ n) (v : DistinguishedWildPrimes D) (g : Gal.Dec v.1.1) :
    blockMap O D n b ((uB O D).f v g) ∈ (RankInduction₂.blk D b).locus 𝔶 S := by
  have hA : (RankInduction₂.blk D b).At 𝔶 := U.at_of_std (std_blk n b)
  have e : blockMap O D n b ((uB O D).f v g) = ((uS O D.K n).block D b).f v g := by
    rw [← map_blockMap hb]
    simp [Blk.f, Blk.map, Matrix.trace, map_sub, map_sum]
  have key : ∀ i : Fin (2 * D.b + 1), ((uS O D.K n).c v.1 g).y (sh b i) (sh b i) - (uS O D.K n).δ v.1 g (sh b i) ∈ (RankInduction₂.blk D b).locus 𝔶 S :=
    fun i => eqn_mem U hA (Cond.Eqn.chr v.1 g (sh b i))
  have e2 : ((uS O D.K n).block D b).f v g =
      ∑ i : Fin (2 * D.b + 1), (((uS O D.K n).c v.1 g).y (sh b i) (sh b i) - (uS O D.K n).δ v.1 g (sh b i)) := by
    rw [Finset.sum_sub_distrib]
    simp only [Blk.f, Loc.block, Matrix.trace, Matrix.diag]
    split_ifs <;> simp [Gal.toMat_apply]
  rw [e, e2]
  exact Ideal.sum_mem _ fun i _ => key i

end ArtinAllFieldsProofs.RibbonLocalGluing
