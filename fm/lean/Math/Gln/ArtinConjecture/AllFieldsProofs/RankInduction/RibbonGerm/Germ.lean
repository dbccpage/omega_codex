import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.GaloisRibbonGermAtBlock
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev} {b : ℕ}
  {𝔩 : Ideal (𝔹 O D)} {V : ℕ → Ideal (𝔹 O D)} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}

theorem blk_std : (blk D b).Std n b := ⟨fun _ _ _ => rfl, fun _ m => False.elim m⟩

theorem blk_comap (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) :
    ((blk D b).locus 𝔶 S).comap (blockMap O D n b) = ordinaryBlockComponent O D :=
  U.comap_blockMap h blk_std id fun _ _ _ m => False.elim m

theorem blk_nice (U : IsUnobstructed₃ 𝔶 S) : Nice ((blk D b).locus 𝔶 S) ((blk D b).locus 𝔶 S) 𝔶 :=
  have N := U.nice (U.at_of_std (blk_std (b := b)))
  ⟨N.prime, le_rfl, N.le, N.avoids⟩

theorem natCast_notMem_block_locus (U : IsUnobstructed₃ 𝔶 S) : (p : 𝒰 O D.K n) ∉ (blk D b).locus 𝔶 S :=
  fun m => (U.p_mem (U.at_of_std blk_std)).1 m

theorem blk_whole (U : IsUnobstructed₃ 𝔶 S) : Whole b ((blk D b).locus 𝔶 S) :=
  fun j _ _ m => ((U.t_mem (U.at_of_std blk_std) j).1 m : j.1 ∈ (∅ : Set ℕ))

theorem map_w (h : b + 2 * D.b ≤ n) : blockMap O D n b (uB O D).w = (uS O D.K n).w :=
  congrArg Blk.w (map_blockMap (O := O) (D := D) h)

theorem minor_unit {R : Type} [CommRing R] {up : Bool} (t : Fin n → R) (y : Mat n R) (o : ∀ i k, Out up i k → y i k = 0)
    (d : ∀ i, y i i = 1) (j : Fin n) : minor t j y = 1 := by
  have e : ∀ i, blk t j y i i = 1 := fun i => by simp [Gal.blk, toMat_apply, d]
  cases up
  · rw [minor, Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_eq_one fun i _ => e i
    · intro i k l
      have l' : i.1 < k.1 := l
      simp [Gal.blk, toMat_apply, o i.1 k.1 l']
  · rw [minor, Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun i _ => e i
    · intro i k l
      have l' : k.1 < i.1 := l
      simp [Gal.blk, toMat_apply, o i.1 k.1 l']

theorem wt_notMem {R : Type} [CommRing R] {I : Ideal R} (q : I.IsPrime) {m : ℕ} (t : Fin m → R) (ht : ∀ j, t j ∉ I) (i k) :
    Gal.wt t i k ∉ I := by
  rw [Gal.wt, q.prod_mem_iff]
  rintro ⟨j, -, hj⟩
  split_ifs at hj
  exacts [ht j hj, q.one_notMem hj]

theorem tors_mem {I : Ideal (𝒰 O D.K n)} (q : 𝔭.IsPrime) (l : sols O n S ≤ I) (c : ∀ r, r ∈ sat I 𝔭 → r ∈ I)
    (o : ∀ v g i k, Out (up v.1) i k → ((uS O D.K n).c v g).y i k ∈ I)
    (d : ∀ v g i, ((uS O D.K n).c v g).y i i - (uS O D.K n).δ v g i ∈ I)
    (v : WildPrime D.K) (g : Dec v.1) (hg : ↑g ∈ Tors v.1) (j : Fin n) (hj : (uS O D.K n).t j ∉ 𝔭) :
    ((uS O D.K n).c v g).e j ∈ I := by
  have : IsLocalHom (mkₐ O (sols O (F := D.K) n S)) := Summands₂.mk_local fun e =>
    Ideal.Quotient.nontrivial_iff.1 (IsCNL.isLocalRing (R := 𝒰 O D.K n ⧸ sols O n S)).1 e
  have H := (sols_le_ker (mkₐ O (sols O n S))).1 fun _ => eq_zero_iff_mem.2
  have h1 : ∀ i, (uS O D.K n).δ v g i - 1 ∈ I := fun i => l (Ideal.Quotient.eq.1
    (((H.chr v i).tors g hg : mkₐ O (sols O n S) ((uS O D.K n).δ v g i) = 1).trans (map_one _).symm))
  have h2 : ((uS O D.K n).c v g).a (uS O D.K n).t j - 1 ∈ I := by
    refine l (Ideal.Quotient.eq.1 ((map_one (Ideal.Quotient.mk (sols O n S))).symm ▸ ?_))
    refine Eq.trans ?_ ((H.tors v g hg).2 j)
    simp [El.a, Gal.map_minor, Function.comp_def]; rfl
  have h3 : minor (uS O D.K n).t j ((uS O D.K n).c v g).y - 1 ∈ I := by
    refine Ideal.Quotient.eq.1 ?_
    rw [map_minor, map_one]
    refine minor_unit (up := up v.1) _ _ (fun i k a => eq_zero_iff_mem.2 (o v g i k a)) (fun i => ?_) j
    refine (Ideal.Quotient.eq.2 ?_).trans (map_one (Ideal.Quotient.mk I))
    exact LocalRingUniversalProperty.of_eq (add_mem (d v g i) (h1 i))
  exact c _ ((mem_sat q).2 ⟨_, hj, LocalRingUniversalProperty.of_eq (sub_mem h3 h2) (by simp only [El.a]; ring)⟩)

theorem sat_btri_sup_map_ordB_eq_locus (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (N : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶) (w : Whole b 𝔭) :
    sat (blockTriangularIdeal O D n b S ⊔ (ordinaryBlockComponent O D).map (blockMap O D n b)) 𝔭 = (blk D b).locus 𝔶 S := by
  classical
  have a := U.at_of_std (blk_std (b := b))
  have Y := U.nice a
  have q := N.prime
  refine (sat_le Y.prime (sup_le ?_ (Ideal.map_le_iff_le_comap.2 (blk_comap U h).ge)) N.ge).antisymm ?_
  · refine sup_le (le_sup_left.trans Y.ge) (Ideal.span_le.2 fun r hr => Y.ge (Ideal.mem_sup_right ?_))
    cases hr with
    | tri v g i k o _ => exact (Cond.Eqn.tri v g i k o).mem
    | chr v g i _ => exact (Cond.Eqn.chr v g i).mem
    | tors v g j o _ => exact (Cond.Eqn.tors v g j o).mem
  rw [← U.sat_eq a N]
  refine LocalRingUniversalProperty.sat_sat q ?_
  generalize eK : sat (blockTriangularIdeal O D n b S ⊔ (ordinaryBlockComponent O D).map (blockMap O D n b)) 𝔭 = K
  have lJ : blockTriangularIdeal O D n b S ⊔ (ordinaryBlockComponent O D).map (blockMap O D n b) ≤ K := eK ▸ EF.le_sat q
  have cK {u r} (hu : u ∉ 𝔭) (m : u * r ∈ K) : r ∈ K := eK ▸ LocalRingUniversalProperty.sat_cancel q hu (eK.symm ▸ m)
  have hs : sols O n S ≤ K := le_trans (le_sup_left.trans le_sup_left) lJ
  have hB {r} (m : BlockTri D b (uS O D.K n).toLoc r) : r ∈ K := lJ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span m)))
  have hφ (x) (m : blockMap O D n b x ∈ (blk D b).locus 𝔶 S) : blockMap O D n b x ∈ K :=
    lJ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ((blk_comap U h).le m)))
  have eq {r} (e : Cond.Eqn O (blk D b) (uS O D.K n).toLoc r) : r ∈ (blk D b).locus 𝔶 S := Y.ge (Ideal.mem_sup_right e.mem)
  have inside {v : WildPrime D.K} {i : ℕ} (m : (blk D b).wt v i ≠ none) : v ∈ DistinguishedWildPrimes D ∧ b ≤ i ∧ i < b + (2 * D.b + 1) := by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 m
    exact (FlaggedLoci.blk_wt.1 hx).1
  have idx {i : Fin (n + 1)} (m : b ≤ i.1 ∧ i.1 < b + (2 * D.b + 1)) : ∃ i' : Fin (2 * D.b + 1), sh b i' = i :=
    ⟨⟨i.1 - b, by omega⟩, Fin.ext ((FlaggedLoci.sh_val (c := b) (k := 2 * D.b) _ h).trans (by simp only; omega))⟩
  have ht : ∀ j, blockParameter₂ b (2 * D.b) (uS O D.K n).t j ∉ 𝔭 := fun j => by
    rw [blockParameter₂, dif_pos (show b + j.1 < n by omega)]
    exact w _ (by simp only; omega) (by simp only; omega)
  have mw := map_blockMap (O := O) (D := D) h
  have ent (v : WildPrime D.K) (g : Dec v.1) (hv : v ∈ DistinguishedWildPrimes D) (i k : Fin (2 * D.b + 1)) :
      ∃ u ∉ 𝔭, blockMap O D n b ((uB O D).c ⟨v, hv⟩ g i k) = u * ((uS O D.K n).c v g).y (sh b i) (sh b k) := by
    have e := congrFun (congrFun (congrFun (congrFun (congrArg Blk.c mw) ⟨v, hv⟩) g) i) k
    simp only [Blk.map_c, Matrix.map_apply, Loc.block] at e
    split_ifs at e
    · exact ⟨_, wt_notMem q _ ht i k, e.trans (by simp [toMat_apply])⟩
    · exact ⟨_, wt_notMem q _ ht k i, e.trans (by simp [toMat_apply])⟩
  have entδ (v : WildPrime D.K) (g : Dec v.1) (hv : v ∈ DistinguishedWildPrimes D) (i : Fin (2 * D.b + 1)) :
      blockMap O D n b ((uB O D).δ ⟨v, hv⟩ g i) = (uS O D.K n).δ v g (sh b i) :=
    congrFun (congrFun (congrFun (congrArg Blk.δ mw) ⟨v, hv⟩) g) i
  have ho (v : WildPrime D.K) (g : Dec v.1) (i k) (o : Out (up v.1) i k) : ((uS O D.K n).c v g).y i k ∈ K := by
    by_cases m : (blk D b).wt v i = none ∨ (blk D b).wt v k = none
    · exact hB (.tri v g i k o m)
    rw [not_or] at m
    obtain ⟨hv, hi⟩ := inside m.1
    obtain ⟨i, rfl⟩ := idx hi
    obtain ⟨k, rfl⟩ := idx (inside m.2).2
    obtain ⟨u, hu, e⟩ := ent v g hv i k
    exact cK hu (e ▸ hφ _ (e.symm ▸ Ideal.mul_mem_left _ u (eq (.tri v g _ _ o))))
  have hd (v : WildPrime D.K) (g : Dec v.1) (i) : ((uS O D.K n).c v g).y i i - (uS O D.K n).δ v g i ∈ K := by
    by_cases m : (blk D b).wt v i = none
    · exact hB (.chr v g i m)
    obtain ⟨hv, hi⟩ := inside m
    obtain ⟨i, rfl⟩ := idx hi
    have e : blockMap O D n b ((uB O D).c ⟨v, hv⟩ g i i - (uB O D).δ ⟨v, hv⟩ g i) =
        ((uS O D.K n).c v g).y (sh b i) (sh b i) - (uS O D.K n).δ v g (sh b i) := by
      have e := congrFun (congrFun (congrFun (congrFun (congrArg Blk.c mw) ⟨v, hv⟩) g) i) i
      simp only [Blk.map_c, Matrix.map_apply, Loc.block] at e
      rw [map_sub, entδ, e]
      split_ifs <;> simp [toMat_apply]
    exact e ▸ hφ _ (e.symm ▸ eq (.chr v g _))
  refine sup_le hs (Ideal.span_le.2 fun r hr => ?_)
  cases hr with
  | w => exact map_w (O := O) (D := D) h ▸ hφ _ ((map_w (O := O) (D := D) h).symm ▸ eq .w)
  | tri v g i k o => exact ho v g i k o
  | chr v g i => exact hd v g i
  | tors v g j o =>
    by_cases m : (blk D b).wt v j = none ∨ (blk D b).wt v (j + 1) = none
    · exact hB (.tors v g j o m)
    rw [not_or] at m
    refine tors_mem q hs (fun r m => ?_) ho hd v g o j (w j (inside m.1).2.1 (by have := (inside m.2).2.2; omega))
    obtain ⟨u, hu, m⟩ := (mem_sat q).1 m
    exact cK hu m
  | wt v g i x a hg =>
    obtain ⟨hv, hi⟩ := inside (v := v) (i := i) (by simp [a])
    obtain ⟨i, rfl⟩ := idx hi
    have e : blockMap O D n b ((uB O D).δ ⟨v, hv⟩ g i - epow O g.1 x) = (uS O D.K n).δ v g (sh b i) - epow O g.1 x := by
      rw [map_sub, entδ, epow, AlgHom.commutes]; rfl
    exact e ▸ hφ _ (e.symm ▸ eq (.wt v g _ x a hg))
  | zero j o => exact False.elim o
  | cut v g i k o =>
    obtain ⟨_, o, -⟩ := o
    exact False.elim o
  | half v g i k o _ => exact False.elim o
  | tie v g i k o => exact False.elim o
  | modp x o _ => exact False.elim o

theorem collapse {α : Type} [CommRing α] {X B Z C : Ideal α} (z : Z = ⊥) (l : B ≤ C) : X ⊔ B ⊔ Z ⊔ C = X ⊔ C := by
  rw [z, sup_bot_eq, sup_assoc, sup_eq_right.2 l]

theorem germ (hV : IsLocal V 𝔩) (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (N : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶) (w : Whole b 𝔭)
    (s : SmoothAt (blockMap O D n b) (blks O D) (blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n ∅) 𝔭)
    (fl : FlatAt (uB O D).w V (𝔭.comap (blockMap O D n b))) :
    IsRibbon (uS O D.K n).w (galois V 𝔶 b S) ((blk D b).locus 𝔶 S) ∧ FlatAt (uS O D.K n).w (galois V 𝔶 b S) 𝔭 ∧
      ∀ m, galois V 𝔶 b S m = sat (blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b)) 𝔭 := by
  have t0 : tIdeal O D n ∅ = ⊥ := by simp [tIdeal]
  have eI (J : Ideal (𝔹 O D)) (l : blks O D ≤ J) : blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n ∅ ⊔
      J.map (blockMap O D n b) = blockTriangularIdeal O D n b S ⊔ J.map (blockMap O D n b) := by
    exact collapse t0 (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (Ideal.mem_map_of_mem _ (l hx)))
  have l1 : blks O D ≤ ordinaryBlockComponent O D := hV.one ▸ hV.ge 1
  obtain ⟨R, F⟩ := SmoothAt.ribbon (J := ordinaryBlockComponent O D) s hV.toIsRibbon hV.ge fl (by
    rw [eI _ l1, sat_btri_sup_map_ordB_eq_locus U h N w]; exact (U.nice (U.at_of_std blk_std)).prime)
  have G : (fun m => sat (blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n ∅ ⊔ (V m).map (blockMap O D n b)) 𝔭) =
      fun m => sat (blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b)) 𝔭 := funext fun m => by rw [eI _ (hV.ge m)]
  rw [G, eI _ l1, sat_btri_sup_map_ordB_eq_locus U h N w, map_w h] at R
  rw [G, map_w h] at F
  have g : ∀ m, galois V 𝔶 b S m = sat (blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b)) 𝔭 := fun m => by
    refine le_antisymm (fun r hr => ?_) (sat_mono le_rfl N.ge)
    obtain ⟨u, hu, k⟩ := (mem_sat R.prime).1 hr
    exact R.cancel m r u hu (EF.le_sat N.prime k)
  rw [show galois V 𝔶 b S = fun m => sat (blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b)) 𝔭 from funext g]
  exact ⟨R, F, fun _ => rfl⟩

end ArtinAllFieldsProofs.GaloisRibbonGermAtBlock
