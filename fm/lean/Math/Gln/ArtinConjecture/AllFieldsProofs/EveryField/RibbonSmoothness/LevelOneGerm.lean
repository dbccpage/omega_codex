import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.FlatRibbon
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.SmoothnessDescent
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.TorsionElementCoordinate
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Filter

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)}

theorem triangularIdeal_le_of_isLocal (hV : IsLocal V 𝔩) : ordinaryBlockIdeal O D ≤ V 1 := by
  rw [hV.one]
  intro r hr
  by_cases h1 : (1 : 𝔹 O D) ∈ ordinaryBlockIdeal O D ⊔ Ideal.span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k}
  · exfalso
    have bot : ordinaryBlockComponent O D = ⊥ := by
      refine eq_bot_iff.2 (Ideal.span_le.2 fun x ⟨u, hu, _⟩ => ?_)
      exact absurd (by simpa using Ideal.mul_mem_left _ u h1) hu
    have w0 : (uB O D).w = 0 := by
      have := (hV.mul 0 1).2 (by rw [hV.zero]; trivial)
      rw [hV.one, bot, mul_one, Ideal.mem_bot] at this; exact this
    have := (hV.mul 1 1).1 (by rw [w0, zero_mul]; exact zero_mem _)
    rw [hV.one, bot, Ideal.mem_bot] at this
    exact hV.prime.ne_top (by rw [bot, Ideal.eq_top_iff_one, Ideal.mem_bot, this])
  · exact Ideal.subset_span ⟨1, h1, by rwa [one_mul]⟩

section
variable {𝔶 : Ideal (𝒰 O D.K n)} (hV : IsLocal V 𝔩) (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n)
include hV U h

abbrev LevelOneVanishingIdeal (V : ℕ → Ideal (𝔹 O D)) (𝔶 : Ideal (𝒰 O D.K n)) (S : D.K.Lev) (b : ℕ) : Ideal (𝒰 O D.K n) :=
  sat (sols O n S ⊔ (onC V S 1 n b).map (plainToLadder O D n)) ((blk D b).locus 𝔶 S)

omit hV h in
theorem Y_prime : ((blk D b).locus 𝔶 S).IsPrime := (U.nice (U.at_of_std std_blk')).prime

theorem plainToLadder_onC_mem {x} (hx : x ∈ onC V S 1 n b) : plainToLadder O D n x ∈ LevelOneVanishingIdeal V 𝔶 S b :=
  le_sat (Y_prime (b := b) U) (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))

theorem sols_le_Q : sols O n S ≤ LevelOneVanishingIdeal V 𝔶 S b := le_sup_left.trans (le_sat (Y_prime (b := b) U))

theorem Q_cancel {u x} (hu : u ∉ (blk D b).locus 𝔶 S) (hx : u * x ∈ LevelOneVanishingIdeal V 𝔶 S b) : x ∈ LevelOneVanishingIdeal V 𝔶 S b :=
  LocalRingUniversalProperty.sat_cancel (Y_prime (b := b) U) hu hx

theorem blockMap_mem {x} (hx : x ∈ V 1) : blockMap O D n b x ∈ LevelOneVanishingIdeal V 𝔶 S b := by
  rw [← plainToLadder_comp_blockP h, AlgHom.comp_apply]
  exact plainToLadder_onC_mem hV U h (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))

omit hV h in
theorem t_notMem (j : Fin n) : (uS O D.K n).t j ∉ (blk D b).locus 𝔶 S :=
  fun k => ((U.t_mem (U.at_of_std std_blk') j).1 k : ↑j ∈ (∅ : Set ℕ))

theorem wt_notMem (i k : Fin (2 * D.b + 1)) :
    ArtinAllFields.Gal.wt (blockParameter₂ b (2 * D.b) (uS O D.K n).t) i k ∉ (blk D b).locus 𝔶 S := by
  have pr := Y_prime (b := b) U
  unfold ArtinAllFields.Gal.wt
  refine Finset.prod_induction _ (· ∉ (blk D b).locus 𝔶 S) (fun _ _ a c => pr.mul_notMem a c) pr.one_notMem fun j _ => ?_
  split_ifs
  · simp only [blockParameter₂]; rw [dif_pos (by omega)]; exact t_notMem U _
  · exact pr.one_notMem

omit hV U h in
theorem block_c_apply {R : Type} [CommRing R] (P : Loc D.K n R) (v : DistinguishedWildPrimes D) (g) (i k : Fin (2 * D.b + 1)) :
    (Loc.block D P b).c v g i k = (if ArtinAllFields.Gal.up v.1.1 then ArtinAllFields.Gal.wt (blockParameter₂ b (2 * D.b) P.t) i k
      else ArtinAllFields.Gal.wt (blockParameter₂ b (2 * D.b) P.t) k i) * (P.c v g).y (sh b i) (sh b k) := by
  simp only [Loc.block]; split_ifs <;> rfl

omit hV U in
theorem blockMap_c (v : DistinguishedWildPrimes D) (g) (i k : Fin (2 * D.b + 1)) :
    blockMap O D n b ((uB O D).c v g i k) = ((uS O D.K n).toLoc.block D b).c v g i k :=
  congrArg (fun B : Blk D (𝒰 O D.K n) => B.c v g i k) (map_blockMap (O := O) h)

omit hV U in
theorem blockMap_δ (v : DistinguishedWildPrimes D) (g) (i : Fin D.N) :
    blockMap O D n b ((uB O D).δ v g i) = ((uS O D.K n).toLoc.block D b).δ v g i :=
  congrArg (fun B : Blk D (𝒰 O D.K n) => B.δ v g i) (map_blockMap (O := O) h)

theorem y_out (v : WildPrime D.K) (g : ArtinAllFields.Gal.Dec v.1) (i k : Fin (n + 1)) (hO : ArtinAllFields.Gal.Out (ArtinAllFields.Gal.up v.1) i k) :
    ((uS O D.K n).c v g).y i k ∈ LevelOneVanishingIdeal V 𝔶 S b := by
  by_cases hw : (blk D b).wt v i = none ∨ (blk D b).wt v k = none
  · rw [← plainToLadder_y]
    exact plainToLadder_onC_mem hV U h (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (BlockTri.tri v g i k hO hw))))
  rw [not_or] at hw
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hw.1
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hw.2
  obtain ⟨⟨hv, bi, ib⟩, -⟩ := FlaggedLoci.blk_wt.1 hx
  obtain ⟨⟨-, bk, kb⟩, -⟩ := FlaggedLoci.blk_wt.1 hy
  let v' : DistinguishedWildPrimes D := ⟨v, hv⟩
  let i' : Fin (2 * D.b + 1) := ⟨i - b, by omega⟩
  let k' : Fin (2 * D.b + 1) := ⟨k - b, by omega⟩
  have si : (sh b i' : Fin (n + 1)) = i := Fin.ext (by rw [FlaggedLoci.sh_val i' h]; simp only [i']; omega)
  have sk : (sh b k' : Fin (n + 1)) = k := Fin.ext (by rw [FlaggedLoci.sh_val k' h]; simp only [k']; omega)
  have hO' : ArtinAllFields.Gal.Out (ArtinAllFields.Gal.up v'.1.1) i' k' := by
    unfold ArtinAllFields.Gal.Out at hO ⊢
    split_ifs at hO ⊢ <;> simp only [Fin.lt_def, i', k'] at hO ⊢ <;> omega
  have gen : (uB O D).c v' g i' k' ∈ ordinaryBlockIdeal O D :=
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v', g, i', k', Or.inl ⟨hO', rfl⟩⟩))
  have m := blockMap_mem hV U h (triangularIdeal_le_of_isLocal hV gen)
  rw [blockMap_c h, block_c_apply, si, sk] at m
  refine Q_cancel hV U h ?_ m
  split_ifs
  exacts [wt_notMem hV U h i' k', wt_notMem hV U h k' i']

theorem y_diag (v : WildPrime D.K) (g : ArtinAllFields.Gal.Dec v.1) (hg : ↑g ∈ ArtinAllFields.Gal.Tors v.1) (i : Fin (n + 1)) :
    ((uS O D.K n).c v g).y i i - 1 ∈ LevelOneVanishingIdeal V 𝔶 S b := by
  have d1 := sols_le_Q hV U h (tors_δ_mem (O := O) (S := S) v g hg i)
  rw [show ((uS O D.K n).c v g).y i i - 1 = (((uS O D.K n).c v g).y i i - (uS O D.K n).δ v g i) +
    ((uS O D.K n).δ v g i - 1) by ring]
  refine add_mem ?_ d1
  by_cases hw : (blk D b).wt v i = none
  · rw [← plainToLadder_y, ← plainToLadder_δ, ← map_sub]
    exact plainToLadder_onC_mem hV U h (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (BlockTri.chr v g i hw))))
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hw
  obtain ⟨⟨hv, bi, ib⟩, -⟩ := FlaggedLoci.blk_wt.1 hx
  let v' : DistinguishedWildPrimes D := ⟨v, hv⟩
  let i' : Fin (2 * D.b + 1) := ⟨i - b, by omega⟩
  have si : (sh b i' : Fin (n + 1)) = i := Fin.ext (by rw [FlaggedLoci.sh_val i' h]; simp only [i']; omega)
  have gen : (uB O D).c v' g i' i' - (uB O D).δ v' g i' ∈ ordinaryBlockIdeal O D :=
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v', g, i', i', Or.inr rfl⟩))
  have m := blockMap_mem hV U h (triangularIdeal_le_of_isLocal hV gen)
  rw [map_sub, blockMap_c h, blockMap_δ h, block_c_apply, si] at m
  have e : ((uS O D.K n).toLoc.block D b).δ v' g i' = (uS O D.K n).δ v g i := by
    show (uS O D.K n).δ v g (sh b i') = _
    rw [si]
  rw [e] at m
  split_ifs at m <;> simpa only [wt_self, one_mul] using m

theorem e_mem (v : WildPrime D.K) (g : ArtinAllFields.Gal.Dec v.1) (hg : ↑g ∈ ArtinAllFields.Gal.Tors v.1) (j : Fin n) :
    ((uS O D.K n).c v g).e j ∈ LevelOneVanishingIdeal V 𝔶 S b := by
  have hm := minor_sub_one_mem (LevelOneVanishingIdeal V 𝔶 S b) (uS O D.K n).t ((uS O D.K n).c v g).y (ArtinAllFields.Gal.up v.1)
    (y_out hV U h v g) (y_diag hV U h v g hg) j
  have ha := sols_le_Q hV U h (tors_a_mem (O := O) (S := S) v g hg j)
  refine Q_cancel hV U h (t_notMem (b := b) U j) ?_
  have := sub_mem hm ha
  unfold ArtinAllFields.Gal.El.a at this
  exact LocalRingUniversalProperty.of_eq this (by ring)

theorem J1_le : blockTriangularIdeal O D n b S ⊔ (V 1).map (blockMap O D n b) ≤ LevelOneVanishingIdeal V 𝔶 S b := by
  refine sup_le (sup_le (sols_le_Q hV U h) (Ideal.span_le.2 fun r hr => ?_))
    (Ideal.map_le_iff_le_comap.2 fun x hx => blockMap_mem hV U h hx)
  cases hr with
  | tri v g i k a c => exact y_out hV U h v g i k a
  | chr v g i c =>
    rw [← plainToLadder_y, ← plainToLadder_δ, ← map_sub]
    exact plainToLadder_onC_mem hV U h (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (BlockTri.chr v g i c))))
  | tors v g j a c => exact e_mem hV U h v g a j

theorem Y_le_Q : (blk D b).locus 𝔶 S ≤ LevelOneVanishingIdeal V 𝔶 S b := by
  have g := hV.ribbon U h
  rw [← g.one]
  exact LocalRingUniversalProperty.sat_sat (Y_prime (b := b) U) (J1_le hV U h)

theorem plain_one (sm : SmoothAt (plainToLadder O D n) (plainSolutionIdeal O 0 D.K.G S) (sols O n S) ((blk D b).locus 𝔶 S)) :
    ((blk D b).locus 𝔶 S).comap (plainToLadder O D n) ≤ sat (onC V S 1 n b) (((blk D b).locus 𝔶 S).comap (plainToLadder O D n)) := by
  intro r hr
  have k := Y_le_Q hV U h hr
  have le : (onC V S 1 n b).map (plainToLadder O D n) ≤ (blk D b).locus 𝔶 S := by
    have := plainCurve_le_comap_galois hV U h 1
    rw [(hV.ribbon U h).one] at this
    exact Ideal.map_le_iff_le_comap.2 this
  have := smooth_descend_quot sm (onC V S 1 n b) le k
  have e : plainSolutionIdeal O 0 D.K.G S ⊔ onC V S 1 n b = onC V S 1 n b :=
    sup_eq_right.2 (show plainSolutionIdeal O 0 D.K.G S ≤ onC V S 1 n b from le_sup_left.trans le_sup_left)
  rwa [e] at this
end

end ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
