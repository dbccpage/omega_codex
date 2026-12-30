import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockReduction.TriangularBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalBlockTriangular
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

variable (O D n b) in
structure Pt (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n)) : Prop where
  prime : 𝔮.IsPrime
  le : locs O D.K n ⊔ blockTriangularLocalIdeal O D n b Zt ≤ 𝔮
  flag : (blk D b).loc O n ≤ 𝔮
  avoids : (uL O D.K n).Avoids O 1 𝔮
  h0 : (p : 𝕃 O D.K n) ∉ 𝔮
  whole : ∀ j : Fin n, b ≤ j.1 → j.1 < b + 2 * D.b → (uL O D.K n).t j ∉ 𝔮

variable (O D n b) in
def LocalBlock : Prop :=
  ∀ (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n)), Pt O D n b Zt 𝔮 → SmoothAt (gL O D n b) (blks O D) (locs O D.K n ⊔ blockTriangularLocalIdeal O D n b Zt) 𝔮

theorem blockTriangular_le_all_block (S : D.K.Lev) : blockTriangularIdeal O D n b S ≤ (blk D b).all O n S := by
  refine sup_le le_sup_left (le_sup_right.trans' (Ideal.span_le.2 fun r h => ?_))
  cases h with
  | tri v g i k o _ => exact Ideal.subset_span (Cond.Eqn.tri v g i k o)
  | chr v g i _ => exact Ideal.subset_span (Cond.Eqn.chr v g i)
  | tors v g j m _ => exact Ideal.subset_span (Cond.Eqn.tors v g j m)

theorem pt_of {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n)
    (N : Nice ((blk D b).all O n S) 𝔭 𝔶) (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (w : Whole b 𝔭) {Z : Set ℕ}
    (hZ : tIdeal O D n Z ≤ 𝔭) : Pt O D n b Z (𝔭.comap (toLoc O D.K n)) := by
  have q := N.prime
  have mem : blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z ≤ 𝔭 :=
    sup_le (sup_le ((blockTriangular_le_all_block S).trans N.ge) (map_blocks_le_of_nice h N)) hZ
  rw [target_eq h] at mem
  refine ⟨q.comap _, sup_le ((localIdeal_le_comap_solutionIdeal (S := S)).trans (Ideal.comap_mono (le_sup_left.trans mem)))
    (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans mem)), ?_, FlaggedLoci.avoids_comap.2 N.avoids, ?_, fun j a c => ?_⟩
  · refine sup_le ((localIdeal_le_comap_solutionIdeal (S := S)).trans (Ideal.comap_mono ((le_sup_left : sols O n S ≤ _).trans N.ge))) ?_
    rw [← Ideal.map_le_iff_le_comap, FlaggedLoci.map_ideal]
    exact (le_sup_right : (blk D b).ideal O (uS O D.K n).toLoc ≤ (blk D b).all O n S).trans N.ge
  · rw [Ideal.mem_comap, map_natCast]; exact h0
  · rw [Ideal.mem_comap, FlaggedLoci.toLoc_t]; exact w j a c

theorem smooth_block_of (LB : LocalBlock O D n b) {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S)
    (h : b + 2 * D.b ≤ n) (N : Nice ((blk D b).all O n S) 𝔭 𝔶) (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (w : Whole b 𝔭) {Z : Set ℕ}
    (hZ : tIdeal O D n Z ≤ 𝔭) :
    SmoothAt (blockMap O D n b) (blks O D) (blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z) 𝔭 :=
  reduce U h N.prime N.le (sup_le (sup_le ((blockTriangular_le_all_block S).trans N.ge) (map_blocks_le_of_nice h N)) hZ)
    (LB Z _ (pt_of U h N h0 w hZ))

open Classical in
variable (D b) in
def Zer (v : WildPrime D.K) : Set ℕ := if v ∈ DistinguishedWildPrimes D then {j | j < b ∨ b + 2 * D.b ≤ j} else Set.univ

variable (O D n b) in
def acrossL : Ideal (𝕃 O D.K n) :=
  Ideal.span {r | ∃ (v : WildPrime D.K) (g : Dec v.1) (i k : Fin (n + 1)), Across (Zer D b v) i k ∧ r = ((uL O D.K n).c v g).y i k}

variable (O D n b) in
def K0 (Zt : Set ℕ) : Ideal (𝕃 O D.K n) := locs O D.K n ⊔ blockTriangularLocalIdeal O D n b Zt ⊔ acrossL O D n b

variable (O D n b) in
def BlockDiagonalSmoothOverBlocks : Prop := ∀ (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n)), Pt O D n b Zt 𝔮 →
  SmoothAt (gL O D n b) (blks O D) (K0 O D n b Zt) (𝔮.comap (erase O n (Zer D b)))

variable (O D n b) in
def BlockTriangularSmooth : Prop := ∀ (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n)), Pt O D n b Zt 𝔮 →
  SmoothAt (erase O n (Zer D b)) (K0 O D n b Zt) (locs O D.K n ⊔ blockTriangularLocalIdeal O D n b Zt) 𝔮

end ArtinAllFieldsProofs.LocalBlockTriangular

namespace ArtinAllFieldsProofs.LocalBlockTriangular
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

theorem across_blk (h : b + 2 * D.b ≤ n) (v : DistinguishedWildPrimes D) (i k : Fin (2 * D.b + 1)) :
    ¬ Across (Zer D b v.1) (sh b i : Fin (n + 1)).1 (sh b k : Fin (n + 1)).1 := by
  rintro ⟨j, hj, e⟩
  simp only [Zer, if_pos v.2, Set.mem_ofPred_eq] at hj
  rw [FlaggedLoci.sh_val i h, FlaggedLoci.sh_val k h] at e
  have := i.2; have := k.2
  rcases hj with hj | hj
  · exact absurd (e.2 (by omega)) (by omega)
  · exact absurd (e.1 (by omega)) (by omega)

theorem erase_gL (h : b + 2 * D.b ≤ n) : (erase O n (Zer D b)).comp (gL O D n b) = gL O D n b := by
  let L' : Loc D.K n (𝕃 O D.K n) := { uL O D.K n with c := fun v g =>
    ⟨.of fun i k => if Across (Zer D b v) i k then 0 else ((uL O D.K n).c v g).y i k, ((uL O D.K n).c v g).e⟩ }
  have e1 : erase O n (Zer D b) = L'.hom O := rfl
  have X (a : LCo D.K n) : (uL O D.K n).co a = Ser.X O a := by rw [uL, Rep.loc_co_of]
  have mem : ∀ a, L'.co a ∈ maximalIdeal (𝕃 O D.K n) := by
    rintro (a | j | ⟨v, g, ⟨i, k⟩ | j⟩)
    · exact X (.par a) ▸ Ser.X_mem _
    · exact X (.t j) ▸ Ser.X_mem _
    · by_cases hik : Across (Zer D b v) i k
      · have : i ≠ k := by rintro rfl; obtain ⟨j, -, h⟩ := hik; omega
        simp [L', Loc.co, ElementCoordinate.val, hik, this]
      · have := X (.c v g (.y i k)) ▸ Ser.X_mem (LCo.c v g (.y i k))
        simpa [L', Loc.co, ElementCoordinate.val, hik] using this
    · exact X (.c v g (.e j)) ▸ Ser.X_mem _
  have e2 : (uL O D.K n).map (L'.hom O) = L' := Loc.map_hom mem
  have e3 : L'.block D b = (uL O D.K n).block D b := by
    ext v g i k
    · rfl
    · rfl
    · simp only [Loc.block, L']
      split_ifs
      · simp only [toMat_apply, Matrix.submatrix_apply, Matrix.of_apply, if_neg (across_blk h v _ _)]
      · simp only [Matrix.transpose_apply, toMat_apply, Matrix.submatrix_apply, Matrix.of_apply, if_neg (across_blk h v _ _)]
  refine Ser.hom_ext _ _ fun a => ?_
  rw [AlgHom.comp_apply, gL_X h, e1, ← Rep.blk_co_map]
  have := block_map (b := b) (uL O D.K n) (L'.hom O).toRingHom
  rw [show ((uL O D.K n).block D b).map (L'.hom O) = ((uL O D.K n).block D b).map (L'.hom O).toRingHom from rfl, ← this]
  change (((uL O D.K n).map (L'.hom O)).block D b).co a = _
  rw [e2, e3]

theorem localBlock_of (h : b + 2 * D.b ≤ n) (hA : BlockDiagonalSmoothOverBlocks O D n b) (hB : BlockTriangularSmooth O D n b) : LocalBlock O D n b := fun Zt 𝔮 P => by
  have := (hB Zt 𝔮 P).comp (hA Zt 𝔮 P)
  rwa [erase_gL h] at this
end ArtinAllFieldsProofs.LocalBlockTriangular
