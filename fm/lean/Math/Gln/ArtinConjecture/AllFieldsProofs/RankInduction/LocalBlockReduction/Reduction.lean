import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalSpaces
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalBlockTriangular
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

variable (O D n b) in
def gL : 𝔹 O D →ₐ[O] 𝕃 O D.K n := ((uL O D.K n).block D b).hom O
variable (O D n b) in
def blockTriIdeal : Ideal (𝕃 O D.K n) := Ideal.span {r | BlockTri D b (uL O D.K n) r}
variable (O D n) in
def localParameterIdeal (Z : Set ℕ) : Ideal (𝕃 O D.K n) := Ideal.span ((uL O D.K n).t '' {j | ↑j ∈ Z})

theorem block_map {R R' : Type} [CommRing R] [CommRing R'] (P : Loc D.K n R) (f : R →+* R') :
    (P.map f).block D b = (P.block D b).map f := by
  ext v g i
  · rfl
  · rfl
  · have e : blockParameter₂ b (2 * D.b) (f ∘ P.t) = f ∘ blockParameter₂ b (2 * D.b) P.t := by
      ext j; simp [blockParameter₂, apply_dite f]
    simp only [Loc.block, Blk.map, Loc.map_c]
    split_ifs <;> simp [toMat_apply, map_wt, ← e] <;> rfl

theorem univLocal_coord_mem_maximalIdeal (a) : (uL O D.K n).co a ∈ maximalIdeal (𝕃 O D.K n) := by
  rw [uL, Rep.loc_co_of]; exact Ser.X_mem a

theorem gL_X (h : b + 2 * D.b ≤ n) (a) : gL O D n b (Ser.X O a) = ((uL O D.K n).block D b).co a :=
  Ser.ev_X (Rep.block_mem D univLocal_coord_mem_maximalIdeal h) a

theorem blockMap_X (h : b + 2 * D.b ≤ n) (a) : blockMap O D n b (Ser.X O a) = ((uS O D.K n).block D b).co a :=
  Ser.ev_X (Rep.block_mem D (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)) h) a

theorem toLoc_gL (h : b + 2 * D.b ≤ n) : (toLoc O D.K n).comp (gL O D n b) = blockMap O D n b := by
  refine Ser.hom_ext _ _ fun a => ?_
  rw [AlgHom.comp_apply, gL_X h, blockMap_X h, ← Rep.blk_co_map, ← map_toLoc]
  exact congrArg (fun P => Blk.co P a) (block_map (uL O D.K n) (toLoc O D.K n).toRingHom).symm

theorem map_blockTri {B B' F : Type} [CommRing B] [CommRing B'] [FunLike F B B'] [RingHomClass F B B'] (P : Loc D.K n B) (f : F) :
    (Ideal.span {r | BlockTri D b P r}).map f = Ideal.span {r | BlockTri D b (P.map f) r} := by
  refine (Ideal.map_span ..).trans (congrArg _ (subset_antisymm (Set.image_subset_iff.2 fun r h => ?_) fun r h => ?_))
  · cases h with
    | tri v g i k a c => simpa using (.tri v g i k a c : BlockTri D b (P.map f) _)
    | chr v g i a => simpa using (.chr v g i a : BlockTri D b (P.map f) _)
    | tors v g j a c => simpa using (.tors v g j a c : BlockTri D b (P.map f) _)
  · cases h with
    | tri v g i k a c => exact ⟨_, .tri v g i k a c, by simp⟩
    | chr v g i a => exact ⟨_, .chr v g i a, by simp⟩
    | tors v g j a c => exact ⟨_, .tors v g j a c, by simp⟩

theorem btri_eq_sols_sup_map_blockTriIdeal (S : D.K.Lev) : blockTriangularIdeal O D n b S = sols O n S ⊔ (blockTriIdeal O D n b).map (toLoc O D.K n) := by
  rw [blockTriangularIdeal, blockTriIdeal, map_blockTri (uL O D.K n) (toLoc O D.K n), map_toLoc]

theorem tIdeal_eq (Z : Set ℕ) : tIdeal O D n Z = (localParameterIdeal O D n Z).map (toLoc O D.K n) := by
  rw [tIdeal, localParameterIdeal, Ideal.map_span, Set.image_image]
  simp only [FlaggedLoci.toLoc_t]

theorem blockMap_map (h : b + 2 * D.b ≤ n) (J : Ideal (𝔹 O D)) :
    J.map (blockMap O D n b) = (J.map (gL O D n b)).map (toLoc O D.K n) := by
  rw [← toLoc_gL h]; exact (Ideal.map_map (gL O D n b).toRingHom (toLoc O D.K n).toRingHom).symm

variable (O D n b) in
def blockTriangularLocalIdeal (Z : Set ℕ) : Ideal (𝕃 O D.K n) := blockTriIdeal O D n b ⊔ (blks O D).map (gL O D n b) ⊔ localParameterIdeal O D n Z

theorem target_eq (h : b + 2 * D.b ≤ n) (S : D.K.Lev) (Z : Set ℕ) :
    blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z = sols O n S ⊔ (blockTriangularLocalIdeal O D n b Z).map (toLoc O D.K n) := by
  rw [btri_eq_sols_sup_map_blockTriIdeal, tIdeal_eq, blockMap_map h, blockTriangularLocalIdeal]
  simp only [Ideal.map_sup, sup_assoc]

theorem reduce {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (q : 𝔭.IsPrime) (l' : 𝔭 ≤ 𝔶) {Z : Set ℕ}
    (mem : blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z ≤ 𝔭)
    (loc : SmoothAt (gL O D n b) (blks O D) (locs O D.K n ⊔ blockTriangularLocalIdeal O D n b Z) (𝔭.comap (toLoc O D.K n))) :
    SmoothAt (blockMap O D n b) (blks O D) (blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z) 𝔭 := by
  rw [target_eq h] at mem ⊢
  have s := (U.smooth.mono q (le_sup_left.trans mem) l').sup (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans mem))
  have := s.comp loc
  rwa [toLoc_gL h] at this
