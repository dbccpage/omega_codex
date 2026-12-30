import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Points
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Operations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.UniversalSolutionMap
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem map_plainToLadder : (uP O D Empty n).map (plainToLadder O D n) = plain (uS O D.K n) Empty.elim :=
  Pl.map_hom (Pl.plain_mem (fun a => Rep.universalSolution_coord_mem_maximalIdeal a) (fun a => a.elim))

theorem plainToLadder_w : plainToLadder O D n (uP O D Empty n).w = (uS O D.K n).w := congrArg (·.w) (map_plainToLadder (O := O) (D := D) (n := n))

omit [IsScal p O] in
theorem plain_dat : (plain (uS O D.K n) (Empty.elim : Empty → 𝒰 O D.K n)).toSol.dat = (uS O D.K n).dat := rfl

theorem data_local : IsLocalHom (data O D.K n) :=
  (Ser.isLocalHom_iff _).2 fun a => by rw [data, Dat.hom, Ser.ev_X (Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal)]; exact Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal a

theorem plainToLadder_comp_dataP : (plainToLadder O D n).comp (plainDataHom O D n) = data O D.K n := by
  have := data_local (O := O) (D := D) (n := n)
  refine (Ser.hom_ext _ _ fun i => ?_).symm
  have m : ∀ a, (uP O D Empty n).toSol.co a ∈ IsLocalRing.maximalIdeal _ := fun a => Pl.uP_mem' (.inl a)
  rw [AlgHom.comp_apply, plainDataHom, data, Dat.hom, Ser.ev_X (Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal)]
  show _ = plainToLadder O D n (Ser.ev O (uP O D Empty n).toSol.dat.co (Ser.X O i))
  rw [Ser.ev_X (Rep.dat_mem m), ← Rep.dat_co_map]
  show _ = ((uP O D Empty n).toSol.dat.map (plainToLadder O D n).toRingHom).co i
  rw [← Sol.dat_map]
  show _ = ((uP O D Empty n).map (plainToLadder O D n)).toSol.dat.co i
  rw [map_plainToLadder, plain_dat]

section
variable {R R' : Type} [CommRing R] [CommRing R']
omit [IsScal p O] in
theorem block_map (P : Loc D.K n R) (f : R →+* R') (b : ℕ) : (Loc.block D P b).map f = Loc.block D (P.map f) b := by
  have hs : ⇑f ∘ blockParameter₂ b (2 * D.b) P.t = blockParameter₂ b (2 * D.b) (⇑f ∘ P.t) := funext fun j => by
    simp only [Function.comp_apply, blockParameter₂]; split_ifs <;> simp
  simp only [Loc.block, Blk.map, Loc.map, Par.map, ArtinAllFields.Gal.El.map]
  congr 1
  funext v g
  split_ifs
  · rw [ArtinAllFields.Gal.map_toMat, hs, Matrix.submatrix_map]
  · rw [Matrix.transpose_map, ArtinAllFields.Gal.map_toMat, hs, Matrix.transpose_map, Matrix.submatrix_map]
end

theorem blockMap_local {b : ℕ} (h : b + 2 * D.b ≤ n) : IsLocalHom (blockMap O D n b) :=
  (Ser.isLocalHom_iff _).2 fun a => by
    rw [blockMap, Blk.hom, Ser.ev_X (Rep.block_mem D (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)) h)]
    exact Rep.block_mem D (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)) h a

theorem plainToLadder_comp_blockP {b : ℕ} (h : b + 2 * D.b ≤ n) : (plainToLadder O D n).comp (blockP O D n b) = blockMap O D n b := by
  have := blockMap_local (O := O) h
  refine (Ser.hom_ext _ _ fun i => ?_).symm
  have m : ∀ a, (uP O D Empty n).toLoc.co a ∈ IsLocalRing.maximalIdeal _ := fun a => Pl.uP_mem' (.inl (.loc a))
  rw [AlgHom.comp_apply, blockP, blockMap, Blk.hom, Blk.hom, Ser.ev_X (Rep.block_mem D (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)) h),
    Ser.ev_X (Rep.block_mem D m h)]
  show _ = plainToLadder O D n ((Loc.block D (uP O D Empty n).toLoc b).co i)
  rw [← Rep.blk_co_map]
  show _ = ((Loc.block D (uP O D Empty n).toLoc b).map (plainToLadder O D n).toRingHom).co i
  rw [block_map]
  show _ = (Loc.block D ((uP O D Empty n).map (plainToLadder O D n)).toLoc b).co i
  rw [map_plainToLadder]; rfl

theorem plainToLadder_y (v g i k) : plainToLadder O D n (((uP O D Empty n).c v g).y i k) = ((uS O D.K n).c v g).y i k :=
  congrArg (fun P : Pl D Empty n (𝒰 O D.K n) => (P.c v g).y i k) (map_plainToLadder (O := O) (D := D) (n := n))

theorem plainToLadder_δ (v g i) : plainToLadder O D n ((uP O D Empty n).δ v g i) = (uS O D.K n).δ v g i :=
  congrArg (fun P : Pl D Empty n (𝒰 O D.K n) => P.δ v g i) (map_plainToLadder (O := O) (D := D) (n := n))

theorem plainToLadder_e (v g j) : plainToLadder O D n (((uP O D Empty n).c v g).e j) = 0 :=
  congrArg (fun P : Pl D Empty n (𝒰 O D.K n) => (P.c v g).e j) (map_plainToLadder (O := O) (D := D) (n := n))

theorem blockP_w {b : ℕ} (h : b + 2 * D.b ≤ n) : blockP O D n b (uB O D).w = (uP O D Empty n).w :=
  congrArg (·.w) (Blk.map_hom (Rep.block_mem D (fun a => Pl.uP_mem' (.inl (.loc a))) h) :
    (uB O D).map (blockP O D n b) = Loc.block D (uP O D Empty n).toLoc b)

theorem plainToLadder_blockTri {b : ℕ} {r} (h : BlockTri D b (uP O D Empty n).toLoc r) :
    plainToLadder O D n r ∈ Ideal.span {r | BlockTri D b (uS O D.K n).toLoc r} := by
  cases h with
  | tri v g i k a c => rw [plainToLadder_y]; exact Ideal.subset_span (BlockTri.tri v g i k a c)
  | chr v g i c => rw [map_sub, plainToLadder_y, plainToLadder_δ]; exact Ideal.subset_span (BlockTri.chr v g i c)
  | tors v g j a c => rw [plainToLadder_e]; exact zero_mem _

end ArtinAllFieldsProofs.ThinOperatorCompressionProduct.UniversalSolutionMap
