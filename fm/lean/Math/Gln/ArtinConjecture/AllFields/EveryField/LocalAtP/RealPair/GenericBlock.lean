import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Ratios
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O U W : Type} [CommRing O] [IsScal p O] [CommRing U] [CommRing W] {D : Setting p} {A : D.Cls} {n b : ℕ} {𝔠 : Cond D.K}

theorem sat_ploc_eq_comap_ret (c : IsPar 𝔠 n) : sat (conditionLocalIdeal₂ O n 𝔠) (conditionLocalIdeal₂ O n 𝔠.diag) = (sat (𝔠.loc O n) (𝔠.diag.loc O n)).comap (Lo.ret O D n) := by
  have q := Lo.prime_diag (O := O) c
  have q' := q.comap (Lo.inc O D n)
  have le : 𝔠.loc O n ≤ 𝔠.diag.loc O n := sup_le_sup_left (Ideal.span_mono fun r (h : 𝔠.Eqn O _ r) => show 𝔠.diag.Eqn O _ r by
    generalize uL O D.K n = P at h
    cases h with
    | cut v g i k a => exact .cut v g i k (a.imp fun _ h => ⟨trivial, h.2⟩)
    | half v g i k a c => exact .half v g i k a c
    | _ => (with_reducible constructor) <;> trivial) _
  rw [((c.toValid.smooth D.f1 q' (le.trans Lo.inc_le) ((Lo.avoids_comap Lo.map_inc).2 (Lo.avoids_diag c))).regAt FlaggedLoci.reg_coef).sat_eq (c.toValid.prime_diag D.f1) le Lo.inc_le]
  have e {𝔠} (r) : Lo.inc O D n (Lo.ret O D n r) - r ∈ conditionLocalIdeal₂ O n 𝔠 := Lo.inc_ret r
  ext r; rw [Ideal.mem_comap, mem_sat q, mem_sat q']
  refine ⟨fun ⟨u, hu, m⟩ => ⟨Lo.ret O D n u, fun h => hu ((Submodule.sub_mem_iff_right _ (Ideal.mem_comap.1 h)).1 (e u)), by rw [← map_mul]; exact Lo.ret_le c m⟩,
    fun ⟨u, hu, m⟩ => ⟨Lo.inc O D n u, hu, (Submodule.sub_mem_iff_right _ (Ideal.mem_comap.1 (Lo.inc_le m))).1 ?_⟩⟩
  rw [map_mul, ← mul_sub]; exact Ideal.mul_mem_left _ _ (e r)

abbrev basePlace (v : DistinguishedWildPrimes D) : DistinguishedWildPrimes D := ⟨base D v, (Lo.base_mem_VV_iff _).2 v.2⟩
def parBlk (P : Blk D U) : Blk D U := ⟨0, fun v g i => P.c (basePlace v) (pl v.1 g) i i, fun v g => tw v.1 (P.c (basePlace v) (pl v.1 g))⟩

theorem parBlk_block (P : Loc D.K n U) : parBlk (P.block D b) = (Lo.parLoc P).block D b := by
  refine Blk.ext rfl (funext₃ fun v g i => ?_) (funext₂ fun v g => ?_) <;> by_cases u : up v.1.1 <;>
    simp [parBlk, Loc.block, Lo.parLoc, Lo.flag, Lo.par, Lo.ys, pl, tw, u, Lo.up_base, toMat_apply, wt_of_le]

theorem blk_comp {σ τ : Type} (f : Ser O σ →ₐ[O] Ser O τ) {P : Blk D _} (m : ∀ a, P.co a ∈ maximalIdeal (Ser O σ)) : f.comp (P.hom O) = (P.map f.toRingHom).hom O :=
  (Blk.hom_map _).symm.trans (congrArg (fun P => (P.map f).hom O) (Blk.map_hom (O := O) m) :)

theorem block_comp {σ τ : Type} (le : b + 2 * D.b ≤ n) {f : Ser O σ →ₐ[O] Ser O τ} {P : Loc D.K n _} {Q} (m : ∀ a, P.co a ∈ maximalIdeal (Ser O σ)) (e : P.map f = Q) :
    f.comp ((P.block D b).hom O) = (Q.block D b).hom O := by rw [blk_comp f (Rep.block_mem D m le), block_map, ← e]; rfl

theorem uQ_co_mem_maximalIdeal (a) : (uQ O D Empty n).co a ∈ maximalIdeal _ := by rw [uQ, Rep.loc_co_of]; exact Ser.X_mem _
theorem uB_co_mem_maximalIdeal (a) : (uB O D).co a ∈ maximalIdeal _ := by rw [uB, Rep.blk_co_of]; exact Ser.X_mem _

theorem parBlk_mem {P : Blk D U} {I : Ideal U} (m : ∀ a, P.co a ∈ I) : ∀ a, (parBlk P).co a ∈ I
  | .w => I.zero_mem
  | .δ v g i => by simpa [Blk.co, parBlk] using m (.c (basePlace v) (pl v.1 g) i i)
  | .c v g i k => by
    by_cases u : up v.1.1
    · simpa [Blk.co, parBlk, tw, u] using m (.c (basePlace v) (pl v.1 g) i k)
    · simpa [Blk.co, parBlk, tw, u, Matrix.one_apply, @eq_comm _ k i] using m (.c (basePlace v) (pl v.1 g) k i)

theorem generic_block (B : Bases O A) (le : b + 2 * D.b ≤ n) (Z) :
    (sat (conditionLocalIdeal₂ O n { RankInduction₂.blk D b with zero := Z }) (conditionLocalIdeal₂ O n (.diag { RankInduction₂.blk D b with zero := Z }))).comap (((uQ O D Empty n).block D b).hom O) =
      (ordinaryBlockComponent O D).comap ((parBlk (uB O D)).hom O) := by
  obtain ⟨𝔜, -⟩ := JetLifting.exists_chain B
  obtain ⟨S, U⟩ := (𝔜.base 0 n).eventually_isUnobstructed.exists
  have s : Cond.Std { RankInduction₂.blk D b with zero := Z } n b := ⟨fun _ _ _ => rfl, nofun⟩
  have c := Lo.par_blk (D := D) (b := b) (n := n)
  have e {U : Type} [CommRing U] (f : 𝔹 O D →+* U) (P) : (parBlk (D := D) P).map f = parBlk (P.map f) := Blk.ext f.map_zero rfl (funext₂ fun _ _ => tw_map _ _)
  rw [sat_ploc_eq_comap_ret ⟨s.valid, c.wt, c.cut, c.mem⟩, ← U.comap_locus (U.at_of_std s), ← U.comap_blockMap le s nofun fun _ _ => nofun, Ideal.comap_comapₐ (Lo.ret O D n),
    Ideal.comap_comapₐ, Ideal.comap_comapₐ, blk_comp _ (parBlk_mem uB_co_mem_maximalIdeal), e,
    block_comp (Q := Lo.parLoc (uS O D.K n).toLoc) le uQ_co_mem_maximalIdeal (by rw [Lo.map_comp, Lo.map_ret, Lo.parLoc_map _ (map_zero _), map_toLoc]), ← parBlk_block, ← map_blockMap le]
  rfl

theorem triB_le_ordB : ordinaryBlockIdeal O D ≤ ordinaryBlockComponent O D := fun r h => by
  have c (v g) {i k} (ne : i ≠ k) : (uB O D).c v g i k ∈ maximalIdeal _ := by simpa [Blk.co, ne] using uB_co_mem_maximalIdeal (O := O) (.c v g i k)
  refine Ideal.subset_span ⟨1, fun m => (maximalIdeal (𝔹 O D)).one_notMem (sup_le (c := maximalIdeal (𝔹 O D)) (a := ordinaryBlockIdeal O D) (sup_le (le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 inferInstance))
    (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_) m), by rwa [one_mul]⟩
  · rintro _ (rfl | ⟨v, g, i, k, ⟨o, rfl⟩ | rfl⟩)
    exacts [uB_co_mem_maximalIdeal .w, c v g (by rintro rfl; simp [Out] at o), by simpa [Blk.co] using sub_mem (uB_co_mem_maximalIdeal (O := O) (.c v g i i)) (uB_co_mem_maximalIdeal (.δ v g i))]
  · rintro _ ⟨v, g, i, k, ne, rfl⟩; exact c v g ne

end ArtinAllFields.EF.LocalAtP.RealPair
