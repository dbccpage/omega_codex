import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.SpecialPoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  (σ : Spot Th S j) {v : S.primes} {s : σ.B →+* σ.B}
open Fld.Lev

theorem perm_emb {N : ℕ} (π : Equiv.Perm (Fin N)) (i) (a : S.H) :
    S.perm v π (S.emb i a) = S.emb i a * (S.emb (π i) (S.part {v} a) / S.emb i (S.part {v} a)) := by
  refine funext fun l => S.ext_proj fun w => ?_
  change S.proj w (S.part {v}ᶜ (S.emb i a l) * S.part {v} (S.emb i a (π.symm l))) =
    S.proj w (S.emb i a l * (S.emb (π i) (S.part {v} a) l / S.emb i (S.part {v} a) l))
  simp only [Sd.emb_apply, Equiv.symm_apply_eq]
  split_ifs <;> by_cases h : w = v <;> simp [S.proj_part, h]

theorem part_eq (a : S.H) : S.part {v} a = S.incl v.1 (S.proj v a) := S.ext_proj fun w => by
  rcases eq_or_ne w v with rfl | h
  · simp [S.proj_part]
  · simp [S.proj_part, h, S.proj_incl_of_ne (Subtype.val_injective.ne h)]

def rt (a : S.H) : σ.Bˣ := σ.δ.chr (S.emb j.castSucc a / S.emb j.succ a)

theorem rt_mul_chr_succ_eq_chr_castSucc (a) : (rt σ a : σ.B) * σ.δ.chr (S.emb j.succ a) = σ.δ.chr (S.emb j.castSucc a) := by
  rw [← Units.val_mul, rt, map_div, div_mul_cancel]

theorem coll_le {K : Ideal σ.B} : σ.coll v j.castSucc ≤ K ↔ ∀ x, (rt σ (S.incl v.1 x) : σ.B) - 1 ∈ K :=
  Box.ideal_le.trans (forall_congr' fun _ => by rw [ContinuationLifting.u_sub, Sd.character_eq_one_iff_sub_one_mem, Ideal.mem_comap, map_sub, map_one]; rfl)

theorem map_IU_le_iff {K : Ideal σ.B} {i} : (S.GlobalCharacterIdeal O i).map σ.δ ≤ K ↔ ∀ a ∈ S.U, σ.u i a ∈ K := by
  rw [GlobalCharacterIdeal, Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff, Set.image_subset_iff]; rfl

theorem u_mem {a} (h : a ∈ S.U) : σ.u j.succ a ∈ σ.I := (map_IU_le_iff σ).1 le_rfl a h

theorem subsequentParameterIdeal_le_iff {K : Ideal σ.B} : σ.subsequentParameterIdeal ≤ K ↔ ∀ i > j.succ, ∀ a ∈ S.U, σ.u i a ∈ K := by
  simp only [Spot.subsequentParameterIdeal, Ideal.map_iSup, iSup_le_iff, map_IU_le_iff]

theorem low_le : lowIdeal Th j σ.δ ≤ RingHom.ker σ.π := σ.ker ▸ le_sup_left
theorem I_le : σ.I ≤ lowIdeal Th j σ.δ := le_sup_of_le_right (Ideal.map_mono (le_sup_of_le_right (le_iSup₂_of_le j.succ le_rfl le_rfl)))
theorem tors_le : (tors O _).map σ.δ ≤ RingHom.ker σ.π := le_trans (le_sup_of_le_right (Ideal.map_mono le_sup_left)) (low_le σ)
theorem p_mem : (p : σ.B) ∈ maximalIdeal σ.B := map_natCast σ.δ p ▸ σ.eis_le p_mem_eis

theorem π_unit {a} (h : a ∈ S.U) : σ.π (σ.δ.chr (S.emb j.succ a)) = 1 :=
  ((RingHom.sub_mem_ker_iff _).1 (low_le σ (I_le σ (u_mem σ h)))).trans (map_one _)

variable {σ} (sp : σ.IsReflectionTransition v j.castSucc s)
include sp

theorem s_chr (t) : s (σ.δ.chr t) = σ.δ.chr (S.perm v (Equiv.swap j.castSucc j.succ) t) := by
  rw [← Pt.coe_chr_map, sp.map, Pt.chr_pull]

theorem s_u {a} (h : S.proj v a = 1) (i) : s (σ.u i a) = σ.u i a := by
  rw [Spot.u, map_sub, s_chr sp, perm_emb, part_eq, h]; simp

theorem s_sub (a) : s (σ.u j.succ a) - σ.u j.succ a = σ.δ.chr (S.emb j.succ a) * (rt σ (S.part {v} a) - 1) := by
  rw [Spot.u, map_sub, s_chr sp, perm_emb, map_mul, Equiv.swap_apply_right, Units.val_mul, rt, map_one]; ring

theorem invol (x) : s (s x) = x := by
  refine RingHom.congr_fun (σ.stalk.etale.ext (x := s.comp s) (y := .id _) (maximalIdeal _) (Ideal.le_radical (p_mem σ)) ?_ fun x =>
    sub_add_sub_cancel (s (s x)) _ _ ▸ add_mem (sp.res (s x)) (sp.res x)) x
  change (σ.δ.map s).map s = σ.δ
  rw [sp.map, ← Pt.map_pull, sp.map, Pt.pull_pull]
  convert σ.δ.pull_id
  refine DFunLike.ext _ _ fun t => funext fun l => S.ext_proj fun w => ?_
  have e (π) (t : S.Tor (n + 2)) (i) : S.perm v π t i = S.part {v}ᶜ (t i) * S.part {v} (t (π⁻¹ i)) := rfl
  by_cases h : w = v <;> simp [e, S.proj_part, h]

theorem s_tors : (tors O _).map σ.δ ≤ ((tors O _).map σ.δ).comap s := by
  rw [tors, Pt.map_augIdeal, Ideal.span_le]
  rintro _ ⟨t, h, rfl⟩
  refine Ideal.mem_comap.2 ?_
  rw [map_sub, map_one, s_chr sp]
  exact Ideal.subset_span ⟨_, (S.perm v _).toMonoidHom.isOfFinOrder h, rfl⟩

theorem sub_mem_coll (x) : s x - x ∈ σ.coll v j.castSucc := by
  have H := (coll_le σ (v := v)).1 le_rfl
  generalize σ.coll v j.castSucc = K at H
  rw [← Ideal.Quotient.eq]
  nontriviality
  let q := Ideal.Quotient.mk K
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  refine RingHom.congr_fun (σ.stalk.etale.ext (x := q.comp s) (y := q) (maximalIdeal _) (Ideal.le_radical (map_nonunit q _ (p_mem σ))) ?_
    fun x => map_nonunit q _ (sp.res x)) x
  change (σ.δ.map s).map q = σ.δ.map q
  replace H (x) : (σ.δ.map q).chr (S.emb j.castSucc (S.incl v.1 x) / S.emb j.succ (S.incl v.1 x)) = 1 := Units.ext (Ideal.Quotient.eq.2 (H x))
  simp only [map_div, div_eq_one] at H
  rw [sp.map, ← Pt.map_pull]
  refine (Pt.pull_congr (p := p) _ fun t => ?_).trans (Pt.pull_id _)
  rw [show t = ∏ i, S.emb i (t i) from (Finset.univ_prod_mulSingle t).symm]
  simp only [map_prod, perm_emb, part_eq, Equiv.swap_apply_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h h <;> simp [h, H]

end ArtinAllFields.EisensteinContinuation₃.WildCollision
