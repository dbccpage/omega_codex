import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.WideLevels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
namespace ArtinSoluble.L.Purity₂.Mod
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

def Wide (N : Subgroup (𝔾 p)) (S : Set (Place p)) : Prop := ∀ M : LimitField p, N ≤ M.toSubgroup → M ≤ D.K →
  ∀ T, IsLevel M.toSubgroup T → S ⊆ T → D.pR ⊆ T → Multivectors.Wide D.B D.pR (1 : Fam.Ch M) T

theorem good_one (M : LimitField p) (le : M ≤ D.K) : ∃ S : SliceTheory.SliceModulus D, ∀ T ⊇ S.S, Multivectors.Wide D.B D.pR (1 : Fam.Ch M) T := by
  obtain ⟨x, xM, -, x1, gx⟩ := D.exists_goodElt (one_mem _) M
  rw [one_mul] at gx
  obtain ⟨Q, hQ, fr, W⟩ := Multivectors.WideEx.exists_wide D.B (L := M) D.p_ne_two (D.K_complex.mono le) D.isOpen_goodElt fun g hg =>
    Subgroup.le_topologicalClosure _ (by
      by_cases e : D.toΓ ⟨g, le hg.1⟩ = 1
      · have m : x ∈ M.toSubgroup ⊓ epsKer p := ⟨xM, mem_epsKer.2 x1⟩
        refine (Subgroup.mul_mem_cancel_right _ (x := x) (Subgroup.subset_closure (Set.mem_inter gx m))).1
          (Subgroup.subset_closure ⟨⟨le (mul_mem hg m).1, ?_⟩, mul_mem hg m⟩)
        show D.toΓ (⟨g, le hg.1⟩ * ⟨x, le xM⟩) ≠ 1
        rw [map_mul, e, one_mul]; exact gx.2
      · exact Subgroup.subset_closure ⟨⟨_, e⟩, hg⟩)
  have R := D.isGoodModulus_basePlaces
  let G : Set (Place p) := {w | D.Good w ∧ w.char ∈ Place.char '' Q}
  have st {g w} (hg : g ∈ D.F) (h : w ∈ G) : g • w ∈ G := ⟨(D.good_smul hg).2 h.1, by simpa using h.2⟩
  refine ⟨⟨⟨D.pR ∪ G, R.toIsLevel.union ⟨fun g h _ => st (D.K_le_F h), hQ.finite.subset (Set.image_subset_iff.2 fun _ h => h.2)⟩⟩,
    fun _ h => .inl (.inr h), fun w => Or.imp (D.conjStable_basePlaces w) (st D.c_mem_F), fun w h n => h.elim (D.R_good <| ·.resolve_left n) (·.1)⟩,
    fun T h => W _ T (fun _ m => h (.inl m)) (fun _ m => h (.inl (.inl m))) fun w m => h (.inr ⟨?_, w, m, rfl⟩)⟩
  obtain ⟨v, ⟨g, hg, rfl⟩, good⟩ := fr w m
  exact (D.good_smul (D.K_le_F (le hg))).2 good

theorem exists_good (N : LimitField p) : ∃ T : SliceTheory.SliceModulus D, Wide D N.toSubgroup T.S := by
  have := (good_one D D.K le_rfl).nonempty
  have : Finite {M : LimitField p // N.toSubgroup ≤ M.toSubgroup ∧ M ≤ D.K} :=
    .of_injective (fun M (x : 𝔾 p ⧸ N.toSubgroup) => x.out ∈ M.1.toSubgroup) fun M M' e => Subtype.ext (OpenSubgroup.ext fun x => by
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup x
      have := congrFun e x
      simp only [hn, mul_mem_cancel_right (M.2.1 n.2), mul_mem_cancel_right (M'.2.1 n.2)] at this
      exact this.to_iff)
  choose S h using fun M : {M : LimitField p // N.toSubgroup ≤ M.toSubgroup ∧ M ≤ D.K} => good_one D M.1 M.2.2
  obtain ⟨T, le⟩ := Finite.exists_le S
  exact ⟨T, fun M a b U _ sub _ => h ⟨M, a, b⟩ U (Set.Subset.trans (le _) sub)⟩

theorem exists_wide (N : LimitField p) : ∃ S, IsLevel D.K.toSubgroup S ∧ Wide D N.toSubgroup S := 
  let ⟨T, h⟩ := exists_good D N; ⟨_, T.lv.level, h⟩

theorem exists_wide_modulus {N : D.Layer} (safe : N.Safe) : ∃ T : SliceTheory.SliceModulus D, Wide D N.U.toSubgroup T.S := exists_good D N.U

end ArtinSoluble.L.Purity₂.Mod
