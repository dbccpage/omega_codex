import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.PassageToLevi
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
noncomputable section
namespace ArtinAllFields.EF.Op.Bd.LatticeCount
open Ch ArtinAllFields.Cx Module
open ArtinAllFields.Bd.LatticeCount₂ (image_pairUp_flag)
variable {n n' : ℕ} {K : Type} [Field K] [NumberField K] {b : Bool}

theorem mem_end {x : Fin (n + n') → K} : x ∈ endSub n n' K b ↔ if b then ∀ i, x (Fin.natAdd n i) = 0 else ∀ i, x (Fin.castAdd n' i) = 0 := by
  simp only [Sh.Face.mem_endSub, funext_iff]; rfl

theorem dims (G : CoordSubspace K (n + n')) :
    finrank K (G.map (LinearMap.funLeft K K (Fin.castAdd n'))) + finrank K ↥(G ⊓ endSub n n' K false) = finrank K G ∧
    finrank K (G.map (LinearMap.funLeft K K (Fin.natAdd n))) + finrank K ↥(G ⊓ endSub n n' K true) = finrank K G := by
  have {a E} {L : (Fin (n + n') → K) →ₗ[K] Fin a → K} (e : LinearMap.ker L = E) : finrank K (G.map L) + finrank K ↥(G ⊓ E) = finrank K G := by
    rw [← (L ∘ₗ G.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, G.range_subtype, LinearMap.ker_comp, e, ← G.map_comap_subtype,
      G.finrank_map_subtype_eq]
  constructor <;> apply this <;> ext x <;> simp [mem_end, funext_iff]

theorem dim_end : finrank K (endSub n n' K b) = if b then n else n' := by
  have := dims (⊤ : CoordSubspace K (n + n'))
  rw [top_inf_eq, top_inf_eq, Submodule.map_top, Submodule.map_top,
    LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castAdd_injective n n')),
    LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective K K _ (Fin.natAdd_injective n' n))] at this
  simp only [finrank_top, finrank_fin_fun] at this
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega

theorem finrank_proj_fst_snd {G : CoordSubspace K (n + n')} (c : G ≤ endSub n n' K b ∨ endSub n n' K b ≤ G) :
    finrank K (pr₁ b G) = min (finrank K G - if b then 0 else n') (if b then n else n + 1) ∧
      finrank K (pr₂ b G) = min (finrank K G - if b then n else 0) (if b then n' + 1 else n') := by
  have le : finrank K G ≤ n + n' := by simpa using G.finrank_le
  have m : finrank K ↥(G ⊓ endSub n n' K b) = min (finrank K G) (finrank K (endSub n n' K b)) := by
    rcases c with l | l
    · rw [inf_of_le_left l, inf_of_le_left (Submodule.finrank_mono l)]
    · rw [inf_of_le_right l, inf_of_le_right (Submodule.finrank_mono l)]
  have z : finrank K ↥(G ⊓ endSub n n' K b ⊓ endSub n n' K !b) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    cases b <;> simp +contextual [mem_end, funext_iff, Fin.forall_fin_add]
  have d := dims G
  have d' := dims (G ⊓ endSub n n' K b)
  rw [dim_end] at m
  cases b
  · rw [show pr₁ false G = G.map (LinearMap.funLeft K K (Fin.castAdd n')) from congrArg (Submodule.map _) (inf_top_eq G),
      show pr₂ false G = (G ⊓ endSub n n' K false).map (LinearMap.funLeft K K (Fin.natAdd n)) from rfl]
    rw [Bool.not_false] at z
    simp only [Bool.false_eq_true, if_false] at m ⊢; omega
  · rw [show pr₂ true G = G.map (LinearMap.funLeft K K (Fin.natAdd n)) from congrArg (Submodule.map _) (inf_top_eq G),
      show pr₁ true G = (G ⊓ endSub n n' K true).map (LinearMap.funLeft K K (Fin.castAdd n')) from rfl]
    rw [Bool.not_true] at z
    simp only [if_true] at m ⊢; omega

variable {v : FibreVertex₂ K (n + n')} {j : SubspaceFlagVertex K (n + n')}

theorem leviVertex_flag_eq_image (hj : endSub n n' K b ∈ j.fl) : (leviVertex b j).1.fl = pr₁ b '' j.fl := by
  simp only [leviVertex, faceVertexRetraction, Vx.map_fl, if_pos hj]
  refine Set.image_congr fun G h => le_antisymm ?_ (Submodule.map_mono inf_le_left)
  cases b
  · exact Submodule.map_mono (le_inf le_rfl le_top)
  obtain l | l := j.chain.total h hj
  · exact Submodule.map_mono (le_inf le_rfl l)
  · exact le_top.trans (Submodule.eq_top_of_finrank_eq ((finrank_proj_fst_snd (.inr l)).1.trans (by simpa [dim_end] using Submodule.finrank_mono l))).ge

theorem leviVx_fl' (hj : endSub n n' K b ∈ j.fl) : (leviVertex b j).2.fl = pr₂ b '' j.fl := by
  simp only [leviVertex, faceVertexRetraction, Vx.map_fl, if_pos hj]
  refine Set.image_congr fun G h => le_antisymm ?_ (Submodule.map_mono inf_le_left)
  cases b; swap
  · exact Submodule.map_mono (le_inf le_rfl le_top)
  obtain l | l := j.chain.total h hj
  · exact Submodule.map_mono (le_inf le_rfl l)
  · exact le_top.trans (Submodule.eq_top_of_finrank_eq ((finrank_proj_fst_snd (.inr l)).2.trans (by simpa [dim_end] using Submodule.finrank_mono l))).ge

variable (hv : (endSub n n' K b, if b then n else n') ∈ v.fl)
include hv

theorem levi_forget {J J' : Type} (j : J) (j' : J') : leviVertex b (Cx.forget (v, j)) = leviForget (leviFlagPair b v, j') := by
  refine Prod.ext (Vx.ext rfl ((leviVertex_flag_eq_image (b := b) (j := Cx.forget (v, j)) ⟨_, hv, rfl⟩).trans ?_))
    (Vx.ext rfl ((leviVx_fl' (b := b) (j := Cx.forget (v, j)) ⟨_, hv, rfl⟩).trans ?_))
  all_goals simp only [Cx.forget, leviForget, leviFlagPair, Vx.map_fl, Set.image_image]; rfl

theorem levi_pair (hj : endSub n n' K b ∈ j.fl) : leviKernelPair b (pairUp (v, j)) = leviPair (leviFlagPair b v, leviVertex b j) := by
  have w (l m i) : window l m i = min (i - l) m := rfl
  refine Prod.ext (Vx.ext rfl (image_pairUp_flag _ dim_end hv hj (fun _ c => (finrank_proj_fst_snd c).1) (fun i k => ?_) fun _ _ _ => by rw [leviVertex_flag_eq_image hj]))
    (Vx.ext rfl (image_pairUp_flag _ dim_end hv hj (fun _ c => (finrank_proj_fst_snd c).2) (fun i k => ?_) fun _ _ _ => by rw [leviVx_fl' hj]))
  iterate 2 (simp only [w]; split_ifs <;> omega)

end ArtinAllFields.EF.Op.Bd.LatticeCount
