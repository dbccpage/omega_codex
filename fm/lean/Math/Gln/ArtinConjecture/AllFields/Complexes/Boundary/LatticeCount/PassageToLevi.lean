import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
namespace ArtinAllFields.Bd.LatticeCount₂
open Ch ArtinAllFields.Cx Lc Module
variable {n N a : ℕ} {K : Type} [Field K] [NumberField K] {b : Bool}

theorem image_pairUp_flag {v : FibreVertex₂ K N} {j : SubspaceFlagVertex K N} {j' : SubspaceFlagVertex K a} {E : CoordSubspace K N} {φ : CoordSubspace K N →o CoordSubspace K a} {w : ℕ →o ℕ} (g : GeneralLinearOver K N → GeneralLinearOver K a) {e}
    (he : finrank K E = e) (hv : (E, e) ∈ v.fl) (hj : E ∈ j.fl) (dim : ∀ G, G ≤ E ∨ E ≤ G → finrank K (φ G) = w (finrank K G))
    (hw : ∀ i k, w 0 = 0 ∧ w N = a ∧ (k ≤ N → w i = w k → i = k ∨ w k = w e ∧ (e < i → w e = a) ∧ (i < e → w e = 0)))
    (fl : ∀ G, G ≠ ⊥ → G ≠ ⊤ → (G ∈ j'.fl ↔ G ∈ φ '' j.fl)) :
    φ.prodMap φ '' (pairUp (v, j)).fl = (pairUp (v.map g (φ.prodMap w), j')).fl := by
  subst he
  have c {G} (h : G = ⊥ ∨ G = ⊤ ∨ G ∈ j.fl) : G ≤ E ∨ E ≤ G := by rcases h with rfl | rfl | h; exacts [.inl bot_le, .inr le_top, j.chain.total h hj]
  have bot {G} (c) (h : w (finrank K (G : CoordSubspace K N)) = 0) : φ G = ⊥ := Submodule.finrank_eq_zero.1 ((dim G c).trans h)
  have top {G} (c) (h : w (finrank K (G : CoordSubspace K N)) = a) : φ G = ⊤ := Submodule.eq_top_of_finrank_eq ((dim G c).trans (by simpa))
  have b0 := bot (.inl bot_le) (by simpa using (hw 0 0).1)
  have t0 := top (.inr le_top) (by simpa using (hw 0 0).2.1)
  have J (G') : G' = ⊥ ∨ G' = ⊤ ∨ G' ∈ j'.fl ↔ ∃ G, (G = ⊥ ∨ G = ⊤ ∨ G ∈ j.fl) ∧ φ G = G' := by
    simp only [exists_eq_or_imp, b0, t0, eq_comm (a := (⊥ : CoordSubspace K a)), eq_comm (a := (⊤ : CoordSubspace K a))]
    exact or_congr_right' fun h => or_congr_right' (fl _ h)
  ext ⟨F', G'⟩
  constructor
  · rintro ⟨⟨F, G⟩, ⟨h, k⟩, e⟩
    rw [← e]
    exact ⟨⟨_, h, Prod.ext rfl (dim G (c k)).symm⟩, (J _).2 ⟨G, k, rfl⟩⟩
  rintro ⟨⟨⟨F, i⟩, h, e'⟩, k'⟩
  obtain ⟨G, k, rfl⟩ := (J G').1 k'
  obtain ⟨rfl, e⟩ : φ F = F' ∧ w i = finrank K (φ G) := Prod.ext_iff.1 e'
  obtain rfl | ⟨q, hi, lo⟩ := (hw i (finrank K G)).2.2 (by simpa using G.finrank_le) (e.trans (dim G (c k)))
  · exact ⟨(F, G), ⟨h, k⟩, rfl⟩
  rw [← dim G (c k), ← dim E (.inl le_rfl)] at q
  have : φ E = φ G := (c k).elim (fun l => (Submodule.eq_of_le_of_finrank_eq (φ.mono l) q).symm) fun l => Submodule.eq_of_le_of_finrank_eq (φ.mono l) q.symm
  obtain rfl | ne := eq_or_ne i (finrank K E)
  · exact ⟨(F, E), ⟨h, .inr (.inr hj)⟩, Prod.ext rfl this⟩
  refine ⟨(E, E), ⟨hv, .inr (.inr hj)⟩, Prod.ext ?_ this⟩
  obtain l | l := v.chain.total h hv
  · exact le_antisymm ((bot (.inl le_rfl) (lo (l.2.lt_of_ne ne))).trans_le bot_le) (φ.mono l.1)
  · exact le_antisymm (φ.mono l.1) (le_top.trans (top (.inl le_rfl) (hi (l.2.lt_of_ne' ne))).ge)

theorem dims (G : CoordSubspace K (n + 1)) :
    finrank K (G.map (LinearMap.funLeft K K Fin.castSucc)) + finrank K ↥(G ⊓ endSub n K false) = finrank K G ∧
    finrank K (G.map (LinearMap.funLeft K K fun _ : Fin 1 => Fin.last n)) + finrank K ↥(G ⊓ endSub n K true) = finrank K G := by
  have {a E} {L : (Fin (n + 1) → K) →ₗ[K] Fin a → K} (e : LinearMap.ker L = E) : finrank K (G.map L) + finrank K ↥(G ⊓ E) = finrank K G := by
    rw [← (L ∘ₗ G.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, G.range_subtype, LinearMap.ker_comp, e, ← G.map_comap_subtype,
      G.finrank_map_subtype_eq]
  constructor <;> apply this <;> ext x <;> simp [mem_endSub, funext_iff]

theorem dim_end : finrank K (endSub n K b) = if b then n else 1 := by
  have := dims (⊤ : CoordSubspace K (n + 1))
  rw [top_inf_eq, top_inf_eq, Submodule.map_top, Submodule.map_top,
    LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castSucc_injective n)),
    LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective K K (fun _ : Fin 1 => Fin.last n) (Function.injective_of_subsingleton _))] at this
  simp only [finrank_top, finrank_fin_fun] at this
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega

theorem finrank_projection_eq_min {G : CoordSubspace K (n + 1)} (c : G ≤ endSub n K b ∨ endSub n K b ≤ G) :
    finrank K (pr₁ b G) = min (finrank K G - if b then 0 else 1) (if b then n else n + 1) ∧
      finrank K (pr₂ b G) = min (finrank K G - if b then n else 0) (if b then 2 else 1) := by
  have le : finrank K G ≤ n + 1 := by simpa using G.finrank_le
  have m : finrank K ↥(G ⊓ endSub n K b) = min (finrank K G) (finrank K (endSub n K b)) := by
    rcases c with l | l
    · rw [inf_of_le_left l, inf_of_le_left (Submodule.finrank_mono l)]
    · rw [inf_of_le_right l, inf_of_le_right (Submodule.finrank_mono l)]
  have z : finrank K ↥(G ⊓ endSub n K b ⊓ endSub n K !b) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    cases b <;> simp +contextual [mem_endSub, funext_iff, Fin.forall_fin_succ' (n := n)]
  have d := dims G
  have d' := dims (G ⊓ endSub n K b)
  rw [dim_end] at m
  cases b
  · rw [show pr₁ false G = G.map (LinearMap.funLeft K K Fin.castSucc) from congrArg (Submodule.map _) (inf_top_eq G),
      show pr₂ false G = (G ⊓ endSub n K false).map (LinearMap.funLeft K K fun _ : Fin 1 => Fin.last n) from rfl]
    rw [Bool.not_false] at z
    simp only [Bool.false_eq_true, if_false] at m ⊢; omega
  · rw [show pr₂ true G = G.map (LinearMap.funLeft K K fun _ : Fin 1 => Fin.last n) from congrArg (Submodule.map _) (inf_top_eq G),
      show pr₁ true G = (G ⊓ endSub n K true).map (LinearMap.funLeft K K Fin.castSucc) from rfl]
    rw [Bool.not_true] at z
    simp only [if_true] at m ⊢; omega

variable {v : FibreVertex₂ K (n + 1)} {j : SubspaceFlagVertex K (n + 1)}

theorem leviVertex_fst_flag (hj : endSub n K b ∈ j.fl) : (leviVertex₂ b j).1.fl = pr₁ b '' j.fl := by
  simp only [leviVertex₂, Vx.map_fl, if_pos hj]
  refine Set.image_congr fun G h => le_antisymm ?_ (Submodule.map_mono inf_le_left)
  cases b
  · exact Submodule.map_mono (le_inf le_rfl le_top)
  obtain l | l := j.chain.total h hj
  · exact Submodule.map_mono (le_inf le_rfl l)
  · exact le_top.trans (Submodule.eq_top_of_finrank_eq ((finrank_projection_eq_min (.inr l)).1.trans (by simpa [dim_end] using Submodule.finrank_mono l))).ge

def bare (v : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 := (v.1, .plain v.2.g)

variable (hv : (endSub n K b, if b then n else 1) ∈ v.fl)
include hv

theorem levi_forget {J J' : Type} (j : J) (j' : J') : leviVertex₂ b (Cx.forget (v, j)) = bare (leviForget (leviFramedVertex b v, j')) :=
  Prod.ext (Vx.ext rfl ((leviVertex_fst_flag (b := b) (j := Cx.forget (v, j)) ⟨_, hv, rfl⟩).trans (by simp only [Cx.forget, bare, leviForget, leviFramedVertex, Vx.map_fl, Set.image_image]; rfl))) rfl

theorem levi_pair (hj : endSub n K b ∈ j.fl) : leviPairVertex b (pairUp (v, j)) = leviPair (leviFramedVertex b v, leviVertex₂ b j) := by
  have w (l m i) : window l m i = min (i - l) m := rfl
  refine Prod.ext (Vx.ext rfl (image_pairUp_flag _ dim_end hv hj (fun _ c => (finrank_projection_eq_min c).1) (fun i k => ?_) fun _ _ _ => by rw [leviVertex_fst_flag hj]))
    (Vx.ext rfl (image_pairUp_flag _ dim_end hv hj (fun _ c => (finrank_projection_eq_min c).2) (fun i k => ?_) fun G h k => ?_))
  iterate 2 (simp only [w]; split_ifs <;> omega)
  exact (k (Submodule.eq_top_of_finrank_eq (G.finrank_le.antisymm (by simpa)))).elim

end ArtinAllFields.Bd.LatticeCount₂
