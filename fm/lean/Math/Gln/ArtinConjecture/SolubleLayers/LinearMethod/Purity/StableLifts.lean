import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LinesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StableLifts.Gauge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StableLifts.PairRank
namespace ArtinSoluble.L.Purity₂
open PreBlocks
variable {k Γ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] {B : Blocks k Γ} {N M : Subgroup Γ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {f : B.Pt → k} {T : Set B.S} {x x₁ : B.Pt} {G : B.Mat} {s s' : B.S}

theorem PreBlocks.Tower.coupled (t : B.Tower N ⊤ 1 F) (c : ∀ s ∈ T, ∀ s' ∈ T, B.Coupled ⊤ (F ⊤ 1) s s')
    (z : B.SimpleZero T (F ⊤ 1) (F N 1) x₁) (le : N ≤ M) (r : Reach ⊤ M) (hs : s ∈ T) (hs' : s' ∈ T) : B.Coupled M (F M 1) s s' := by
  have h := StableLifts.form t le_top .refl
  obtain ⟨i, z, y, P, hy, on, rest⟩ := z
  obtain ⟨d, -, g⟩ := StableLifts.exists_good (T := {u | B.Coupled ⊤ (F ⊤ 1) s u}) t (fun _ m _ => ⟨h.trans m, h.trans (Coupled.symm m)⟩) ⟨i, z, y, P, hy, on.mono (c s hs), rest⟩
  obtain ⟨e, φ, a, b, n⟩ := g.existsRowColNeZero s (c s hs s hs)
  obtain ⟨e', φ', a', b', n'⟩ := g.existsRowColNeZero s' (c s hs s' hs')
  exact ⟨_, _, _, g.inv.mono le_top, StableLifts.cut_inv (T := orb M s) ((a.inv_smul b).mono le_top) fun _ m _ => smul_mem_orb m,
    StableLifts.cut_inv (T := orb M s') ((a'.inv_smul b').mono le_top) fun _ m _ => smul_mem_orb m, StableLifts.cut_out, StableLifts.cut_out,
    by simp [mix, (g.at t le r a b n).1, (g.at t le r a b n).2.1, (g.at t le r a' b' n').2.1]⟩

theorem PreBlocks.Tower.exists_stable (t : B.Tower N ⊤ 1 F) (c : ∀ s ∈ T, ∀ s', B.Coupled ⊤ (F ⊤ 1) s s' ↔ s' ∈ T)
    (z : B.SimpleZero T (F ⊤ 1) (F N 1) x₁) (hx : Inv (⊤ : Subgroup Γ) x) (on : B.VanishesOutsideSlots T (x - x₁)) (ne : F N 1 x ≠ 0)
    (l : B.Lifts N 1 T (F N 1) x G) (sym : B.Symmetric N T G) :
    ∃ G', B.Stable N G' ∧ ∀ M, N ≤ M → Reach ⊤ M → B.Lifts M 1 T (F M 1) x G' := 
  (StableLifts.exists_good t c z).elim fun _ g => g.2.stable t (StableLifts.sat c) hx (fun r n => by simp [g.1 r n, sub_eq_zero.1 (on r n)]) ne l sym

theorem Lines.FullRank.eq_univ {Λ : Lines B} (h : Λ.FullRank f) (hf : B.IsForm ⊤ 1 f) (c : ∀ s ∈ T, ∀ s', B.Coupled ⊤ f s s' ↔ s' ∈ T)
    (hQ : Λ.Q ⊆ T) (hx : Inv (⊤ : Subgroup Γ) x) (ne : f x ≠ 0) (l : B.Lifts ⊤ 1 T f x G) : T = .univ := by
  obtain ⟨y, r, n, ρ, w, hy, cov, meet, hw, rk⟩ := h
  refine Set.eq_univ_of_forall fun s => by_contra fun out => ?_
  obtain ⟨i₀, o⟩ := meet s fun m => out (hQ m)
  have sa := StableLifts.sat c
  have ga : Galois (⊤ : Subgroup Γ) ⊤ := ⟨le_rfl, fun _ _ _ _ => trivial⟩
  obtain ⟨_, _, _, A, hA⟩ := Coords.exists_basis hf.isChar T
  obtain ⟨G, l, inv, -⟩ := hA.exists_lifts fun _ => A.lifts hA.mem l
  choose a fr using fun b => StableLifts.freeze hf c hx ne (hy b).1
  have f0 := fun b => fr b 0 (zero_mem _)
  simp only [add_zero] at f0
  have nz := fun b => right_ne_zero_of_mul ((f0 b).symm.trans_ne (hy b).2)
  have iz := fun b => hx.add (StableLifts.cut_inv ((hy b).1.sub hx) fun l _ => sa l)
  obtain ⟨R, h, k⟩ := StableLifts.move (StableLifts.eqv_self inv) ga sa hf hx (iz false) (fun r n => by simp [n]) ne (nz _) l
  have l := (k ⊤ le_rfl).2 f hf (StableLifts.lifts_loc l)
  generalize (fun s => (G s).compl₂ R) = H at h l
  obtain ⟨R, -, k⟩ := StableLifts.move h ga sa hf (iz false) (iz true) (fun r n => by simp [n]) (nz _) (nz _) fun n s φ e ok => by
    simpa only [StableLifts.loc, LinearMap.comp_apply, StableLifts.cut_eq (ok _).2.2.on] using l n s φ e ok
  refine (Fintype.card_subtype_lt (p := (· ≠ i₀)) (x := i₀) (by simp)).not_ge (((Fintype.card_fin r).trans_le
    (rk (fun b => StableLifts.lineMatrix₂ Λ (StableLifts.loc ⊤ (cond b (fun s => (H s).compl₂ R) H)) ⊤ w) fun b t => ?_)).trans (StableLifts.rank_le Λ (k ⊤ le_rfl).1 (fun i : {i // i ≠ i₀} => ρ i) (fun u n => ?_) w))
  · rw [fr b _ (StableLifts.sum_smul_unit_mem_dirs Λ (fun i => hQ (hw i)) t), f0, mul_assoc]
    exact congrArg _ (StableLifts.lifts_lines Λ (by cases b; exacts [l, (k ⊤ le_rfl).2 f hf l]) (fun i => hQ (hw i)) t)
  · have m : B.slot u ∈ T := by_contra fun m => n (by simp [m])
    obtain ⟨i, g, j, rfl⟩ := cov u (by simpa [m] using n)
    exact ⟨⟨i, fun e => out (sa.orb (by rwa [B.slot_smul, sa, e] at m) o)⟩, g, j, rfl⟩

end ArtinSoluble.L.Purity₂
