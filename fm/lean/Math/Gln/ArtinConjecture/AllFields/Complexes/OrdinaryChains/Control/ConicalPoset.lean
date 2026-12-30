import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.OrdinaryControl
open Matrix Module Ch Lc Topology
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
  {Γ : Type} [Group Γ] {Φ : Sys R Γ (SubspaceFlagVertex K N) W} {Q : Set (CoordSubspace K N)} (val : Φ.Valid) (ι : Γ → GeneralLinearOver K N) (act : ∀ γ v, Φ.act γ v = ι γ • v)
  (sub : ∀ s t, Φ.sub s ≤ Φ.sub t) (null : ∀ s t, ((∃ F ∈ Q, Shares s F) → ∃ F ∈ Q, Shares t F) → Φ.null s ≤ Φ.null t)
  (full : ∀ s, (∃ F ∈ Q, Shares s F) → Φ.sub s ≤ Φ.null s) {c : CoordSubspace K N} (hc : c ∈ Q) (fix : ∀ γ, ι γ ∈ par c)
include val act sub null full hc fix

theorem exact_of_cone (r : CoordSubspace K N → CoordSubspace K N) (ht : CoordSubspace K N → ℕ) (mono : Monotone r) (maps : ∀ F ∈ Q, r F ∈ Q) (bd : ∀ F, ht F ≤ N)
    (cmp : ∀ F G, F ≤ G ∨ G ≤ F → ht F ≤ ht G → F ≤ r G ∨ r G ≤ F) (apex : ∀ F, c ≤ r F ∨ r F ≤ c)
    (er : ∀ γ F, r (CoordSubspace.move (ι γ) F) = CoordSubspace.move (ι γ) (r F)) (eh : ∀ γ F, ht (CoordSubspace.move γ F) = ht F) (n : ℤ) : ExactAt Φ.Ch n := by
  let π (k : ℕ) (v : SubspaceFlagVertex K N) : SubspaceFlagVertex K N := ⟨v.g, {F ∈ v.fl | 2 * ht F < k} ∪ r '' {F ∈ v.fl | k ≤ 2 * ht F + 1} ∪ {F | F = c ∧ k = 0}, by
    rintro F ((⟨a, i⟩ | ⟨F, ⟨a, i⟩, rfl⟩) | ⟨a, i⟩) G ((⟨b, j⟩ | ⟨G, ⟨b, j⟩, rfl⟩) | ⟨b, j⟩) -
    exacts [v.chain.total a b, cmp _ _ (v.chain.total a b) (by omega), by omega, (cmp _ _ (v.chain.total b a) (by omega)).symm,
      (v.chain.total a b).imp (mono ·) (mono ·), b ▸ (apex F).symm, by omega, a ▸ apex G, .inl (a.trans b.symm).le]⟩
  have near (k s) : Φ.null s ≤ Φ.null (s.map (π (k + 1)) ++ s.map (π k)) := null _ _ fun ⟨F, q, sh⟩ => by
    simp only [Shares, List.forall_mem_append, List.forall_mem_map]
    by_cases h : 2 * ht F < k
    · refine ⟨F, q, ?_, ?_⟩ <;> exact fun v m => .inl (.inl ⟨sh v m, by omega⟩)
    · refine ⟨r F, maps F q, ?_, ?_⟩ <;> exact fun v m => .inl (.inr ⟨F, ⟨sh v m, by omega⟩, rfl⟩)
  have one : Φ.IsMap Φ id id id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  have map (k) : Φ.IsMap Φ id (π k) id := by
    refine ⟨fun γ v => ?_, one.lin, one.eqv, fun _ _ => sub _ _, fun s ne _ _ z => val.null_anti (by simpa) (by simp) (near k s z)⟩
    rw [act, act]
    refine Vx.ext rfl ?_
    have sep (P : ℕ → Prop) : {F ∈ (ι γ • v).fl | P (ht F)} = CoordSubspace.move (ι γ) '' {F ∈ v.fl | P (ht F)} :=
      (Set.image_inter_preimage (CoordSubspace.move (ι γ)) v.fl {F | P (ht F)}).symm.trans (by simp only [Set.preimage_setOf_eq, eh]; rfl)
    change _ ∪ _ ∪ _ = CoordSubspace.move (ι γ) '' (_ ∪ _ ∪ _)
    rw [sep (2 * · < k), sep (k ≤ 2 * · + 1)]
    simp only [Set.image_union, Set.image_image, er]
    congr 1
    by_cases h : k = 0 <;> simp [h, show c.map (ι γ).val.mulVecLin = c from fix γ]
  have zero (k) : Htpy R 0 (Φ.map Φ (π k) id) (0 : Module.End R Φ.Ch) := by
    induction k with
    | zero => exact .of_eq (LinearMap.congr_fun (Sys.hom_ext fun s _ a m => ((map 0).map_of m).trans
        (Sys.of_null (full (s.map (π 0)) ⟨c, hc, List.forall_mem_map.2 fun _ _ => .inr ⟨rfl, rfl⟩⟩ (sub _ _ m)))))
    | succ k ih => exact ((map _).prism (map k) val val fun s _ a m => ⟨sub _ _ m, (near k s ·)⟩).trans ih
  have := (one.prism (map (2 * N + 1)) val val fun s _ a m => ⟨sub _ _ m, fun z => null _ _ (Exists.imp fun F => And.imp_right fun sh => by
    simp only [Shares, List.forall_mem_append, List.forall_mem_map]
    exact ⟨sh, fun v m => .inl (.inl ⟨sh v m, by have := bd F; omega⟩)⟩) z⟩).trans (zero _)
  rw [show Φ.map Φ id id = .id from Sys.hom_ext fun s _ a m => by simp [one.map_of m]] at this
  exact fun x _ z => (this.cycle z).imp fun y e => by simpa using e.symm

theorem exact_of_sup (maps : ∀ F ∈ Q, F ⊔ c ∈ Q) (n : ℤ) : ExactAt Φ.Ch n :=
  exact_of_cone val ι act sub null full hc fix (· ⊔ c) (finrank K ·) (fun _ _ h => sup_le_sup_right h _) maps (fun F => F.finrank_le.trans (by simp))
    (fun _ _ h d => .inl (le_sup_of_le_left (h.elim id fun l => (Submodule.eq_of_le_of_finrank_le l d).ge))) (fun _ => .inl le_sup_right)
    (fun γ F => (((Tr.moveIso (ι γ)).map_sup F c).trans (congrArg _ (fix γ))).symm) Tr.finrank_move n

theorem exact_of_inf (maps : ∀ F ∈ Q, F ⊓ c ∈ Q) (n : ℤ) : ExactAt Φ.Ch n :=
  exact_of_cone val ι act sub null full hc fix (· ⊓ c) (N - finrank K ·) (fun _ _ => inf_le_inf_right _) maps (fun _ => Nat.sub_le _ _)
    (fun _ G h d => .inr (inf_le_of_left_le (h.symm.elim id fun l =>
      (Submodule.eq_of_le_of_finrank_le l ((Nat.sub_le_sub_iff_left (G.finrank_le.trans (by simp))).1 d)).ge))) (fun _ => .inr inf_le_right)
    (fun γ F => (((Tr.moveIso (ι γ)).map_inf F c).trans (congrArg _ (fix γ))).symm) (fun γ F => congrArg _ (Tr.finrank_move γ F)) n

end ArtinAllFields.Cx.OrdinaryControl
