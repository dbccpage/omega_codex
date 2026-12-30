import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.OrdinaryControl
open Matrix Module Ch Lc Topology
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
  {a : GA K (n + 1)} {l V F : CoordSubspace K (n + 1)} {𝓘 : Types} {b : Bool} {v : Pl K}
open EndAndLeviPositions Finset

theorem last_mem : n ∈ X.pos F a v ↔ (localSubspaceInFrame X F a v ≤ LinearMap.ker (.proj (Fin.last n)) ↔ v ∈ X.P) := by
  have : Jump (localSubspaceInFrame X F a v) (Fin.last n) ↔ ¬ localSubspaceInFrame X F a v ≤ LinearMap.ker (.proj (Fin.last n)) := by
    simp [Jump, SetLike.le_def, fun j : Fin (n + 1) => j.le_last.not_gt]
  rw [mem_pos, exists_prop_of_true n.lt_succ_self]
  exact (iff_congr this .rfl).trans not_iff_not

theorem not_both (c : IsCompl l V) (h : localSubspaceInFrame X l a v ≤ LinearMap.ker (.proj (Fin.last n))) : ¬ localSubspaceInFrame X V a v ≤ LinearMap.ker (.proj (Fin.last n)) := fun h' => by
  have dis : Disjoint (if v ∈ X.P then ann l else l) (if v ∈ X.P then ann V else V) := by
    split_ifs
    · rw [disjoint_iff, ann, ann, ← Submodule.comap_inf, ← Submodule.dualAnnihilator_sup_eq, c.sup_eq_top]; simp
    · exact c.1
  have dim (F : CoordSubspace K (n + 1)) : finrank _ (localSubspaceInFrame X F a v) = finrank K ↥(if v ∈ X.P then ann F else F) :=
    (finrank_pre _ (evG v a)).trans (by rw [loc_eq, finrank_baseChange₂])
  have top : localSubspaceInFrame X l a v ⊔ localSubspaceInFrame X V a v = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ (Submodule.disjoint_def.2 fun x h h' => ?_)
    · have := Submodule.finrank_add_eq_of_isCompl c
      rw [finrank_fin_fun] at this ⊢
      have := finrank_ann l
      have := finrank_ann V
      refine le_of_le_of_eq ?_ (congrArg₂ Nat.add (dim l) (dim V)).symm
      by_cases hv : v ∈ X.P
      · rw [Nat.add_eq, if_pos hv, if_pos hv]; omega
      · rw [Nat.add_eq, if_neg hv, if_neg hv]; omega
    · rw [mem_localSubspaceInFrame, loc_eq, mem_baseChange_iff₂] at h h'
      refine mulVec_injective_of_isUnit (evG v a).isUnit (.trans (funext fun i => ?_) (mulVec_zero _).symm)
      exact (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => congrFun (Submodule.disjoint_def.1 dis _ (h φ) (h' φ)) i
  simpa using sup_le h h' (top.ge (Submodule.mem_top (x := 1)))

theorem lo_insert {I : Finset ℕ} {k} (h : k ∉ I) (i) : lo (insert k I) i = lo I i + if k < i then 1 else 0 := by
  unfold lo; split_ifs with lt
  · rw [insert_inter_of_mem (mem_range.2 lt), card_insert_of_notMem (by simp [h])]
  · rw [insert_inter_of_notMem (mt mem_range.1 lt)]; rfl

theorem lo_last {I : Finset ℕ} (h : I ⊆ range (n + 1)) : I.card = lo I n + if n ∈ I then 1 else 0 := by rw [← lo_succ, lo_of_subset h le_rfl]

theorem eq_range {I : Finset ℕ} (h : I ⊆ range (n + 1)) (m : n ∉ I) (c : I.card = n) : I = range n :=
  eq_of_subset_of_card_le (by rwa [range_add_one, subset_insert_iff_of_notMem m] at h) (by simp [c])

theorem type_last (lev : IsLev p S) {T} (t : X.HasType S (X.pos F a) T) (hv : v ∈ S) :
    (v ∈ X.P → n ∈ T → n ∈ X.pos F a v) ∧ (v ∉ X.P → n ∈ X.pos F a v → n ∈ T) := by
  obtain ⟨c, le⟩ := spec_iff.1 t v hv
  replace le := le n
  rw [lo_last (type_subset lev t).1, lo_last (pos_subset X F a v)] at c
  constructor <;> intro h₁ h₂ <;> by_contra h₃ <;> simp only [sl, h₁, h₂, h₃, if_true, if_false] at le c <;> omega

theorem eq_of_al_endType (pos : n ≠ 0) (pr : IsProper n 𝓘) {c} {s : Prop} (h : IsAllowedType (n + 1) (step n 𝓘 {b}) (endType n c) s) (hs : s) : c = b := by
  obtain e | e | e := h
  · cases c <;> simp [endType, pos] at e
  · cases c <;> simpa [endType, pos] using congrArg card e
  · exact (end_std (E := {b}) pr).1 (e.2 hs)

theorem al_step_of_inter_range_eq (pr : IsProper n 𝓘) {T T'} {s s' : Prop} (h : IsAllowedType (n + 1) (step n 𝓘 {b}) T s) (le : T' ⊆ range (n + 1))
    (e : T' ∩ range n = T ∩ range n) (hs : s' → s ∧ ∀ c, endType n c = T' → c = b) : IsAllowedType (n + 1) (step n 𝓘 {b}) T' s' :=
  (IsAllowedType.up (T := T') (e.symm ▸ h.down) le).imp_right <| .imp_right fun k => ⟨k.1, fun m =>
    (k.2 (hs m).1).imp_right fun ⟨c, _, hc⟩ => ⟨c, (hs m).2 c hc, hc⟩⟩

variable (X a l V) in
structure IsAxis : Prop where
  compl : IsCompl l V
  dim : finrank K l = 1
  last : ∀ v ∈ X.P, n ∈ X.pos l a v

namespace IsAxis
variable (h : IsAxis X a l V)
include h

theorem notMem (le : F ≤ V) (hv : v ∈ X.P) : n ∉ X.pos F a v := fun m =>
  not_both h.compl ((last_mem.1 (h.last v hv)).2 hv) ((last_mem.1 (EndAndLeviPositions.pos_mono X le a v m)).2 hv)

theorem mem (m : n ∉ X.pos V a v) : n ∈ X.pos l a v := by
  have := h.last v
  have := not_both (X := X) (a := a) (v := v) h.compl
  rw [last_mem] at *
  tauto

theorem exists_insert (le : F ≤ V) (v) : ∃ k ∉ X.pos F a v, insert k (X.pos F a v) = X.pos (F ⊔ l) a v := by
  have := Submodule.finrank_sup_add_finrank_inf_eq F l
  rw [(h.compl.1.symm.mono_left le).eq_bot, finrank_bot, h.dim] at this
  exact exists_eq_insert_iff.2 ⟨EndAndLeviPositions.pos_mono X le_sup_left a v, by rw [EndAndLeviPositions.card_pos, EndAndLeviPositions.card_pos, ← this]; rfl⟩

theorem pos_sup (le : F ≤ V) (m : n ∉ X.pos V a v) : X.pos (F ⊔ l) a v = insert n (X.pos F a v) := by
  obtain ⟨k, -, e⟩ := h.exists_insert le v
  rw [← e, ← (mem_insert.1 (e.ge (EndAndLeviPositions.pos_mono X le_sup_right a v (h.mem m)))).resolve_right fun k => m (EndAndLeviPositions.pos_mono X le a v k)]

variable (lev : IsLev p S)
include lev

theorem type_notMem (le : F ≤ V) {T} (t : X.HasType S (X.pos F a) T) : n ∉ T ∧ ∀ v ∈ S, n ∉ X.pos F a v := by
  obtain ⟨u, hu, -, -, uP, -⟩ := sides X lev
  have := mt ((type_last lev t hu).1 uP) (h.notMem le uP)
  exact ⟨this, fun v hv m => this ((type_last lev t hv).2 (fun k => h.notMem le k m) m)⟩

theorem std_hyp (m : ∀ v ∈ S, n ∉ X.pos V a v) : IsStd S (X.pos V a) (endType n true) := fun v hv => eq_range (pos_subset X V a v) (m v hv) (by
  have := Submodule.finrank_add_eq_of_isCompl h.compl
  rw [finrank_fin_fun, h.dim] at this
  rw [EndAndLeviPositions.card_pos]; omega)

variable (pr : IsProper n 𝓘)
include pr

theorem allows_sup (hb : (∀ v ∈ S, n ∈ X.pos l a v) → b = false) (le : F ≤ V) (al : X.Allows (X.allow S (step n 𝓘 {b})) F a) :
    X.Allows (X.allow S (step n 𝓘 {b})) (F ⊔ l) a := by
  obtain ⟨T, t, al⟩ := (allows_iff lev).1 al
  obtain ⟨nT, nI⟩ := h.type_notMem lev le t
  refine (allows_iff lev).2 ⟨insert n T, spec_iff.2 fun v hv => ?_,
    al_step_of_inter_range_eq pr al (insert_subset (by simp) (type_subset lev t).1) (by simp) fun s => ⟨fun v hv => ?_, fun c e => ?_⟩⟩
  · obtain ⟨c, sp⟩ := spec_iff.1 t v hv
    obtain ⟨k, hk, e⟩ := h.exists_insert le v
    refine ⟨by rw [← e, card_insert_of_notMem hk, card_insert_of_notMem nT, c], fun i => ?_⟩
    replace sp := sp i
    unfold sl at sp ⊢
    by_cases vP : v ∈ X.P <;> simp only [vP, if_true, if_false] at sp ⊢
    · rw [h.pos_sup le (h.notMem le_rfl vP), lo_insert nT, lo_insert (nI v hv)]; omega
    · have := mem_range.1 (pos_subset X (F ⊔ l) a v (e.le (mem_insert_self k _)))
      rw [← e, lo_insert nT, lo_insert hk]; split_ifs <;> omega
  · exact eq_of_subset_of_card_le ((subset_insert_iff_of_notMem (nI v hv)).1 (s v hv ▸ EndAndLeviPositions.pos_mono X le_sup_left a v)) (t v hv).1.le
  · obtain rfl := mem_endType.1 (e.ge (mem_insert_self n T))
    refine (hb fun v hv => ?_).symm
    obtain ⟨k, hk⟩ := Finset.card_pos.1 ((EndAndLeviPositions.card_pos X l a v).trans h.dim).ge
    rwa [show k = n from mem_singleton.1 (e.ge ((s v hv).le (EndAndLeviPositions.pos_mono X le_sup_right a v hk)))] at hk

theorem allows_of_sup (m : ∀ v ∈ S, n ∉ X.pos V a v) (le : F ≤ V) (al : X.Allows (X.allow S (step n 𝓘 {true})) (F ⊔ l) a) :
    X.Allows (X.allow S (step n 𝓘 {true})) F a := by
  obtain ⟨T, t, al⟩ := (allows_iff lev).1 al
  obtain ⟨-, -, w, hw, -, wP⟩ := sides X lev
  have nI (v) (hv : v ∈ S) : n ∉ X.pos F a v := fun k => m v hv (EndAndLeviPositions.pos_mono X le a v k)
  obtain ⟨T, nT, rfl⟩ : ∃ T', n ∉ T' ∧ insert n T' = T :=
    ⟨_, notMem_erase n T, insert_erase ((type_last lev t hw).2 wP (by simp [h.pos_sup le (m w hw)]))⟩
  refine (allows_iff lev).2 ⟨T, spec_iff.2 fun v hv => ?_,
    al_step_of_inter_range_eq pr al ((subset_insert _ _).trans (type_subset lev t).1) (by simp) fun s => ⟨fun v hv => ?_, fun c e => ?_⟩⟩
  · obtain ⟨c, sp⟩ := spec_iff.1 t v hv
    simp only [h.pos_sup le (m v hv), sl, lo_insert nT, lo_insert (nI v hv), card_insert_of_notMem nT, card_insert_of_notMem (nI v hv)] at c sp ⊢
    exact ⟨by omega, fun i => by have := sp i; split_ifs at this ⊢ <;> omega⟩
  · rw [← erase_insert nT, ← s v hv, h.pos_sup le (m v hv), erase_insert (nI v hv)]
  · simpa [← e, mem_endType] using nT

theorem cone (pos : n ≠ 0) (fix : ∀ v ∈ S, n ∈ X.pos l a v → n ∉ X.pos V a v) :
    let Q := {F | ¬ X.Allows (X.allow S (step n 𝓘 {b})) F a ∧ (F ≤ V ∨ l ≤ F)}
    (l ∈ Q ∧ ∀ F ∈ Q, F ⊔ l ∈ Q) ∨ V ∈ Q ∧ ∀ F ∈ Q, F ⊓ V ∈ Q := by
  have ends {F c} (al : X.Allows (X.allow S (step n 𝓘 {b})) F a) (s : IsStd S (X.pos F a) (endType n c)) : c = b := by
    obtain ⟨T, t, al⟩ := (allows_iff lev).1 al
    obtain rfl := EndAndLeviPositions.type_unique lev s t
    exact eq_of_al_endType pos pr al s
  by_cases c : b = true ∧ ∀ v ∈ S, n ∉ X.pos V a v
  · obtain ⟨rfl, m⟩ := c
    refine .inl ⟨⟨fun al => Bool.false_ne_true (ends al fun v hv => ?_), .inr le_rfl⟩, fun F ⟨no, sp⟩ => ⟨fun al => no ?_, .inr le_sup_right⟩⟩
    · exact (eq_of_subset_of_card_le (singleton_subset_iff.2 (h.mem (m v hv))) ((EndAndLeviPositions.card_pos X l a v).trans h.dim).le).symm
    · exact sp.elim (h.allows_of_sup lev pr m · al) fun le => sup_eq_left.2 le ▸ al
  refine .inr ⟨⟨fun al => c ?_, .inl le_rfl⟩, fun F ⟨no, sp⟩ => ⟨fun al => no (sp.elim (fun le => inf_eq_left.2 le ▸ al) fun le => ?_), .inl inf_le_right⟩⟩
  · obtain ⟨T, t, -⟩ := (allows_iff lev).1 al
    have m := (h.type_notMem lev le_rfl t).2
    exact ⟨(ends al (h.std_hyp lev m)).symm, m⟩
  · have := h.allows_sup lev pr (fun m => Bool.eq_false_iff.2 fun e => c ⟨e, fun v hv => fix v hv (m v hv)⟩) inf_le_right al
    rwa [inf_sup_assoc_of_le _ le, h.compl.symm.sup_eq_top, inf_top_eq] at this

end IsAxis
end ArtinAllFields.Cx.OrdinaryControl
