import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Tm
open ArtinAllFields.Kron
open ArtinSoluble.Z.K (cob cob_congr cob_map)
variable {D D' V V' M M' : Type} [Fintype D] [Fintype D'] [AddCommGroup M] [AddCommGroup M'] {n : ℕ} {c c' : List V → M} {v : Set D → V}

theorem map_cube {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M'] (f : F) (c : List V → M) (v : Set D → V) : f (cube c v) = cube (fun s => f (c s)) v :=
  map_kuhn _ _ f

theorem cube_apply {T : Type} (c : List V → T → M) (v : Set D → V) (z : T) : cube c v z = cube (c · z) v := kuhn_apply _ _ _

variable (M) in
def cubeHom (v : Set D → V) : (List V → M) →+ M := .mk' (cube · v) fun _ _ => kuhn_add _ _ _

theorem cube_sum {ι : Type} (t : Finset ι) (c : ι → List V → M) (v : Set D → V) : cube (fun s => ∑ i ∈ t, c i s) v = ∑ i ∈ t, cube (c i) v := by
  rw [← Finset.sum_fn]; exact map_sum (cubeHom M v) c t

theorem kuhn_mono {c' : List V' → M} {v : Finset (Fin n) → V} {v' : Finset (Fin n) → V'}
    (h : ∀ s : List _, s.length = n + 1 → s.Pairwise (· ⊆ ·) → c (s.map v) = c' (s.map v')) : kuhn c v = kuhn c' v' := by
  rw [kuhn_eq, kuhn_eq]
  refine Finset.sum_congr rfl fun τ _ => congrArg _ ?_
  have := h (.ofFn fun i : Fin (n + 1) => Finset.univ.filter fun j => (τ j).1 < i.1) List.length_ofFn (List.pairwise_ofFn.2 fun i j l x => by
    simpa using fun k => k.trans (show i.1 < j.1 from l))
  rwa [List.map_ofFn, List.map_ofFn] at this

theorem cube_congr {c' : List V' → M} {v' : Set D → V'}
    (h : ∀ s : List (Set D), s.length = Fintype.card D + 1 → s.Pairwise (· ⊆ ·) → c (s.map v) = c' (s.map v')) : cube c v = cube c' v' :=
  kuhn_mono fun s l k => by
    have := h (s.map fun T => {d | Fintype.equivFin D d ∈ T}) (by simpa) (k.map _ fun _ _ h _ m => h m)
    rwa [List.map_map, List.map_map] at this

theorem cube_fin (e : D ≃ Fin n) : ∃ u : ℤˣ, ∀ {V M : Type} [AddCommGroup M] (c : List V → M) (v : Set D → V), cube c v = u • kuhn c fun T => v {d | e d ∈ T} := by
  obtain rfl : Fintype.card D = n := by simpa using Fintype.card_congr e
  refine ⟨Equiv.Perm.sign ((Fintype.equivFin D).symm.trans e), fun c v => .trans ?_ (kuhn_perm c _ _)⟩
  simp [cube, Equiv.symm_apply_eq]

theorem cube_equiv (e : D ≃ D') : ∃ u : ℤˣ, ∀ {V M : Type} [AddCommGroup M] (c : List V → M) (v : Set D → V), cube c v = u • cube c fun T => v (e ⁻¹' T) :=
  cube_fin (e.trans (Fintype.equivFin D'))

theorem cube_cob (h : ∀ i, ∀ s : List (Set D), (∀ T ∈ s, i ∉ T) → c (s.map fun T => v (insert i T)) = c (s.map v)) [Nonempty D] : cube (cob c) v = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := D))
  have e := Fintype.equivFinOfCardEq hn
  obtain ⟨u, hu⟩ := cube_fin e
  rw [hu, kuhn_cob, Finset.sum_eq_zero, smul_zero]
  refine fun i _ => smul_eq_zero_of_right _ (sub_eq_zero.2 (kuhn_mono fun s _ _ => ?_))
  simpa [Function.comp_def, Set.insert_def, Equiv.eq_symm_apply] using h (e.symm i) (s.map fun T => {d | e d ∈ T.image i.succAbove}) (by simp)

theorem cube_htpy (w : Prop × Set D → V) (cl : ∀ s : List (Prop × Set D), s.Pairwise (·.2 ⊆ ·.2) → cob c (s.map w) = 0)
    (h : ∀ i, ∀ s : List (Prop × Set D), (∀ T ∈ s, i ∉ T.2) → c (s.map fun T => w (T.1, insert i T.2)) = c (s.map w)) :
    cube c (fun T => w (False, T)) = cube c fun T => w (True, T) := by
  let e := Fintype.equivFin D
  let f (T : Finset (Fin (Fintype.card D + 1))) : Prop × Set D := (0 ∈ T, {d | (e d).succ ∈ T})
  have z : kuhn (cob c) (w ∘ f) = 0 := (kuhn_mono (c' := fun _ => 0) (v' := f) fun s _ k => by
    rw [← List.map_map]; exact cl _ (k.map _ fun _ _ h _ m => h m)).trans (kuhn_eq_zero fun _ _ _ => rfl)
  rw [kuhn_cob, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at z
  · symm; simpa [f, sub_eq_zero, cube] using z
  refine fun i _ => smul_eq_zero_of_right _ (sub_eq_zero.2 (kuhn_mono fun s _ _ => ?_))
  simpa [f, Function.comp_def, Set.insert_def, Equiv.eq_symm_apply, (Fin.succ_ne_zero i).symm] using
    h (e.symm i) (s.map fun T => f (T.image i.succ.succAbove)) (List.forall_mem_map.2 (by simp [f]))

variable {top : V → Prop} {s : List V}

theorem susp_cons (x) : susp top c (x :: s) = if top x then if s = [] then c [] else 0 else susp top (fun t => c (x :: t)) s := by
  cases s <;> by_cases h : top x <;> simp [susp, h]

theorem susp_map (f : V' → V) (s : List V') : susp top c (s.map f) = susp (fun x => top (f x)) (fun t => c (t.map f)) s := by
  simp only [susp, ← List.map_dropLast, List.forall_mem_map]; simp

theorem map_susp {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M'] (f : F) : f (susp top c s) = susp top (fun t => f (c t)) s := by
  simp only [susp, apply_ite f, map_zero]

theorem susp_congr (h : (∀ x ∈ s.dropLast, ¬ top x) → c s.dropLast = c' s.dropLast) : susp top c s = susp top c' s := by
  unfold susp; split_ifs with k; exacts [h k.1, rfl]

theorem susp_zero (h : (∀ x ∈ s.dropLast, ¬ top x) → c s.dropLast = 0) : susp top c s = 0 := ite_eq_right_iff.2 fun k => h k.1

theorem susp_none (h : ∀ x ∈ s, ¬ top x) : susp top c s = 0 := if_neg fun ⟨_, x, m, k⟩ => h x m k

theorem cob_susp (h : s.Pairwise fun x y => top x → top y) : cob (susp top c) s = susp top (cob c) s := by
  have z (s : List V) : cob (fun _ => (0 : M)) s = 0 := by induction s <;> simp [cob, *]
  induction h generalizing c with
  | nil => simp [cob, susp]
  | @cons x s h _ ih =>
    by_cases k : top x
    · cases s with
      | nil => simp [cob, susp]
      | cons y s => simp [cob, susp_cons, k, h y (by simp) k, z]
    · simp only [cob, susp_cons, if_neg k]
      rw [ih]; unfold susp; split_ifs <;> simp

theorem cube_susp {top' : V' → Prop} {c' : List V' → M} {v' : Set D → V'} (e : ∀ T, top (v T) ↔ top' (v' T))
    (h : ∀ s : List (Set D), s.length = Fintype.card D → s.Pairwise (· ⊆ ·) → (∀ T ∈ s, ¬ top' (v' T)) → c (s.map v) = c' (s.map v')) :
    cube (susp top c) v = cube (susp top' c') v' := cube_congr fun s l k => by
  simp only [susp_map, e]
  exact susp_congr (h _ (by simp [l]) (k.sublist (List.dropLast_sublist s)))

theorem map_cube_susp {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M'] (f : F) (top) (c : List V → M) (v : Set D → V) :
    f (cube (susp top c) v) = cube (susp top fun t => f (c t)) v := by simp only [map_cube, map_susp]

theorem cube_susp_sum {ι : Type} (t : Finset ι) (c : ι → List V → M) : cube (susp top fun s => ∑ i ∈ t, c i s) v = ∑ i ∈ t, cube (susp top (c i)) v := by
  rw [← cube_sum]; congr 1; ext s; unfold susp; split_ifs <;> simp

theorem cube_bary {c : List (Set D) → M} (cl : ∀ s, (∀ T ∈ s, T ≠ Set.univ) → cob c s = 0) (rel : ∀ i s, (∀ T ∈ s, T ≠ Set.univ) → (∀ T ∈ s, i ∈ T) → c s = 0) :
    cube (susp (· = .univ) c) id = c (.ofFn fun i => {(Fintype.equivFin D).symm i}ᶜ) := by
  set e := Fintype.equivFin D with he
  let f (T : Set D) : Set D := {d | (∀ d', e d' < e d → d' ∈ T) → d ∈ T}
  let w (T : Prop × Set D) := if T.1 then f T.2 else T.2
  have le (T) : T.2 ⊆ w T := by unfold w; split_ifs; exacts [fun _ h _ => h, le_rfl]
  have ft (T) : f T = .univ ↔ T = .univ := by
    simp only [Set.eq_univ_iff_forall]
    exact ⟨fun h d => (InvImage.wf e wellFounded_lt).induction d h, fun h d _ => h d⟩
  have tp (T) : w T = .univ ↔ T.2 = .univ := by unfold w; split_ifs; exacts [ft _, .rfl]
  have := cube_htpy (c := susp (· = .univ) c) w (fun s k => by
    rw [cob_susp (k.map _ fun x y l => by simpa only [tp] using Set.eq_univ_of_subset l)]; exact susp_zero (cl _)) fun i s k => by
      rw [susp_none (top := (· = Set.univ)) (s := s.map w) (List.forall_mem_map.2 fun T m h => k T m ((tp T).1 h ▸ trivial))]
      refine susp_zero fun h => rel i _ h fun T m => ?_
      obtain ⟨T, -, rfl⟩ := List.mem_map.1 (List.dropLast_subset _ m)
      exact le _ (.inl rfl)
  simp only [w, if_true, if_false] at this
  have key (τ : Equiv.Perm (Fin (Fintype.card D))) : susp (· = .univ) c (.ofFn fun i : Fin (Fintype.card D + 1) => f {d | (τ (e d)).1 < i.1}) =
      c (.ofFn fun i => f {d | τ (e d) < i}) := by
    rw [susp, if_pos] <;> rw [List.ofFn_succ', List.concat_eq_append, List.dropLast_concat]
    · rfl
    refine ⟨List.forall_mem_ofFn_iff.2 fun i h => ?_, _, List.mem_concat_self, (ft _).2 (Set.eq_univ_of_forall fun d => (τ (e d)).2)⟩
    simpa using Set.eq_univ_iff_forall.1 ((ft _).1 h) (e.symm (τ.symm i))
  refine this.trans ?_
  simp only [cube, kuhn_eq, Finset.mem_filter, Finset.mem_univ, true_and, ← he, key]
  rw [Fintype.sum_eq_single 1 fun τ ne => smul_eq_zero_of_right _ ?_]
  · simp only [map_one, Units.val_one, one_smul]
    congr 2; ext i d
    simp only [f, Set.mem_setOf_eq, Equiv.Perm.one_apply, Set.mem_compl_iff, Set.mem_singleton_iff, Equiv.eq_symm_apply]
    exact ⟨fun h k => (h fun _ l => k ▸ l).ne k, fun h k => (lt_or_gt_of_ne h).resolve_right fun l => by simpa [l] using k (e.symm i)⟩
  by_contra z
  refine ne (Equiv.ext fun _ => StrictMono.apply_eq (f := τ) fun x y l => by_contra fun n => z (rel (e.symm y) _ ?_ ?_)) <;> rw [List.forall_mem_ofFn_iff]
  · exact fun i h => by simpa using Set.eq_univ_iff_forall.1 ((ft _).1 h) (e.symm (τ.symm i))
  · exact fun i h => by simpa using (not_lt.1 n).trans_lt (by simpa [l] using h (e.symm x))

end ArtinAllFields.EF.Op.Tm
