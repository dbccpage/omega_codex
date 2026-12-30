import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open scoped Classical
open Function ArtinSoluble.Z.K
namespace ArtinAllFields.EF.Op.MayerVietoris₅
variable {Γ L V V' X M M' : Type} [AddCommGroup M] [AddCommGroup M']

theorem cob_sublist {c c' : List V → M} {s : List V} (h : ∀ t, t.Sublist s → c t = c' t) : cob c s = cob c' s := by
  induction s generalizing c c' with
  | nil => rfl
  | cons v s ih => rw [cob_cons, cob_cons, h s (by simp), ih fun t l => h _ (l.cons_cons v)]

theorem cob_null {c : List V → M} {s : List V} (h : ∀ t ⊆ s, t.length + 1 = s.length → c t = 0) : cob c s = 0 := cob_mem (S := (⊥ : AddSubgroup M)) h

theorem cob_concat (c : List V → M) (s w) : cob c (s ++ [w]) = cob (fun t => c (t ++ [w])) s + (-1 : ℤ) ^ s.length • c s := by
  induction s generalizing c with
  | nil => simp [cob_cons]
  | cons v s ih => simp [cob_cons, ih, pow_succ]; abel

theorem prism_comm {u f : V → V} (h : ∀ v, u (f v) = f (u v)) (c : List V → M) (s) : prism u id c (List.map f s) = prism u id (fun t => c (t.map f)) s := by
  induction s generalizing c <;> simp [prism, *]

theorem prism_split {u : V → V} {c : List V → M} {s} (k : ∀ a b, List.Sublist b s → c (List.map u a ++ b) = 0) : prism u id c s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons v s ih => rw [prism, ih fun a b l => k (v :: a) b (l.cons v)]; simpa using k [v] _ (.refl _)

variable [CompleteLattice L]

abbrev Inc (s : List (Γ × L)) : Prop := s.Pairwise (·.2 ≤ ·.2)
abbrev lo (s : List (Γ × L)) : L := ⨅ v ∈ s, v.2
abbrev hi (s : List (Γ × L)) : L := ⨆ v ∈ s, v.2

variable {s t : List (Γ × L)} {c c' : List (Γ × L) → M} {n : ℕ}

theorem lo_anti (h : t ⊆ s) : lo s ≤ lo t := biInf_mono h
theorem hi_mono (h : t ⊆ s) : hi t ≤ hi s := biSup_mono h
theorem mem_Icc {v} (h : v ∈ s) : v.2 ∈ Set.Icc (lo s) (hi s) := ⟨iInf₂_le v h, le_iSup₂_of_le v h le_rfl⟩

theorem Inc.hi_concat {w} (h : Inc (s ++ [w])) : hi (s ++ [w]) = w.2 :=
  le_antisymm (iSup₂_le fun v m => (List.mem_append.1 m).elim ((List.pairwise_append.1 h).2.2 v · w (by simp)) (by simp +contextual)) (mem_Icc (by simp)).2

variable [Group Γ]

def frame (s : List (Γ × L)) : Γ := s.head?.elim 1 Prod.fst

def ret : ℕ → (List (Γ × L) → M) → List (Γ × L) → M
  | 0, c, s => c s
  | n + 1, c, s => if Inc s then c s else cob (fun r => ret n (fun t => c ((frame s, lo s) :: t)) r) s

theorem ret_inc (h : Inc s) : ret n c s = c s := by cases n; exacts [rfl, if_pos h]

theorem map_ret (φ : M →+ M') : φ (ret n c s) = ret n (fun t => φ (c t)) s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih => simp only [ret, apply_ite φ, map_cob, ih]

theorem ret_sub : ret n (fun t => c t - c' t) s = ret n c s - ret n c' s := by
  induction n generalizing c c' s with
  | zero => rfl
  | succ n ih => simp only [ret, ih, cob_sub]; split <;> rfl

theorem ret_null (l : s.length = n) (h : ∀ t, Inc t → (∀ v ∈ t, v.2 ∈ Set.Icc (lo s) (hi s)) → c t = 0) : ret n c s = 0 := by
  induction n generalizing c s with
  | zero => exact h s (List.length_eq_zero_iff.1 l ▸ .nil) fun _ => mem_Icc
  | succ n ih =>
    rw [ret]; split; exact h s ‹_› fun _ => mem_Icc
    obtain ⟨w, m⟩ := List.exists_mem_of_length_eq_add_one l
    refine cob_null fun r a _ => ih (by omega) fun t i k => ?_
    replace k (v m) := Set.Icc_subset_Icc (lo_anti a) (hi_mono a) (k v m)
    exact h _ (.cons (fun v m => (k v m).1) i) (List.forall_mem_cons.2 ⟨⟨le_rfl, (mem_Icc m).1.trans (mem_Icc m).2⟩, k⟩)

theorem ret_cob (l : s.length = n) : ret n (fun t => cob c t) s = cob (fun t => ret t.length c t) s := by
  induction n generalizing c s with
  | zero => rw [List.length_eq_zero_iff.1 l]; rfl
  | succ n ih =>
    rw [ret]; split; exact cob_sublist fun t k => (ret_inc (.sublist k ‹_›)).symm
    rw [cob_congr (c' := fun r => ret r.length c r - cob (fun r => ret r.length (fun t => c ((frame s, lo s) :: t)) r) r), cob_sub]; simp
    intro r _ k
    simp only [cob_cons, ret_sub]; rw [ih (by omega), show r.length = n by omega]

variable [MulAction Γ L] (γ : Γ)

theorem frame_smul (h : s ≠ []) : frame (s.map (γ • ·)) = γ * frame s := by cases s; exacts [absurd rfl h, rfl]

variable [CovariantClass Γ L (· • ·) (· ≤ ·)]

def iso : L ≃o L := (MulAction.toPerm γ).toOrderIso (smul_mono_right γ) (smul_mono_right γ⁻¹)

theorem lo_smul : lo (s.map (γ • ·)) = γ • lo s :=
  .trans (eq_of_forall_le_iff fun _ => by simp only [le_iInf_iff, List.forall_mem_map]; rfl) (map_iInf₂ (iso (L := L) γ) _).symm

theorem hi_smul : hi (s.map (γ • ·)) = γ • hi s :=
  .trans (eq_of_forall_ge_iff fun _ => by simp only [iSup_le_iff, List.forall_mem_map]; rfl) (map_iSup₂ (iso (L := L) γ) _).symm

theorem inc_smul : Inc (s.map (γ • ·)) ↔ Inc s := List.pairwise_map.trans (List.Pairwise.iff fun _ _ => (iso (L := L) γ).le_iff_le)

theorem ret_smul : ret n c (s.map (γ • ·)) = ret n (fun t => c (t.map (γ • ·))) s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    by_cases h : Inc s; rw [ret_inc h, ret_inc ((inc_smul γ).2 h)]
    rw [ret, ret, if_neg h, if_neg (mt (inc_smul γ).1 h), cob_map, lo_smul, frame_smul (s := s) γ fun e => h (e ▸ .nil)]
    simp only [ih]; rfl

end ArtinAllFields.EF.Op.MayerVietoris₅
