import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.IncreasingLists
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Function ArtinSoluble.Z.K
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
open MayerVietoris₅
variable {Γ L V M M' : Type} [AddCommGroup M] [AddCommGroup M'] [CompleteLattice L] [Group Γ] {s t : List (Γ × L)} {c c' : List (Γ × L) → M} {n : ℕ}

def hty : ℕ → (List (Γ × L) → M) → List (Γ × L) → M
  | 0, _, _ => 0
  | n + 1, c, s => c ((frame s, lo s) :: s) - ret (n + 1) (fun t => c ((frame s, lo s) :: t)) s - cob (fun r => hty n (fun t => c ((frame s, lo s) :: t)) r) s

theorem map_hty_addMonoidHom (φ : M →+ M') : φ (hty n c s) = hty n (fun t => φ (c t)) s := by
  induction n generalizing c s with
  | zero => exact map_zero φ
  | succ n ih => simp only [hty, map_sub, map_ret, map_cob, ih]

theorem hty_sub_eq_sub_hty : hty n (fun t => c t - c' t) s = hty n c s - hty n c' s := by
  induction n generalizing c c' s with
  | zero => simp [hty]
  | succ n ih => simp only [hty, ret_sub, ih, cob_sub]; abel

theorem hty_cob_eq_sub_ret_sub_cob (l : s.length = n) : hty n (fun t => cob c t) s = c s - ret n c s - cob (fun t => hty t.length c t) s := by
  induction n generalizing c s with
  | zero => simp [hty, ret, List.length_eq_zero_iff.1 l]
  | succ n ih =>
    have h1 : cob (fun t => hty t.length c t) s = cob (fun t => hty n c t) s := cob_congr fun t _ e => by rw [show t.length = n by omega]
    have h2 (c : List (Γ × L) → M) : cob (fun r => hty n (fun t => cob c t) r) s = cob c s - cob (fun t => ret t.length c t) s := by
      rw [cob_congr (c' := fun r => c r - ret r.length c r - cob (fun t => hty t.length c t) r) fun t _ e => by
        rw [ih (by omega), show t.length = n by omega], cob_sub, cob_sub, cob_cob, sub_zero]
    simp only [hty, cob_cons, ret_sub, hty_sub_eq_sub_hty, cob_sub, ret_cob l, h1, h2]
    abel

def Thin (s : List (Γ × L)) : Prop := hi s ≠ ⊤ ∨ lo s ≠ ⊥

theorem Thin.mono (h : Thin s) (m : ∀ v ∈ t, v.2 ∈ Set.Icc (lo s) (hi s)) : Thin t :=
  h.imp (ne_top_of_le_ne_top · (iSup₂_le fun v k => (m v k).2)) (ne_bot_of_le_ne_bot · (le_iInf₂ fun v k => (m v k).1))

theorem hty_eq_zero_of_vanish_on_Icc (l : s.length = n) (h : ∀ t, (∀ v ∈ t, v.2 ∈ Set.Icc (lo s) (hi s)) → c t = 0) : hty n c s = 0 := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v, m⟩ := List.exists_mem_of_length_eq_add_one l
    have k t (e : ∀ v ∈ t, v.2 ∈ Set.Icc (lo s) (hi s)) : c ((frame s, lo s) :: t) = 0 :=
      h _ (List.forall_mem_cons.2 ⟨⟨le_rfl, (mem_Icc m).1.trans (mem_Icc m).2⟩, e⟩)
    rw [hty, k s fun _ => mem_Icc, ret_null l fun t _ => k t,
      cob_null fun r u e => ih (by omega) fun t m => k t fun v hv => Set.Icc_subset_Icc (lo_anti u) (hi_mono u) (m v hv)]
    simp

variable [MulAction Γ L] [CovariantClass Γ L (· • ·) (· ≤ ·)]

theorem hty_map_smul (γ : Γ) (l : s.length = n) : hty n c (s.map (γ • ·)) = hty n (fun t => c (t.map (γ • ·))) s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [hty, frame_smul γ (List.ne_nil_of_length_eq_add_one l), lo_smul, ret_smul, cob_map, cob_congr fun t _ e => ih (by omega)]
    rfl

theorem exists_cob (ρ : Γ → M →+ M) (A : AddSubgroup M) (act : Γ → V → V) (D : List V → Prop) (e : Γ × L → V) (cl : V → Γ × L)
    (he : ∀ γ v, e (γ • v) = act γ (e v)) (hc : ∀ γ v, cl (act γ v) = γ • cl v) (d₁ : ∀ s, Thin s → D (s.map e)) (d₂ : ∀ r, D r → Thin (r.map cl))
    (d₃ : ∀ r t, D r → (∀ i ∈ t, ∃ x ∈ r, i = e (cl x) ∨ i = x) → D t)
    (T : List V → M) (T₁ : ∀ r, D r → T r = 0) (T₂ : ∀ γ r, T (r.map (act γ)) = ρ γ (T r)) (T₃ : ∀ r, cob T r = 0)
    (b : List (Γ × L) → M) (b₁ : ∀ s, Thin s → b s = 0) (b₂ : ∀ γ s, b (List.map (γ • ·) s) = ρ γ (b s)) (mem : ∀ s, Inc s → T (s.map e) - cob b s ∈ A) :
    ∃ β : List V → M, (∀ r, D r → β r = 0) ∧ (∀ γ r, β (r.map (act γ)) = ρ γ (β r)) ∧ ∀ r, T r - cob β r ∈ A := by
  obtain ⟨β, h1, h2, h3⟩ : ∃ β : List (Γ × L) → M, (∀ s, Thin s → β s = 0) ∧ (∀ γ s, β (List.map (γ • ·) s) = ρ γ (β s)) ∧ ∀ s, T (s.map e) - cob β s ∈ A := by
    refine ⟨fun s => hty s.length (fun t => T (t.map e)) s + ret s.length b s, fun s h => ?_, fun γ s => ?_, fun s => ?_⟩
    · beta_reduce; rw [hty_eq_zero_of_vanish_on_Icc rfl fun t m => T₁ _ (d₁ _ (h.mono m)), ret_null rfl fun t _ m => b₁ _ (h.mono m), add_zero]
    · simp only [List.length_map, hty_map_smul γ rfl, ret_smul, map_add, map_hty_addMonoidHom, map_ret, ← T₂, b₂, List.map_map, comp_def, he]
    · have k := hty_cob_eq_sub_ret_sub_cob (c := fun t => T (t.map e)) (s := s) rfl
      rw [hty_eq_zero_of_vanish_on_Icc rfl fun t _ => (cob_map e T t).symm.trans (T₃ _), eq_comm, sub_eq_zero] at k
      rw [cob_add, ← k, ← ret_cob rfl, ← sub_sub, sub_sub_cancel, ← ret_sub, ← QuotientAddGroup.eq_zero_iff]
      exact (map_ret (QuotientAddGroup.mk' A)).trans (ret_null rfl fun t i _ => (QuotientAddGroup.eq_zero_iff _).2 (mem t i))
  refine ⟨fun r => prism (e ∘ cl) id T r + β (r.map cl), fun r h => ?_, fun γ r => ?_, fun r => ?_⟩
  · beta_reduce; rw [h1 _ (d₂ r h), add_zero]
    exact prism_mem (S := (⊥ : AddSubgroup M)) fun t m _ => T₁ t (d₃ r t h m)
  · beta_reduce; rw [prism_comm (by simp [hc, he]), map_add, map_prism, ← h2]
    simp only [T₂, List.map_map, comp_def, hc]
  · have k : prism (e ∘ cl) id (cob T) r = 0 := prism_split fun _ _ _ => T₃ _
    rw [cob_add, cob_prism, k, ← cob_map cl β]
    simpa [← sub_sub] using h3 (r.map cl)

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
