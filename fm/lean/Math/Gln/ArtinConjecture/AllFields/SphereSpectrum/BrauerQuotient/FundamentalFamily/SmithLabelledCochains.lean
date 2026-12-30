import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Basic
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F.SmithCochainDuality
open ArtinSoluble.Z.K
variable {H I Λ M : Type} [Group H] [MulAction H I] [MulAction H Λ] [AddCommGroup M] (lab : I → Set Λ)

def sh (s : List I) : Set Λ := {x | ∀ v ∈ s, x ∈ lab v}
theorem sh_anti {s t : List I} (h : t ⊆ s) : sh lab s ⊆ sh lab t := fun _ m v k => m v (h k)

variable {lab} (eqv : ∀ (γ : H) v x, γ • x ∈ lab (γ • v) ↔ x ∈ lab v)
include eqv
theorem sh_map (γ : H) (s : List I) : sh lab (s.map (γ • ·)) = γ • sh lab s :=
  Set.ext ((MulAction.surjective γ).forall.2 fun x => by rw [Set.smul_mem_smul_set_iff]; simp [sh, eqv])

theorem exact_label {D : ℕ} (bd : ∀ v, (lab v).encard ≤ D)
    (apex : ∀ A : Set Λ, ∃ w, (∀ v, A ⊆ lab v → A ⊆ lab w) ∧ ∀ γ : H, γ • A = A → γ • w = w) {n} (hn : D + 1 ≤ n) (c : List I → M)
    (inv : ∀ (γ : H) s, c (List.map (γ • ·) s) = c s) (z : ∀ s, (sh lab s).Nonempty → c s = 0) (co : ∀ s, s.length = n + 3 → cob c s = 0) :
    ∃ e : List I → M, (∀ (γ : H) s, e (List.map (γ • ·) s) = e s) ∧ (∀ s, s.length = n + 1 → (sh lab s).Nonempty → e s = 0) ∧ ∀ s, s.length = n + 2 → cob e s = c s := by
  obtain ⟨ap, a1, a2⟩ := Ch.Fn.eqv_choice (G := H) (· • ·) (· • ·) (one_smul H) mul_smul mul_smul (fun (A : Set Λ) (w : I) => ∀ v, A ⊆ lab v → A ⊆ lab w)
    (fun γ A w h => (MulAction.surjective γ).forall.2 fun v => by simpa only [Set.smul_set_subset_iff, eqv] using! h v) apex
  have fin {s : List I} (ne : s ≠ []) : (sh lab s).Finite ∧ (sh lab s).ncard ≤ D :=
    Set.encard_le_coe_iff_finite_ncard_le.1 ((Set.encard_le_encard (s := sh lab s) fun _ m => m _ (List.head_mem ne)).trans (bd _))
  let Nat' (h : (List I → M) → List I → M) := ∀ (γ : H) c s, h c (List.map (γ • ·) s) = h (fun t => c (t.map (γ • ·))) s
  let Good (j : ℕ) (h : (List I → M) → List I → M) := ∀ n ≥ j, ∀ c s, s.length = n + 1 → D < (sh lab s).ncard + j →
    (∀ t, t.length = n + 2 → sh lab s ⊆ sh lab t → cob c t = 0) → cob (h c) s = c s
  let E (h : (List I → M) → List I → M) (A : Set Λ) (c : List I → M) (s) := c (ap A :: s) - cob (h fun t => c (ap A :: t)) s
  have nat {h} (k : Nat' h) (γ : H) (A c s) : E h (γ • A) c (List.map (γ • ·) s) = E h A (fun t => c (t.map (γ • ·))) s := by
    simp only [E, cob_map, k γ, a2, List.map_cons]
  have cone {A} {c : List I → M} {n} (co : ∀ t, t.length = n + 3 → A ⊆ sh lab t → cob c t = 0) (s) (l : s.length = n + 2) (m : A ⊆ sh lab s) :
      cob (fun t => c (ap A :: t)) s = c s := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_eq_add_one l
    exact (sub_eq_zero.1 (co (ap A :: s) (by simp [l]) fun x k => List.forall_mem_cons.2 ⟨a1 A v (fun _ k => m k v hv) k, m k⟩)).symm
  have cE (h A c s) : cob (E h A c) s = cob (fun t => c (ap A :: t)) s := by simp only [E, cob_sub, cob_cob, sub_zero]
  have key (j : ℕ) : ∃ h, Nat' h ∧ Good j h := by
    induction j with
    | zero => exact ⟨0, fun _ _ _ => rfl, fun n _ c s l k => absurd (fin (List.ne_nil_of_length_eq_add_one l)).2 k.not_ge⟩
    | succ j ih =>
      obtain ⟨h, na, g⟩ := ih
      refine ⟨fun c s => h c s + E h (sh lab s) (fun t => c t - cob (h c) t) s, fun γ c s => by simp only [sh_map eqv, nat na, cob_map, na γ], ?_⟩
      rintro (_ | n) hn c s l k co
      · omega
      have cn := cone (A := sh lab s) (c := fun t => c t - cob (h c) t) (n := n) fun t l m => by rw [cob_sub, cob_cob, co t l m, sub_self]
      have up {t : List I} {m} (l : t.length = m + 1) (lt : sh lab s ⊂ sh lab t) : D < (sh lab t).ncard + j := by
        have := Set.ncard_lt_ncard lt (fin (List.ne_nil_of_length_eq_add_one l)).1; omega
      rw [cob_add, ← eq_sub_iff_add_eq']
      refine (cob_congr fun t m lt => ?_).trans ((cE h _ (fun t => c t - cob (h c) t) s).trans (cn s l le_rfl))
      obtain e | ss := (sh_anti lab m).eq_or_ssubset
      · rw [e]
      replace lt : t.length = n + 1 := by omega
      have van (A) (a : sh lab s ⊆ A) (b : A ⊆ sh lab t) : E h A (fun t => c t - cob (h c) t) t = 0 :=
        sub_eq_zero.2 <| .symm <| g n (by omega) _ t lt (up lt ss) fun u lu mu =>
          (cone (c := fun t => c t - cob (h c) t) (fun t l m => by rw [cob_sub, cob_cob, co t l (a.trans m), sub_self]) u lu (b.trans mu)).trans <|
            sub_eq_zero.2 (g (n + 1) (by omega) c u lu (up lu (ss.trans_subset mu)) fun w lw mw => co w lw (ss.1.trans (mu.trans mw))).symm
      rw [van _ ss.1 le_rfl, van _ le_rfl ss.1]
  obtain ⟨h, na, g⟩ := key (D + 1)
  have cn (s l) := cone (A := ∅) (fun t l _ => co t l) s l (Set.empty_subset _)
  exact ⟨E h ∅ c, fun γ s => by simpa only [Set.smul_set_empty, inv] using nat na γ ∅ c s,
    fun s l ne => sub_eq_zero.2 (g n hn (fun t => c (ap ∅ :: t)) s l (by omega) fun t l m => (cn t l).trans (z t (ne.mono m))).symm, fun s l => (cE ..).trans (cn s l)⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F.SmithCochainDuality
