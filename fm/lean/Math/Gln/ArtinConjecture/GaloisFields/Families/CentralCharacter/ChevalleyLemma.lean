import Mathlib
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.F8_cen

theorem krull_mem {R T : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [CommRing T] [Algebra R T]
    [Module.Finite R T] (I : Ideal T) (L : T)
    (h : ∀ j, ∃ t ∈ I, L - t ∈ (maximalIdeal R ^ j • ⊤ : Submodule R T)) : L ∈ I := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := R) (M := T ⧸ I) (maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  let f : T →ₗ[R] T ⧸ I := (Ideal.Quotient.mkₐ R I).toLinearMap
  have hmem : (Ideal.Quotient.mk I L) ∈ (⨅ i : ℕ, (maximalIdeal R ^ i • ⊤ : Submodule R (T ⧸ I))) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨t, ht, hd⟩ := h i
    have e : Ideal.Quotient.mk I L = f (L - t) := by
      simp [f, Ideal.Quotient.eq_zero_iff_mem.mpr ht]
    rw [e]
    have : f (L - t) ∈ (maximalIdeal R ^ i • ⊤ : Submodule R T).map f := Submodule.mem_map_of_mem hd
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  rw [hK, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

theorem chevalley {R T : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Finite (ResidueField R)]
    [CommRing T] [Algebra R T] [Module.Finite R T] [IsAdicComplete (maximalIdeal R) T] (𝒳 : Set (Ideal T))
    (h𝒳 : ∀ t, (∀ I ∈ 𝒳, t ∈ I) → t = 0) (k : ℕ) :
    ∃ F : Finset (Ideal T), (↑F ⊆ 𝒳) ∧ ∀ t, (∀ I ∈ F, t ∈ I) → t ∈ (maximalIdeal R ^ k • ⊤ : Submodule R T) := by
  classical
  by_contra hcon
  push Not at hcon
  set m := maximalIdeal R with hm
  let N : ℕ → Submodule R T := fun j => m ^ j • ⊤
  have hfin : ∀ j, Finite (T ⧸ N j) := fun j => by
    have : Finite (R ⧸ m ^ j) :=
      @Ideal.finite_quotient_pow R _ m (IsNoetherian.noetherian m) (inferInstanceAs (Finite (ResidueField R))) j
    have : Finite (T ⧸ (⊤ : Submodule R T)) := inferInstance
    exact Submodule.finite_quotient_smul (m ^ j) (Module.Finite.fg_top)
  let good : ∀ j, (T ⧸ N j) → Prop := fun j e => ∀ F : Finset (Ideal T), ↑F ⊆ 𝒳 →
    ∃ t, (∀ I ∈ F, t ∈ I) ∧ t ∉ N k ∧ Submodule.Quotient.mk t = e
  have cover : ∀ j (S : Set (T ⧸ N j)), (∀ F : Finset (Ideal T), ↑F ⊆ 𝒳 →
      ∃ t, (∀ I ∈ F, t ∈ I) ∧ t ∉ N k ∧ (Submodule.Quotient.mk t : T ⧸ N j) ∈ S) → ∃ e ∈ S, good j e := by
    intro j S hS
    by_contra hno
    push Not at hno
    have : Fintype (T ⧸ N j) := @Fintype.ofFinite _ (hfin j)
    have hbad : ∀ e : T ⧸ N j, ∃ F : Finset (Ideal T), ↑F ⊆ 𝒳 ∧ (e ∈ S →
        ∀ t, (∀ I ∈ F, t ∈ I) → t ∉ N k → (Submodule.Quotient.mk t : T ⧸ N j) ≠ e) := by
      intro e
      by_cases he : e ∈ S
      · have := hno e he
        simp only [good, not_forall, not_exists, not_and] at this
        obtain ⟨F, hF, hF2⟩ := this
        exact ⟨F, hF, fun _ t h1 h2 => hF2 t h1 h2⟩
      · exact ⟨∅, by simp, fun h => absurd h he⟩
    choose Fe hFe hFe2 using hbad
    let F : Finset (Ideal T) := Finset.univ.biUnion Fe
    have hF : ↑F ⊆ 𝒳 := by
      intro I hI
      obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI)
      exact hFe e he
    obtain ⟨t, ht, htk, htS⟩ := hS F hF
    refine hFe2 _ htS t (fun I hI => ht I ?_) htk rfl
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hI⟩
  have step : ∀ j t, good j (Submodule.Quotient.mk t) →
      ∃ u, good (j + 1) (Submodule.Quotient.mk u) ∧ u - t ∈ N j := by
    intro j t ht
    obtain ⟨e, ⟨u, hu1, hu2⟩, he⟩ := cover (j + 1)
      {e | ∃ u, (Submodule.Quotient.mk u : T ⧸ N (j + 1)) = e ∧
        (Submodule.Quotient.mk u : T ⧸ N j) = Submodule.Quotient.mk t}
      (fun F hF => by
        obtain ⟨s, hs, hsk, hse⟩ := ht F hF
        exact ⟨s, hs, hsk, s, rfl, hse⟩)
    refine ⟨u, hu1 ▸ he, ?_⟩
    exact (Submodule.Quotient.eq _).mp hu2
  obtain ⟨e0, -, he0⟩ := cover 0 Set.univ (fun F hF => by
    obtain ⟨t, ht, htk⟩ := hcon F hF
    exact ⟨t, ht, htk, Set.mem_univ _⟩)
  obtain ⟨t0, rfl⟩ := Submodule.Quotient.mk_surjective _ e0
  let nx : ℕ → T → T := fun j t =>
    if h : good j (Submodule.Quotient.mk t) then (step j t h).choose else t
  let sq : ℕ → T := fun j => Nat.rec t0 (fun j t => nx j t) j
  have hsq : ∀ j, good j (Submodule.Quotient.mk (sq j)) ∧ sq (j + 1) - sq j ∈ N j := by
    intro j
    induction j with
    | zero =>
      have h0 : good 0 (Submodule.Quotient.mk (sq 0)) := he0
      refine ⟨h0, ?_⟩
      show nx 0 (sq 0) - sq 0 ∈ N 0
      simp only [nx, dif_pos h0]
      exact (step 0 (sq 0) h0).choose_spec.2
    | succ j ih =>
      have hg : good (j + 1) (Submodule.Quotient.mk (sq (j + 1))) := by
        show good (j + 1) (Submodule.Quotient.mk (nx j (sq j)))
        simp only [nx, dif_pos ih.1]
        exact (step j (sq j) ih.1).choose_spec.1
      refine ⟨hg, ?_⟩
      show nx (j + 1) (sq (j + 1)) - sq (j + 1) ∈ N (j + 1)
      simp only [nx, dif_pos hg]
      exact (step (j + 1) (sq (j + 1)) hg).choose_spec.2
  have hmono : ∀ a b, a ≤ b → N b ≤ N a := fun a b h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have hcau : ∀ a b, a ≤ b → sq b - sq a ∈ N a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h2 : sq (b + 1) - sq b ∈ N a := hmono a b hab (hsq b).2
      have := (N a).add_mem h2 ih
      simpa using this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := m) (M := T) inferInstance (f := sq) (fun {a b} hab => by
    rw [SModEq.sub_mem]
    rw [← neg_sub]; exact (N a).neg_mem (hcau a b hab))
  have hL' : ∀ j, sq j - L ∈ N j := fun j => by
    have := hL j
    rw [SModEq.sub_mem] at this
    exact this
  have hLI : ∀ I ∈ 𝒳, L ∈ I := by
    intro I hI
    apply krull_mem (R := R) I L
    intro j
    obtain ⟨t, ht, -, hte⟩ := (hsq j).1 {I} (by simpa using hI)
    refine ⟨t, ht I (Finset.mem_singleton_self I), ?_⟩
    have h1 : t - sq j ∈ N j := (Submodule.Quotient.eq _).mp hte
    have := (N j).add_mem h1 (hL' j)
    have h3 : L - t = -((t - sq j) + (sq j - L)) := by ring
    rw [h3]; exact (N j).neg_mem this
  have hL0 := h𝒳 L hLI
  obtain ⟨t, -, htk, hte⟩ := (hsq k).1 ∅ (by simp)
  apply htk
  have h1 : t - sq k ∈ N k := (Submodule.Quotient.eq _).mp hte
  have := (N k).add_mem h1 (hL' k)
  rw [hL0] at this
  simpa using this

end ArtinGaloisProofs.F8_cen
