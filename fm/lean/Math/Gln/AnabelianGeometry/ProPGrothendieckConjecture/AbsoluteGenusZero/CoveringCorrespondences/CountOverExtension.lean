import Mathlib

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial

section core
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem s1_anti (Q : Fin 2 → End K V) (hQ : ∀ i, Injective (Q i)) (ha : Q 0 * Q 1 = -(Q 1 * Q 0))
    (h : End K V) (hc : ∀ i, Commute (Q i) h) (v : V) (hv : v ≠ 0)
    (hs : ∀ i, ∃ a b : K, a • v + b • h v = Q i v) : False := by
  obtain ⟨a, b, h0⟩ := hs 0
  obtain ⟨c, e, h1⟩ := hs 1
  have hc' : ∀ i x, Q i (h x) = h (Q i x) := fun i x => LinearMap.congr_fun (hc i).eq x
  have e1 : Q 0 (Q 1 v) = Q 1 (Q 0 v) := by
    have a1 : Q 0 (Q 1 v) = c • Q 0 v + e • h (Q 0 v) := by
      rw [← h1, map_add, map_smul, map_smul, hc']
    have a2 : Q 1 (Q 0 v) = a • Q 1 v + b • h (Q 1 v) := by
      rw [← h0, map_add, map_smul, map_smul, hc']
    rw [a1, a2, ← h0, ← h1]
    simp only [map_add, map_smul]
    module
  have e2 : Q 0 (Q 1 v) = -(Q 1 (Q 0 v)) := LinearMap.congr_fun ha v
  have e3 : (2 : K) • Q 0 (Q 1 v) = 0 := by
    rw [two_smul]; nth_rewrite 1 [e2]; rw [e1]; simp
  have e4 : Q 0 (Q 1 v) = 0 := by simpa using e3
  exact hv ((map_eq_zero_iff _ (hQ 1)).1 ((map_eq_zero_iff _ (hQ 0)).1 e4))

theorem s1_two [FiniteDimensional K V] (Q : Fin 2 → End K V) (hQ : ∀ i, Injective (Q i))
    (ha : Q 0 * Q 1 = -(Q 1 * Q 0)) (P : Submodule K V) (hP : ∀ i, ∀ x ∈ P, Q i x ∈ P)
    (v : V) (hv : v ≠ 0) (hvP : v ∈ P) : 2 ≤ finrank K P := by
  by_contra hlt
  have hle : (K ∙ v) ≤ P := (Submodule.span_singleton_le_iff_mem _ _).2 hvP
  have he : (K ∙ v) = P := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hv]; omega)
  refine s1_anti Q hQ ha 0 (fun i => Commute.zero_right _) v hv fun i => ?_
  have := hP i v hvP
  rw [← he, Submodule.mem_span_singleton] at this
  obtain ⟨a, h⟩ := this
  exact ⟨a, 0, by simpa using h⟩

theorem s1_eig [FiniteDimensional K V] (Q : Fin 2 → End K V) (hQ : ∀ i, Injective (Q i))
    (ha : Q 0 * Q 1 = -(Q 1 * Q 0)) (P : Submodule K V) (hP : ∀ i, ∀ x ∈ P, Q i x ∈ P)
    (h2 : finrank K P ≤ 2) (h : End K V) (hc : ∀ i, Commute (Q i) h)
    (v : V) (hv : v ≠ 0) (hvP : v ∈ P) (hh : h v ∈ P) : ∃ c : K, c • v = h v := by
  by_contra hn
  have hli : LinearIndependent K ![v, h v] := by
    rw [LinearIndependent.pair_iff' hv]
    intro a e; exact hn ⟨a, e⟩
  have hle : Submodule.span K (Set.range ![v, h v]) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hvP
    · exact hh
  have he := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_eq_card hli]; simpa using h2)
  refine s1_anti Q hQ ha h hc v hv fun i => ?_
  have := hP i v hvP
  rw [← he, Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at this
  exact this

omit [CharZero K] in
theorem s1_proj {J : Type*} [DecidableEq J] (w : J → J → End K V) (c : J → J → J → K)
    (hc : ∀ i i', i ≠ i' → c i i' i ≠ c i i' i') (U : Submodule K V)
    (hU : ∀ i i', ∀ x ∈ U, w i i' x ∈ U) (F : Finset J) :
    ∀ x : J → V, (∀ s i i', i ≠ i' → w i i' (x s) = c i i' s • x s) → ∑ s ∈ F, x s ∈ U →
      ∀ i ∈ F, x i ∈ U := by
  induction F using Finset.induction_on with
  | empty => intro x _ _ i hi; simp at hi
  | insert a F haF ih =>
    intro x hx hs
    have key : ∀ i ∈ F, x i ∈ U := by
      intro i hi
      have hia : i ≠ a := fun e => haF (e ▸ hi)
      have h1 : ∑ s ∈ F, (c i a s - c i a a) • x s ∈ U := by
        have := U.sub_mem (hU i a _ hs) (U.smul_mem (c i a a) hs)
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert haF,
          hx a i a hia, sub_self, zero_add] at this
        simpa only [hx _ i a hia, sub_smul] using this
      have h2 := ih (fun s => (c i a s - c i a a) • x s)
        (fun s k k' hk => by rw [map_smul, hx s k k' hk, smul_comm]) h1 i hi
      exact (U.smul_mem_iff (sub_ne_zero.2 (hc i a hia))).1 h2
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_insert haF] at hs
      simpa using U.sub_mem hs (U.sum_mem key)
    · exact key i hi

theorem s1_core [FiniteDimensional K V] {ι : Type*} (N : ℕ) (T : ι → End K V) (Q : Fin 2 → End K V)
    (hQ : ∀ i, Injective (Q i)) (ha : Q 0 * Q 1 = -(Q 1 * Q 0)) (hT : ∀ σ, Injective (T σ))
    (hQT : ∀ i σ, Commute (Q i) (T σ)) (hd : finrank K V ≤ 2 * N) (j : V) (hj : j ≠ 0)
    (γ : Fin N → ι) (ht : ∀ i i', i ≠ i' → ∃ w, ∃ c : Fin N → K, c i ≠ c i' ∧
      ∀ s, T w (T (γ s) j) = c s • T (γ s) j) :
    finrank K V = 2 * N ∧
    (∀ U : Submodule K V, (∀ x ∈ U, (∀ i, Q i x ∈ U) ∧ ∀ σ, T σ x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ∀ h : End K V, (∀ i, Commute (Q i) h) → (∀ σ, Commute (T σ) h) → ∃ c : K, ∀ x, h x = c • x := by
  classical
  have hN : 0 < N := by
    have : Nontrivial V := ⟨⟨j, 0, hj⟩⟩
    have := finrank_pos (R := K) (M := V)
    omega
  have : Nonempty ι := ⟨γ ⟨0, hN⟩⟩
  choose! w c hc hw using ht
  let D : Fin N → Submodule K V := fun s =>
    { carrier := {x | ∀ i i', i ≠ i' → T (w i i') x = c i i' s • x}
      add_mem' := fun hx hy i i' h => by rw [map_add, hx i i' h, hy i i' h, smul_add]
      zero_mem' := fun i i' _ => by simp
      smul_mem' := fun a x hx i i' h => by rw [map_smul, hx i i' h, smul_comm] }
  have hD : ∀ (f : End K V), (∀ σ, Commute (T σ) f) → ∀ s, ∀ x ∈ D s, f x ∈ D s := by
    intro f hf s x hx i i' h
    have : T (w i i') (f x) = f (T (w i i') x) := LinearMap.congr_fun (hf _).eq x
    rw [this, hx i i' h, map_smul]
  have hDQ : ∀ s i, ∀ x ∈ D s, Q i x ∈ D s := fun s i => hD _ (fun σ => (hQT i σ).symm) s
  have hjD : ∀ s, T (γ s) j ∈ D s := fun s i i' h => hw i i' h s
  have hj0 : ∀ s, T (γ s) j ≠ 0 := fun s e => hj ((map_eq_zero_iff _ (hT _)).1 e)
  have h2 : ∀ s, 2 ≤ finrank K (D s) := fun s => s1_two Q hQ ha _ (hDQ s) _ (hj0 s) (hjD s)
  have hP : ∀ U : Submodule K V, (∀ σ, ∀ x ∈ U, T σ x ∈ U) → ∀ x : ∀ s, D s,
      ∑ s, (x s : V) ∈ U → ∀ i, (x i : V) ∈ U := fun U hU x hx i =>
    s1_proj (fun i i' => T (w i i')) c hc U (fun i i' => hU _) Finset.univ (fun s => x s)
      (fun s => (x s).2) hx i (Finset.mem_univ _)
  let φ : (∀ s, D s) →ₗ[K] V := ∑ s, (D s).subtype ∘ₗ LinearMap.proj s
  have hφ : ∀ x, φ x = ∑ s, (x s : V) := fun x => by simp [φ]
  have hinj : Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext s
    simpa using hP ⊥ (fun σ x hx => by simp_all) x (by rw [← hφ, hx]; simp) s
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hle
  have hge : ∑ _s : Fin N, 2 ≤ ∑ s, finrank K (D s) := Finset.sum_le_sum fun s _ => h2 s
  have hs2 : ∑ _s : Fin N, 2 = 2 * N := by simp [mul_comm]
  have he : ∀ s, finrank K (D s) = 2 := fun s =>
    ((Finset.sum_eq_sum_iff_of_le fun s _ => h2 s).1 (by omega) s (Finset.mem_univ _)).symm
  have hsur : Surjective φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [Module.finrank_pi_fintype]; omega
  have hsimp : ∀ U : Submodule K V, (∀ x ∈ U, (∀ i, Q i x ∈ U) ∧ ∀ σ, T σ x ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    have hfill : ∀ s, ∀ v ∈ U, v ∈ D s → v ≠ 0 → D s ≤ U := by
      intro s v hv hv' hv0
      have := s1_two Q hQ ha (U ⊓ D s) (fun i x hx => ⟨(hU x hx.1).1 i, hDQ s i x hx.2⟩) v hv0 ⟨hv, hv'⟩
      exact inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [he]; exact this))
    rw [or_iff_not_imp_left]
    intro hb
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff U).1 hb
    obtain ⟨x, rfl⟩ := hsur y
    obtain ⟨i, hi⟩ : ∃ i, (x i : V) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hy0 (by simp [hφ, hn])
    have h1 := hfill i _ (hP U (fun σ x hx => (hU x hx).2 σ) x (hφ x ▸ hy) i) (x i).2 hi (hjD i)
    have hr : ∀ x ∈ U, T (γ i) x ∈ U := fun x hx => (hU x hx).2 _
    have hs : Surjective ((T (γ i)).restrict hr) :=
      LinearMap.injective_iff_surjective.1 fun a b e => Subtype.ext (hT _ (congrArg Subtype.val e))
    obtain ⟨z, hz⟩ := hs ⟨_, h1⟩
    have hzj : z.1 = j := hT _ (congrArg Subtype.val hz)
    have hjU : j ∈ U := hzj ▸ z.2
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsur y
    rw [hφ]
    exact U.sum_mem fun s _ => hfill s _ ((hU j hjU).2 _) (hjD s) (hj0 s) (x s).2
  refine ⟨by omega, hsimp, fun h hhQ hhT => ?_⟩
  obtain ⟨a, hav⟩ := s1_eig Q hQ ha (D ⟨0, hN⟩) (hDQ _) (he _).le h hhQ _ (hj0 _) (hjD _)
    (hD h hhT _ _ (hjD _))
  have hst : ∀ f : End K V, Commute f h → ∀ x ∈ h.eigenspace a, f x ∈ h.eigenspace a := by
    intro f hf x hx
    rw [End.mem_eigenspace_iff] at hx ⊢
    have : f (h x) = h (f x) := LinearMap.congr_fun hf.eq x
    rw [← this, hx, map_smul]
  rcases hsimp (h.eigenspace a) (fun x hx => ⟨fun i => hst _ (hhQ i) x hx, fun σ => hst _ (hhT σ) x hx⟩)
    with e | e
  · exact absurd (by rw [← Submodule.mem_bot K, ← e, End.mem_eigenspace_iff, hav]) (hj0 ⟨0, hN⟩)
  · exact ⟨a, fun x => End.mem_eigenspace_iff.1 (e ▸ Submodule.mem_top)⟩
end core
end ProPGrothendieck.AbsoluteGenusZero.N
