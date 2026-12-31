import Mathlib
namespace ArtinSoluble.L.Crys.BorelWeil₂
open Function
variable {K H β M : Type} [DecidableEq K] [AddCommGroup M] {bK : K → β} {bH : H → β}

def Adm (bK : K → β) (bH : H → β) (s : K → H) : Prop := Injective s ∧ ∀ k, bH (s k) = bK k

theorem Adm.perm {s : K → H} (h : Adm bK bH s) {k l : K} (e : bK k = bK l) : Adm bK bH (s ∘ Equiv.swap k l) :=
  ⟨h.1.comp (Equiv.injective _), fun t => by
    simp only [comp_apply, h.2]; exact Equiv.apply_swap_eq_self e t⟩

theorem Adm.move {s : K → H} (h : Adm bK bH s) {k : K} {j : H} (hj : ∀ t, s t ≠ j) (e : bH j = bK k) :
    Adm bK bH (update s k j) := by
  refine ⟨fun a b => ?_, fun t => ?_⟩
  · have := @h.1 a b
    simp only [update_apply]; grind
  · have := h.2 t
    simp only [update_apply]; grind

theorem update_perm (s : K → H) (σ : Equiv.Perm K) (t : K) (j : H) : update (s ∘ σ) t j = update s (σ t) j ∘ σ := by
  ext a; simp [update_apply]

variable [Fintype K]

theorem conn {P : (K → H) → Prop} {t : K → H} (ht : Adm bK bH t) (h0 : P t)
    (hp : ∀ s k l, Adm bK bH s → k ≠ l → bK k = bK l → s k = t l → P (s ∘ Equiv.swap k l) → P s)
    (hm : ∀ s l, Adm bK bH s → (∀ k, s k ≠ t l) → P (update s l (t l)) → P s) : ∀ s, Adm bK bH s → P s := by
  suffices h : ∀ (D : Finset K) s, Adm bK bH s → (∀ k ∉ D, s k = t k) → P s from fun s hs => h Finset.univ s hs (by simp)
  intro D
  induction D using Finset.induction with
  | empty => intro s _ h; rwa [show s = t from funext fun k => h k (by simp)]
  | insert l D hl ih =>
    intro s hs h
    by_cases e : s l = t l
    · exact ih s hs (by grind)
    by_cases e' : ∃ k, s k = t l
    · obtain ⟨k, hk⟩ := e'
      have hb : bK k = bK l := by rw [← hs.2, hk, ht.2]
      refine hp s k l hs (by grind) hb hk (ih _ (hs.perm hb) fun a ha => ?_)
      have := @ht.1 k l
      simp only [comp_apply, Equiv.swap_apply_def]; grind
    · push Not at e'
      refine hm s l hs e' (ih _ (hs.move e' (ht.2 l)) fun a ha => ?_)
      simp only [update_apply]; grind

theorem const_pair (g : (K → H) → K → M) (i j : H)
    (hp : ∀ s k l t, Adm bK bH s → k ≠ l → bK k = bK l → s (Equiv.swap k l t) = i → (∀ t, s t ≠ j) →
      g (s ∘ Equiv.swap k l) t = g s (Equiv.swap k l t))
    (hm : ∀ s k l q, Adm bK bH s → k ≠ l → j ≠ q → (∀ t, s t ≠ j) → (∀ t, s t ≠ q) → bH q = bK l → s k = i →
      g (update s l q) k = g s k) : ∃ X, ∀ s k, Adm bK bH s → s k = i → (∀ t, s t ≠ j) → g s k = X := by
  by_cases h : ∃ t k, Adm bK bH t ∧ t k = i ∧ ∀ a, t a ≠ j
  swap
  · exact ⟨0, fun s k a b c => (h ⟨s, k, a, b, c⟩).elim⟩
  obtain ⟨t, o, ht, hi, hj⟩ := h
  have key : ∀ s, Adm bK bH s → s o = i → (∀ a, s a ≠ j) → g s o = g t o := by
    refine conn ht (fun _ _ => rfl) (fun s k l hs kl hb e ih si sj => ?_) (fun s l hs e ih si sj => ?_)
    · have h1 := @ht.1 o l
      have h2 := @hs.1 k o
      have : Equiv.swap k l o = o := Equiv.swap_apply_of_ne_of_ne (by clear hp hm ih; grind) (by clear hp hm ih; grind)
      rw [← ih (by simp [this, si]) (fun a => sj _), hp s k l o hs kl hb (by rw [this, si]) sj, this]
    · have : o ≠ l := by rintro rfl; exact e o (si.trans hi.symm)
      rw [← ih (by simp [this, si]) (fun a => by rw [update_apply]; split_ifs; exacts [hj _, sj _]),
        hm s o l _ hs this (hj l).symm sj e (ht.2 l) si]
  refine ⟨g t o, fun s k hs si sj => ?_⟩
  by_cases e : k = o
  · subst e; exact key s hs si sj
  have hb : bK k = bK o := by rw [← hs.2, si, ← hi, ht.2]
  rw [← key _ (hs.perm hb) (by simp [si]) (fun a => sj _), hp s k o o hs e hb (by simp [si]) sj]; simp

theorem additive (d : (K → H) → M) (f : H → H → M)
    (hp : ∀ s k l, Adm bK bH s → k ≠ l → bK k = bK l → d (s ∘ Equiv.swap k l) = d s)
    (hm : ∀ s k j, Adm bK bH s → (∀ t, s t ≠ j) → bH j = bK k → d (update s k j) - d s = f (s k) j) :
    ∃ (c : M) (x : H → M), ∀ s, Adm bK bH s → d s = c + ∑ k, x (s k) := by
  classical
  have back : ∀ s k j, Adm bK bH s → (∀ t, s t ≠ j) → bH j = bK k → d s - d (update s k j) = f j (s k) := fun s k j hs hj e => by
    simpa using hm _ k (s k) (hs.move hj e) (fun t => by
      rw [update_apply]; split_ifs with h; exacts [(hj k).symm, hs.1.ne h]) (hs.2 k)
  have blk : ∀ b, ∃ x : H → M, ∀ s k j, Adm bK bH s → (∀ t, s t ≠ j) → bH j = bK k → bK k = b →
      d (update s k j) - d s = x j - x (s k) := by
    intro b
    by_cases h : ∃ o, bH o = b
    swap
    · exact ⟨0, fun s k j _ _ e e' => (h ⟨j, e.trans e'⟩).elim⟩
    obtain ⟨o, rfl⟩ := h
    refine ⟨fun j => if j = o then 0 else f o j, fun s k j hs hj e eo => ?_⟩
    by_cases h1 : j = o
    · subst h1; simp [hj k, ← back s k j hs hj e]
    by_cases h2 : s k = o
    · simp [h1, h2, hm s k j hs hj e]
    simp only [h1, h2, if_false]
    by_cases h3 : ∃ l, s l = o
    · obtain ⟨l, rfl⟩ := h3
      have kl : k ≠ l := fun h => h2 (by rw [h])
      have b1 := back _ k (s l) (hs.move hj (e.trans (eo.trans (hs.2 l)))) (fun t => by
        rw [update_apply]; split_ifs with h; exacts [h1, hs.1.ne h]) eo.symm
      have : update (update s l j) k (s l) = update s k j ∘ Equiv.swap k l := by
        clear * - kl; ext t; simp only [comp_apply, update_apply, Equiv.swap_apply_def]; grind
      rw [update_of_ne kl, this, hp _ k l (hs.move hj e) kl (eo.trans (hs.2 l))] at b1
      rw [← b1, ← hm s l j hs hj (e.trans (eo.trans (hs.2 l)))]; abel
    · push Not at h3
      have b1 := hm _ k j (hs.move h3 eo.symm) (fun t => by
        rw [update_apply]; split_ifs with h; exacts [Ne.symm h1, hj t]) e
      simp only [update_idem, update_self] at b1
      rw [← b1, ← back s k o hs h3 eo.symm]; abel
  choose x hx using blk
  by_cases h : ∃ t, Adm bK bH t
  swap
  · exact ⟨0, 0, fun s a => (h ⟨s, a⟩).elim⟩
  obtain ⟨t, ht⟩ := h
  refine ⟨d t - ∑ k, x (bH (t k)) (t k), fun j => x (bH j) j,
    conn ht (by simp) (fun s k l hs kl hb _ ih => ?_) (fun s l hs e ih => ?_)⟩
  · rw [← hp s k l hs kl hb, ih]; congr 1
    exact Equiv.sum_comp (Equiv.swap k l) fun k => x (bH (s k)) (s k)
  · have h1 := hx _ s l _ hs e (ht.2 l) rfl
    have h2 : ∑ k, x (bH (update s l (t l) k)) (update s l (t l) k) - ∑ k, x (bH (s k)) (s k) =
        x (bK l) (t l) - x (bK l) (s l) := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single l (fun k hk => by simp [hk])]; simp [ht.2, hs.2]
    linear_combination (norm := abel) ih - h1 + h2

theorem comb (δ : (K → H) → (K → H) → M)
    (perm : ∀ s x k l, Adm bK bH s → k ≠ l → bK k = bK l → δ (s ∘ Equiv.swap k l) (x ∘ Equiv.swap k l) = δ s x)
    (off : ∀ s k l j q, Adm bK bH s → k ≠ l → j ≠ q → (∀ t, s t ≠ j) → (∀ t, s t ≠ q) → bH q = bK l →
      δ (update s l q) (update (update s l q) k j) = δ s (update s k j))
    (diag : ∀ s k l j q, Adm bK bH s → k ≠ l → j ≠ q → (∀ t, s t ≠ j) → (∀ t, s t ≠ q) → bH q = bK l → bH j = bK k →
      δ (update (update s l q) k j) (update (update s l q) k j) - δ (update s l q) (update s l q) =
        δ (update s k j) (update s k j) - δ s s) :
    ∃ (c : M) (X : H → H → M), ∀ s, Adm bK bH s →
      δ s s = c + ∑ k, X (s k) (s k) ∧ ∀ k j, (∀ t, s t ≠ j) → δ s (update s k j) = X j (s k) := by
  classical
  choose X hX using fun i j => const_pair (bK := bK) (bH := bH) (fun s k => δ s (update s k j)) i j
    (fun s k l t hs kl hb _ _ => by simp only [update_perm, perm _ _ _ _ hs kl hb])
    (fun s k l q hs kl jq hj hq e _ => off s k l j q hs kl jq hj hq e)
  choose! f hf using fun i j (ij : bH j = bH i) => const_pair (bK := bK) (bH := bH)
    (fun s k => δ (update s k j) (update s k j) - δ s s) i j
    (fun s k l t hs kl hb hi hj => by
      simp only [update_perm]
      rw [perm _ _ _ _ hs kl hb, perm _ _ _ _ (hs.move hj (by rw [ij, ← hi, hs.2])) kl hb])
    (fun s k l q hs kl jq hj hq e hi => diag s k l j q hs kl jq hj hq e (by rw [ij, ← hi, hs.2]))
  obtain ⟨c, x, h⟩ := additive (bK := bK) (bH := bH) (fun s => δ s s) f (fun s => perm s s)
    (fun s k j hs hj e => hf _ j (by rw [e, hs.2]) s k hs rfl hj)
  exact ⟨c, fun j i => if i = j then x i else X i j, fun s hs => ⟨by simpa using h s hs, fun k j hj => by
    simpa [hj k] using hX _ j s k hs rfl hj⟩⟩

end ArtinSoluble.L.Crys.BorelWeil₂
