import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.Step
set_option autoImplicit false
open Filter Multiset
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.A
theorem split {α : Type} {H : α → ℤ} {k : ℤ} {v : Multiset α} (h : ∀ u ∈ v, H u = k ∨ H u = k + 1) : v = pr H (k + 1) v + pr H k v :=
  ext1 (F := .id _) (G := pr H (k + 1) + pr H k) v fun u hu => by rcases h u hu with h | h <;> simp [levelPart_singleton, h]
namespace Step
variable {n : ℕ} {L : Lat (n + 1)} (S : Step L)
def w : Multiset S.R.E := S.π (pr S.H 0 L.y)
def nn (s e : S.R.E) : ℕ := count s (S.R.m S.w {e})
theorem inj (k : ℤ) : Function.Injective (S.σ k) := fun e e' h => singleton_inj.1 (by rw [← S.πσ, h, S.πσ])
theorem su (k : ℤ) (a : Multiset S.R.E) : S.π (a.map (S.σ k)) = a := ext1 (F := S.π.comp (mapAddMonoidHom (S.σ k))) (G := .id _) a fun e _ => S.πσ k e
theorem a1 (s e : S.R.E) : ∀ᶠ k in atTop, count (S.σ k s) (L.m L.y {S.σ k e}) = S.nn s e := by
  filter_upwards [S.G L.y 0 (L.lx S.lev).2 {e}, S.Hσ s] with k h1 h2
  rw [add_zero, map_singleton] at h1
  rw [← count_levelPart h2, h1, count_map_eq_count' _ _ (S.inj k)]; rfl
theorem a3 (s : S.R.E) : ∀ᶠ k in atTop, pr S.H (k + 1) (L.m L.x {S.σ k s}) = {S.σ (k + 1) s} := by
  filter_upwards [S.G L.x 1 (L.lx S.lev).1 {s}] with k h
  rwa [map_singleton, S.πx, S.R.cm, S.R.mo, map_singleton] at h
def ν (s : S.R.E) (a : Multiset S.R.E) (k : ℤ) : Multiset L.E := pr S.H k (L.m L.x {S.σ k s}) - a.map (S.σ k)
theorem a2 (s : S.R.E) (a : Multiset S.R.E) (ha : ∀ e, count e a ≤ S.nn s e) : ∀ᶠ k in atTop,
    (∀ u, count u (a.map (S.σ k)) ≤ count (S.σ k s) (L.m L.y {u})) ∧ pr S.H k (L.m L.x {S.σ k s}) = a.map (S.σ k) + S.ν s a k := by
  filter_upwards [ev_mem a fun e _ => (S.a1 s e).and (S.Hσ e)] with k h
  have h1 (u) : count u (a.map (S.σ k)) ≤ count (S.σ k s) (L.m L.y {u}) := by
    by_cases hu : u ∈ a.map (S.σ k)
    · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hu
      rw [count_map_eq_count' _ _ (S.inj k), (h e he).1]; exact ha e
    · rw [count_eq_zero.2 hu]; exact Nat.zero_le _
  refine ⟨h1, (add_tsub_cancel_of_le (le_iff_count.2 fun u => ?_)).symm⟩
  by_cases hu : u ∈ a.map (S.σ k)
  · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hu
    rw [count_levelPart (h e he).2]; exact (h1 _).trans (L.T _ _)
  · rw [count_eq_zero.2 hu]; exact Nat.zero_le _
theorem key (s : S.R.E) (a : Multiset S.R.E) (ha : ∀ e, count e a = S.nn s e) (h : ∀ᶠ k in atTop, ∀ f ∈ a, f ∉ S.π (S.ν s a k)) : ∀ᶠ k in atTop,
    L.toRg.MultisetPairCondition L.x L.y (S.σ k s) ∧ L.m L.x {S.σ k s} = {S.σ (k + 1) s} + a.map (S.σ k) ∧ S.ν s a k = 0 := by
  filter_upwards [h, S.a2 s a fun e => (ha e).le, S.a3 s, S.Hσ s] with k h ⟨h1, h2⟩ h3 ht
  have A (u) (hu : S.σ k s ∈ L.m L.y {u}) : S.H u = k ∨ S.H u = k + 1 := by
    have := S.lev.m (L.lx S.lev).2 (le_s u) _ hu
    have := S.lev.m (L.lx S.lev).1 (le_s _) u (count_pos.1 ((count_pos.2 hu).trans_le (L.T _ _)))
    omega
  have B (u) (hu : S.σ k s ∈ L.m L.y {u}) (hk : S.H u = k) : u ∉ S.ν s a k := fun hν => by
    have : s ∈ S.π (pr S.H (0 + k) (L.m L.y {u})) := (mem_addMonoidHom_multiset_iff _ _ _).2 ⟨_, mem_levelPart.2 ⟨hu, by omega⟩, by simp [S.πσ]⟩
    rw [S.πm _ _ _ _ (L.lx S.lev).2 (by simpa using hk)] at this
    obtain ⟨f, hf, hs⟩ := (mem_addMonoidHom_multiset_iff _ _ _).1 this
    exact h f (count_pos.1 (by rw [ha]; exact count_pos.2 hs)) ((mem_addMonoidHom_multiset_iff _ _ _).2 ⟨u, hν, hf⟩)
  have sy : L.toRg.MultisetPairCondition L.x L.y (S.σ k s) := (L.S _).resolve_right fun ⟨f, p, q⟩ => by
    rcases A f (count_pos.1 p) with hk | hk
    · rw [← count_levelPart hk, h2, count_add, count_eq_zero.2 (B f (count_pos.1 p) hk)] at q
      have := h1 f; omega
    · rw [← count_levelPart hk, h3, count_singleton] at q
      split_ifs at q <;> omega
  have C (u) (hu : u ∈ L.m L.x {S.σ k s}) : S.σ k s ∈ L.m L.y {u} := count_pos.1 (by rw [sy u]; exact count_pos.2 hu)
  have z : S.ν s a k = 0 := eq_zero_of_forall_notMem fun u hu => by
    have := mem_levelPart.1 (h2 ▸ mem_add.2 (Or.inr hu))
    exact B u (C u this.1) this.2 hu
  refine ⟨sy, ?_, z⟩
  rw [split fun u hu => A u (C u hu), h3, h2, z, add_zero]
theorem cs {v : Multiset L.E} {k : ℤ} (hv : ∀ u ∈ v, S.H u ≤ k + 1) : co k (L.Φ v) = co k (L.Φ (pr S.H (k + 1) v)) + S.R.Φ (S.π (pr S.H k v)) :=
  ext1 (F := (co k).comp L.Φ) (G := ((co k).comp L.Φ).comp (pr S.H (k + 1)) + (S.R.Φ.comp S.π).comp (pr S.H k)) v fun u hu => by
    have := hv u hu
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply]
    by_cases p : S.H u = k + 1
    · simp [levelPart_singleton, p]
    · rw [S.Φπ _ _ (by simp; omega)]; simp [levelPart_singleton, p]
theorem Φσ (e : S.R.E) : ∀ᶠ k in atTop, co k (L.Φ {S.σ k e}) = S.R.Φ {e} ∧ ∀ μ ∈ L.Φ {S.σ k e}, μ 0 ≤ k := by
  filter_upwards [S.Hσ e] with k h
  refine ⟨?_, fun μ hμ => h ▸ (S.lev _).1 μ hμ⟩
  rw [← S.Φπ _ _ (by simp [h]), levelPart_eq_self (by simp [h]), S.πσ]
def sig (k : ℤ) : Multiset (Z n) := co k (L.Φ {S.σ (k + 1) S.R.o})
theorem sg (a : Multiset S.R.E) (ha : ∀ e, count e a ≤ S.nn S.R.o e) :
    ∀ᶠ k in atTop, S.sig (k + 1) + (S.R.Φ a + S.R.Φ (S.π (S.ν S.R.o a (k + 1)))) = S.sig k + pw n 1 := by
  filter_upwards [sh 1 (S.a2 _ a ha), sh 1 (S.a3 S.R.o), sh 1 (S.Φσ S.R.o), sh 1 (S.Hσ S.R.o)] with k ⟨_, h1⟩ h2 ⟨h3, h4⟩ h5
  have e := S.cs (k := k + 1) (v := L.m L.x {S.σ (k + 1) S.R.o}) fun u hu => by have := S.lev.m (L.lx S.lev).1 (le_s _) u hu; omega
  have c := firstSlice_pw (n := n) 1 one_ne_zero
  have e' := co_cv' (h := 0) (f := pw (n + 1) 1) (fun μ hμ => by have := c.2.2 μ hμ; omega) h4
  rw [zero_add, zero_add, c.1, c.2.1, h3, S.R.Φo, cv0, zero_convolution₂] at e'
  rw [h1, h2, L.Φm, L.Φx, e', _root_.map_add, _root_.map_add, S.su] at e
  exact e.symm
theorem xle (a : Multiset S.R.E) (ha : ∀ e, count e a ≤ S.nn S.R.o e) : S.R.Φ a ≤ pw n 1 := le_iff_count.2 fun τ => by
  by_contra hc
  have h : ∀ᶠ k in atTop, count τ (S.sig (k + 1)) < count τ (S.sig k) := (S.sg a ha).mono fun k h => by
    have := congrArg (count τ) h
    simp only [count_add] at this; omega
  obtain ⟨c, hc⟩ := ev_c (fun k => count τ (S.sig k)) (h.mono fun _ h => h.le)
  obtain ⟨k, h1, h2⟩ := (h.and hc).exists
  omega
theorem x1 : ∃ x : Multiset S.R.E, S.R.Φ x ≤ pw n 1 ∧ (∀ᶠ k in atTop, L.m L.x {S.σ k S.R.o} = {S.σ (k + 1) S.R.o} + x.map (S.σ k)) ∧
    ∀ᶠ k in atTop, S.sig (k + 1) + S.R.Φ x = S.sig k + pw n 1 := by
  obtain ⟨x, hx⟩ := exists_multiset_count_eq (S.nn S.R.o) (by
    by_contra hi
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hi (card (pw n 1) + 1)
    have := (card_le_h S.R.Φ S.R.ne t.val).trans (card_le_card (S.xle t.val fun e => by
      by_cases he : e ∈ t.val
      · exact (nodup_iff_count_le_one.1 t.nodup e).trans (Nat.pos_of_ne_zero (ht he))
      · rw [count_eq_zero.2 he]; exact Nat.zero_le _))
    rw [Finset.card_val] at this; omega)
  have h1 := S.sg x fun e => (hx e).le
  have h2 := S.key S.R.o x hx (by
    refine ev_mem x fun f hf => ?_
    obtain ⟨τ, hτ⟩ := exists_mem_of_ne_zero (S.R.ne f)
    have p : 0 < count τ (S.R.Φ x) := count_pos.2 ((mem_addMonoidHom_multiset_iff _ _ _).2 ⟨f, hf, hτ⟩)
    have q := count_pw_le_one 1 one_ne_zero τ
    have h : ∀ᶠ k in atTop, count τ (S.sig (k + 1)) + count τ (S.R.Φ (S.π (S.ν S.R.o x (k + 1)))) ≤ count τ (S.sig k) := h1.mono fun k h => by
      have := congrArg (count τ) h
      simp only [count_add] at this; omega
    obtain ⟨c, hc⟩ := ev_c (fun k => count τ (S.sig k)) (h.mono fun _ h => by omega)
    filter_upwards [sh (-1) (h.and hc)] with k ⟨h, hc⟩ hf'
    rw [neg_add_cancel_right] at h hc
    have : 0 < count τ (S.R.Φ (S.π (S.ν S.R.o x k))) := count_pos.2 ((mem_addMonoidHom_multiset_iff _ _ _).2 ⟨f, hf', hτ⟩)
    omega)
  refine ⟨x, S.xle x fun e => (hx e).le, h2.mono fun k h => h.2.1, ?_⟩
  filter_upwards [h1, sh 1 h2] with k h1 h2
  rwa [h2.2.2, _root_.map_zero, _root_.map_zero, add_zero] at h1
end Step
end UnramifiedPlaces.BasedRingRigidity.A
