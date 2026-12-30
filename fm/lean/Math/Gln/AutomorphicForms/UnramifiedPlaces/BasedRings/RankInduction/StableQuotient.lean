import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.Defs
set_option autoImplicit false
open Filter Multiset
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.A
section
variable {E β : Type} (X : Multiset E →+ Multiset E)
def it : ℕ → Multiset E →+ Multiset E
  | 0 => .id _
  | j + 1 => X.comp (it j)
theorem it_succ_apply (j : ℕ) (v : Multiset E) : it X (j + 1) v = X (it X j v) := rfl
theorem iterate_add_multiset (i j : ℕ) (v : Multiset E) : it X (i + j) v = it X j (it X i v) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, it_succ_apply, it_succ_apply, ih]
theorem map_iterate_of_invariant {M : Type} [AddCommMonoid M] (F : Multiset E →+ M) (h : ∀ v, F (X v) = F v) (j : ℕ) (v : Multiset E) : F (it X j v) = F v := by
  induction j with
  | zero => rfl
  | succ j ih => rw [it_succ_apply, h, ih]
def IsStableElement (u : E) : Prop := ∀ j, card (it X j {u}) = 1
theorem ev_st (l : Multiset E →+ Multiset β) (hl : ∀ s, l {s} ≠ 0) (hX : ∀ v, l (X v) = l v) (u : E) : ∃ j, ∀ t ∈ it X j {u}, IsStableElement X t := by
  have mo (i : ℕ) (v : Multiset E) : card v ≤ card (it X i v) := card_le_h _ (fun s h => hl s (by rw [← map_iterate_of_invariant X l hX i, h, _root_.map_zero])) v
  have bd (i : ℕ) : card (it X i {u}) ≤ card (l {u}) := by rw [← map_iterate_of_invariant X l hX i]; exact card_le_h l hl _
  have hx : ∃ c, ∃ j, card (l {u}) - card (it X j {u}) = c := ⟨_, 0, rfl⟩
  obtain ⟨j, e⟩ := Nat.find_spec hx
  refine ⟨j, fun t ht i => ?_⟩
  obtain ⟨v, hv⟩ := Multiset.le_iff_exists_add.1 (singleton_le.2 ht)
  have h1 := Nat.find_min' hx ⟨j + i, rfl⟩
  have h2 := bd (j + i)
  have h3 := mo i v
  have h4 := mo i {t}
  rw [← e] at h1
  rw [iterate_add_multiset, hv, _root_.map_add, card_add] at h1 h2
  rw [card_add] at h1
  rw [card_singleton] at h1 h4
  omega
theorem quo (H : E → ℤ) (l : Multiset E →+ Multiset β) (hl : ∀ s, l {s} ≠ 0) (hX : ∀ v, l (X v) = l v) (hH : ∀ s, ∀ u ∈ X {s}, H u = H s + 1) :
    ∃ (F : Type) (π : Multiset E →+ Multiset F) (σ : ℤ → F → E), (∀ v, π (X v) = π v) ∧ (∀ k e, π {σ k e} = {e}) ∧
      (∀ e, ∀ᶠ k in atTop, H (σ k e) = k ∧ X {σ k e} = {σ (k + 1) e}) ∧
      (∀ v h, (∀ u ∈ v, H u = h) → ∀ᶠ j : ℕ in atTop, it X j v = (π v).map (σ (h + j))) ∧
      ∀ (M : Type) [AddCommMonoid M] (G : Multiset E →+ M), (∀ v, G (X v) = G v) → ∀ v, G ((π v).map (σ 0)) = G v := by
  have hn (u : Subtype (IsStableElement X)) : ∃ t : Subtype (IsStableElement X), X {u.1} = {t.1} := by
    obtain ⟨t, ht⟩ := card_eq_one.1 (u.2 1)
    exact ⟨⟨t, fun j => by rw [← ht, ← iterate_add_multiset]; exact u.2 _⟩, ht⟩
  choose nx hn using hn
  have hi (j : ℕ) (u : Subtype (IsStableElement X)) : it X j {u.1} = {(nx^[j] u).1} ∧ H (nx^[j] u).1 = H u.1 + j := by
    induction j with
    | zero => exact ⟨rfl, by simp⟩
    | succ j ih =>
      rw [it_succ_apply, ih.1, Function.iterate_succ_apply', hn, hH (nx^[j] u).1 _ (by rw [hn]; simp), ih.2]
      exact ⟨rfl, by push_cast; ring⟩
  let S : Setoid (Subtype (IsStableElement X)) := ⟨fun a b => ∃ i j, nx^[i] a = nx^[j] b, fun _ => ⟨0, 0, rfl⟩, fun ⟨i, j, h⟩ => ⟨j, i, h.symm⟩,
    fun ⟨i, j, h⟩ ⟨k, m, h'⟩ => ⟨k + i, j + m, by
      rw [Function.iterate_add_apply, h, Function.iterate_add_apply, ← h', ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]⟩⟩
  let p : Multiset E →+ Multiset (Quotient S) := lf fun u => if h : IsStableElement X u then {⟦⟨u, h⟩⟧} else 0
  have hp (u : Subtype (IsStableElement X)) : p {u.1} = {⟦u⟧} := by simp [p, u.2]
  have hq (j : ℕ) (u : Subtype (IsStableElement X)) : p (it X j {u.1}) = {⟦u⟧} := by
    rw [(hi j u).1, hp]; exact congrArg _ (Quotient.sound ⟨0, j, rfl⟩)
  choose J hJ using ev_st X l hl hX
  let π : Multiset E →+ Multiset (Quotient S) := lf fun u => p (it X (J u) {u})
  let σ : ℤ → Quotient S → E := fun k e => (nx^[(k - H e.out.1).toNat] e.out).1
  have A (v : Multiset E) : ∀ᶠ j in atTop, π v = p (it X j v) := by
    filter_upwards [ev_mem v fun u _ => eventually_ge_atTop (J u)] with j hj
    refine ext1 (G := p.comp (it X j)) v fun u hu => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (hj u hu)
    simp only [π, multisetLift_singleton, AddMonoidHom.comp_apply, iterate_add_multiset]
    exact ext1 (G := p.comp (it X i)) _ fun t ht => (hp ⟨t, hJ u t ht⟩).trans (hq i ⟨t, hJ u t ht⟩).symm
  have C (t : Subtype (IsStableElement X)) : ∀ᶠ j : ℕ in atTop, it X j {t.1} = {σ (H t.1 + j) ⟦t⟧} := by
    obtain ⟨m, i, h⟩ : S _ _ := Quotient.mk_out (s := S) t
    filter_upwards [eventually_ge_atTop i] with j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h1 := (hi m (Quotient.out (⟦t⟧ : Quotient S))).2
    rw [h, (hi i t).2] at h1
    rw [(hi _ t).1, Function.iterate_add_apply, ← h, ← Function.iterate_add_apply]
    simp only [σ]
    congr 3
    omega
  have D (v : Multiset E) (h : ℤ) (hv : ∀ u ∈ v, H u = h) : ∀ᶠ j : ℕ in atTop, it X j v = (π v).map (σ (h + j)) := by
    have hu (u : E) : ∀ᶠ j : ℕ in atTop, it X j {u} = (π {u}).map (σ (H u + j)) := by
      have lv (j : ℕ) : ∀ t ∈ it X j {u}, H t = H u + j := by
        induction j with
        | zero => intro t ht; rw [mem_singleton.1 ht]; simp
        | succ j ih =>
          intro t ht
          obtain ⟨s, hs, ht⟩ := (mem_addMonoidHom_multiset_iff X _ _).1 ht
          rw [hH s t ht, ih s hs]; push_cast; ring
      obtain ⟨j0, h0⟩ := eventually_atTop.1 (ev_mem (p := fun t (j : ℕ) => it X j {t} = (p {t}).map (σ (H t + j))) (it X (J u) {u}) fun t ht => by
        rw [hp ⟨t, hJ u t ht⟩]; exact C ⟨t, hJ u t ht⟩)
      filter_upwards [eventually_ge_atTop (J u + j0)] with j hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hj)
      simp only [π, multisetLift_singleton, iterate_add_multiset]
      refine ext1 (G := (mapAddMonoidHom (σ _)).comp p) _ fun t ht => ?_
      rw [h0 i (by omega) t ht, lv _ t ht, add_assoc, ← Nat.cast_add]; rfl
    filter_upwards [ev_mem v fun u _ => hu u] with j hj
    exact ext1 (G := (mapAddMonoidHom (σ _)).comp π) v fun u hu => by rw [hj u hu, hv u hu]; rfl
  refine ⟨Quotient S, π, σ, fun v => ?_, fun k e => ?_, fun e => ?_, D, fun M _ G hG v => ?_⟩
  · obtain ⟨j, h1, h2⟩ := ((A (X v)).and ((tendsto_add_atTop_nat 1).eventually (A v))).exists
    rw [h1, h2, add_comm, iterate_add_multiset]; rfl
  · simp only [π, σ, multisetLift_singleton, hq]
    exact congrArg _ ((Quotient.sound (s := S) (b := e.out) ⟨0, (k - H e.out.1).toNat, rfl⟩).trans e.out_eq)
  · filter_upwards [eventually_ge_atTop (H e.out.1)] with k hk
    simp only [σ]
    rw [(hi _ _).2, hn, ← Function.iterate_succ_apply' nx]
    refine ⟨by omega, ?_⟩
    congr 3
    omega
  · refine ext1 (F := G.comp ((mapAddMonoidHom (σ 0)).comp π)) v fun u _ => ?_
    obtain ⟨j, hj⟩ := (D {u} (H u) (by simp)).exists
    rw [← map_iterate_of_invariant X G hG j, hj]
    refine ext1 (F := G.comp (mapAddMonoidHom (σ 0))) (G := G.comp (mapAddMonoidHom (σ _))) _ fun e _ => ?_
    show G {σ 0 e} = G {σ _ e}
    simp only [σ]
    rw [← (hi _ _).1, ← (hi _ _).1, map_iterate_of_invariant X G hG, map_iterate_of_invariant X G hG]
end
end UnramifiedPlaces.BasedRingRigidity.A
