import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.CartanSubalgebras
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.Gal.NonSpan
open ArtinSoluble Module Finset
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n N : ℕ} {k : Type} [Field k] {A : Set (Place p)}

theorem sum_pairs {I : Type} {s t : Finset I} {f a : I → ℕ} {D c : ℕ} (hs : ∑ v ∈ s, f v = D) (ht : ∑ v ∈ t, f v = D) (hD : 0 < D)
    (h : ∀ v ∈ s, ∀ w ∈ t, a v + a w ≤ c) : ∑ v ∈ s, f v * a v + ∑ v ∈ t, f v * a v ≤ D * c := by
  have key {s : Finset I} (hs : ∑ v ∈ s, f v = D) : ∃ v ∈ s, ∑ v ∈ s, f v * a v ≤ D * a v := by
    obtain ⟨v, m, H⟩ := s.exists_max_image a (nonempty_of_sum_ne_zero (hs.trans_ne hD.ne'))
    exact ⟨v, m, by rw [← hs, sum_mul]; exact sum_le_sum fun w m => Nat.mul_le_mul_left _ (H w m)⟩
  obtain ⟨v, mv, _⟩ := key hs
  obtain ⟨w, mw, _⟩ := key ht
  linarith [Nat.mul_le_mul_left D (h v mv w mw)]

theorem sum_wild (F : Fld E) : ∑ v ∈ (wildLev F).primes, v.place.locDeg F.G = 2 * F.d := by
  rw [← sum_fiberwise _ up]; simp only [sum_locDeg]; simp

theorem d_large (h : F.IsBase N A) : 400 * N ^ 4 ≤ F.d ∧ 50 * ((wildLev F).primes.card * N ^ 4) ≤ F.d := by
  have := card_nsmul_le_sum (wildLev F).primes (·.place.locDeg F.G) _ fun v m => h.deg_ge _ (mem_wildLev.1 m)
  rw [sum_wild, smul_eq_mul] at this
  exact ⟨by linarith [h.deg_ge _ E.v_mem, h.deg_le _ E.v_mem], by linarith⟩

theorem sum_finrank_inf_borel_le (h : F.IsBase (n + 1) A) {𝒜 : Submodule k (O n k)} (top : 𝒜 ≠ ⊤) (mul : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x * y ∈ 𝒜)
    (u : F.Prime → (O n k)ˣ) (du : ∀ v i, ent (u v).1 i i = 1)
    (ne : ∀ v w, Wild w → v.place ∈ A → w.place ∉ A → ∀ i l, Out (up w) i l → i.1 + 1 = l.1 ∨ l.1 + 1 = i.1 →
      ent (u v).1 i l ≠ ent (u w).1 i l) :
    25 * ∑ v ∈ (wildLev F).primes, v.place.locDeg F.G * finrank k ↥(𝒜 ⊓ borel₂ (up v) (u v)) + 12 * F.d ≤
      25 * (F.d * (finrank k 𝒜 + n + 1)) := by
  classical
  let a (v) := finrank k ↥(𝒜 ⊓ borel₂ (up v) (u v))
  let H (s : Bool) := ((wildLev F).primes.filter (up · = s)).filter (·.place ∈ A)
  let K (s : Bool) := ((wildLev F).primes.filter (up · = s)).filter (·.place ∉ A)
  have hH (s) : ∑ v ∈ H s, v.place.locDeg F.G = F.degOn (A ∩ E.P) := by
    cases s
    on_goal 1 => rw [← h.half_eq]
    all_goals
      refine (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => ?_).symm
      have := @h.subset v.place
      simp only [H, mem_filter, mem_wildLev, Wild, up, ImagQuad.ConjugatePlaces, Set.mem_inter_iff, Set.mem_diff, decide_eq_true_eq, decide_eq_false_iff_not]
      tauto
  have ge := h.half_ge
  have le := h.half_le
  have pos : 0 < F.d := lt_of_lt_of_le (by positivity) (d_large h).1
  generalize F.degOn (A ∩ E.P) = D at hH ge le
  obtain ⟨D', hd⟩ := Nat.exists_eq_add_of_le (show D ≤ F.d by omega)
  have hK (s) : ∑ v ∈ K s, v.place.locDeg F.G = D' := by
    have : ∑ v ∈ H s, v.place.locDeg F.G + ∑ v ∈ K s, v.place.locDeg F.G = F.d := (sum_filter_add_sum_filter_not ..).trans (sum_locDeg F s)
    have := hH s; omega
  have key (H : Bool → Finset F.Prime) {D} (hH : ∀ s, ∑ v ∈ H s, v.place.locDeg F.G = D) (pos : 0 < D) (hu : ∀ s, ∀ v ∈ H s, up v = s) :
      ∑ s, ∑ v ∈ H s, v.place.locDeg F.G * a v ≤ D * (finrank k 𝒜 + n + 1) ∧
      ((∃ v : Bool → F.Prime, (∀ s, v s ∈ H s) ∧ Full 𝒜 (u ∘ v)) ∨ ∑ s, ∑ v ∈ H s, v.place.locDeg F.G * a v ≤ D * (finrank k 𝒜 + n)) := by
    rw [Fintype.sum_bool]
    refine ⟨?_, or_iff_not_imp_left.2 fun c => ?_⟩ <;> refine sum_pairs (hH _) (hH _) pos fun v mv w mw => ?_ <;>
      dsimp only [a] <;> rw [hu _ v mv, hu _ w mw]
    · exact (finrank_inf_borel_add_le 𝒜 (u ∘ (cond · v w))).1
    · exact (finrank_inf_borel_add_le 𝒜 (u ∘ (cond · v w))).2 fun f => c ⟨_, Bool.forall_bool.2 ⟨mw, mv⟩, f⟩
  obtain ⟨a1, a2⟩ := key H hH (by omega) fun s v m => (mem_filter.1 (mem_filter.1 m).1).2
  obtain ⟨b1, b2⟩ := key K hK (by omega) fun s v m => (mem_filter.1 (mem_filter.1 m).1).2
  have : ∑ v ∈ (wildLev F).primes, v.place.locDeg F.G * a v =
      ∑ s, ∑ v ∈ H s, v.place.locDeg F.G * a v + ∑ s, ∑ v ∈ K s, v.place.locDeg F.G * a v := by
    rw [← sum_add_distrib, ← sum_fiberwise _ up]
    exact sum_congr rfl fun s _ => (sum_filter_add_sum_filter_not ..).symm
  rw [this]
  rw [hd] at ge le ⊢
  rcases a2 with ⟨v, mv, fv⟩ | a2
  swap; · linarith
  rcases b2 with ⟨w, mw, fw⟩ | b2
  swap; · linarith
  simp only [H, K, mem_filter, mem_wildLev] at mv mw
  exact (top (fv.eq_top fw mul (fun _ => du _) (fun _ => du _) fun s i l o =>
    ne _ _ (mw s).1.1 (mv s).2 (mw s).2 i l (by rwa [(mw s).1.2]))).elim

end ArtinAllFields.Gal.NonSpan
