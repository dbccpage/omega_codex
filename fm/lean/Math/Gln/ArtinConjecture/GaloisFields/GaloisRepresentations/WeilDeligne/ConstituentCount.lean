import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilGroupInducedCharacters
open ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (WD)

theorem tr_one {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : V.tr 1 = n := by
  simp [LocalCorrespondence.WD.tr, map_one, Matrix.trace_one]

theorem hom_eq_count (hA : WDa) {x : LocalCorrespondence.LF} {n k : ℕ} {d : Fin k → ℕ} (V : WD x n) (T : ∀ i, WD x (d i))
    (hT : ∀ i, (T i).Irr) (hV : V.tr = ∑ i, (T i).tr) {l : ℕ} (U : WD x l) (hU : U.Irr) :
    hom V U = (Finset.univ.filter fun i => (T i).tr = U.tr).card := by
  have h4 := (hA x).2.2.2.1 1 k l (fun _ => n) d (fun _ => V) T U (by simpa using hV)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h4
  rw [h4, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((hA x).2.2.1 _ _ (T i) U).2 (hT i) hU

theorem sum_fib {x : LocalCorrespondence.LF} {k : ℕ} {d : Fin k → ℕ} (T : ∀ i, WD x (d i)) (s : Finset (Fin k))
    (S : Finset (x.W → ℂ)) (hs : ∀ i ∈ s, (T i).tr ∈ S) :
    ∑ i ∈ s, (T i).tr 1 = ∑ t ∈ S, ((s.filter fun i => (T i).tr = t).card : ℂ) * t 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to hs]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const, nsmul_eq_mul]

theorem count (hA : WDa) {x : LocalCorrespondence.LF} {n : ℕ} (V V' : WD x n)
    (h : ∀ (l : ℕ) (T : WD x l), T.Irr → hom V T ≠ 0 → hom V' T = hom V T) : V.tr = V'.tr := by
  obtain ⟨k, d, T, hT, hV⟩ := (hA x).2.1 n V
  obtain ⟨k', d', T', hT', hV'⟩ := (hA x).2.1 n V'
  have hc := fun {l : ℕ} (U : WD x l) (hU : U.Irr) => hom_eq_count hA V T (fun i => (hT i).1) hV U hU
  have hc' := fun {l : ℕ} (U : WD x l) (hU : U.Irr) => hom_eq_count hA V' T' (fun i => (hT' i).1) hV' U hU
  have hcnt : ∀ j, (Finset.univ.filter fun i => (T' i).tr = (T j).tr).card =
      (Finset.univ.filter fun i => (T i).tr = (T j).tr).card := by
    intro j
    have hj : hom V (T j) ≠ 0 := by
      rw [hc _ (hT j).1]
      exact Finset.card_ne_zero.2 ⟨j, by simp⟩
    rw [← hc _ (hT j).1, ← hc' _ (hT j).1]
    exact h _ _ (hT j).1 hj
  set S := Finset.univ.image fun j => (T j).tr with hSdef
  have hP : ∀ i, ∃ j, (T j).tr = (T' i).tr := by
    by_contra hne
    push_neg at hne
    have e1 : ∑ j, (T j).tr 1 = n := by rw [← Finset.sum_apply, ← hV, tr_one]
    have e2 : ∑ i, (T' i).tr 1 = n := by rw [← Finset.sum_apply, ← hV', tr_one]
    set s := Finset.univ.filter fun i => (T' i).tr ∈ S
    have hs : ∀ i ∈ s, (T' i).tr ∈ S := fun i hi => (Finset.mem_filter.1 hi).2
    have e3 := sum_fib T' s S hs
    have e4 := sum_fib T Finset.univ S (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have e5 : ∑ i ∈ s, (T' i).tr 1 = ∑ j, (T j).tr 1 := by
      rw [e3, e4]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      rw [← hcnt j, Finset.filter_filter]
      congr 3
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      constructor
      · rintro ⟨-, h2⟩; exact h2
      · intro h2; exact ⟨h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j), h2⟩
    have e6 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => (T' i).tr ∈ S) fun i => (T' i).tr 1
    rw [e2, show (∑ i ∈ Finset.univ.filter fun i => (T' i).tr ∈ S, (T' i).tr 1) = ∑ i ∈ s, (T' i).tr 1 from rfl, e5, e1]
      at e6
    have e7 : ((∑ i ∈ Finset.univ.filter fun i => (T' i).tr ∉ S, d' i : ℕ) : ℂ) = 0 := by
      push_cast
      rw [← Finset.sum_congr rfl fun i _ => tr_one (T' i)]
      linear_combination e6
    rw [Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at e7
    obtain ⟨i, hi⟩ := hne
    have hiS : (T' i).tr ∉ S := by
      simp only [hSdef, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hi
    exact absurd (e7 i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hiS⟩)) (hT' i).1.1.ne'
  refine (hA x).2.2.2.2 n n V V' fun l U hU => ?_
  by_cases h0 : hom V U = 0
  · rw [h0, hc' U hU]
    rw [hc U hU] at h0
    refine (Finset.card_eq_zero.2 ?_).symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    obtain ⟨j, hj⟩ := hP i
    exact h0 (Finset.mem_univ j) (hj.trans hi)
  · exact (h l U hU h0).symm

end ArtinGaloisProofs.WeilGroupInducedCharacters
