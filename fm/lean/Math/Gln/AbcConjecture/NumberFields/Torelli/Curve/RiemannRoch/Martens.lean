import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Set

namespace MartensTheorem

variable {X X' A : Type} [AddCommGroup A]

private lemma mem_sums_neg {φ : X → A} {r : ℕ} {x : A} :
    x ∈ sums (fun P => -φ P) r ↔ -x ∈ sums φ r := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, by rw [Multiset.sum_map_neg, neg_neg]⟩
  · rintro ⟨T, hT, hs⟩
    exact ⟨T, hT, by rw [Multiset.sum_map_neg, hs, neg_neg]⟩

private lemma mem_sums_one {φ : X → A} {x : A} : x ∈ sums φ 1 ↔ x ∈ range φ := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨P, rfl⟩ := Multiset.card_eq_one.mp hT
    exact ⟨P, by simp⟩
  · rintro ⟨P, rfl⟩
    exact ⟨{P}, by simp, by simp⟩

variable [UptoDescent]

private lemma exists_neg_translate {g : ℕ} (M : Sys X A (g + 1)) (M' : Sys X' A (g + 1)) {c : A}
    (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g) :
    ∃ N : Sys X A (g + 1), N.φ = (fun P => -M.φ P) ∧
      ∀ y, y ∈ sums M'.φ g ↔ y - (c + M.k) ∈ sums N.φ g := by
  obtain ⟨N, hN⟩ := M.exists_neg
  refine ⟨N, hN, fun y => ?_⟩
  rw [h, M.symm, hN, mem_sums_neg, show -(y - (c + M.k)) = M.k - (y - c) by abel]

private lemma range_eq_of_subset {g : ℕ} (hg : 1 ≤ g) (M : Sys X A (g + 1))
    (M' : Sys X' A (g + 1)) {c b : A} (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g)
    (hb : ∀ Q, M'.φ Q - b ∈ range M.φ) :
    range M'.φ = (· + b) '' range M.φ := by
  have := M'.unc
  choose ψ hψ using hb
  have hψi : Function.Injective ψ := by
    intro Q₁ Q₂ hQ
    apply M'.inj
    have h1 := hψ Q₁
    rw [hQ, hψ Q₂] at h1
    exact sub_left_injective h1.symm
  apply Subset.antisymm
  · rintro _ ⟨Q, rfl⟩
    exact ⟨M.φ (ψ Q), mem_range_self _, by show M.φ (ψ Q) + b = _; rw [hψ]; abel⟩
  · rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
    show M.φ P + b ∈ range M'.φ
    rw [← mem_sums_one, M'.mem_iff (r := 1) (m := g - 1) (by omega)]
    rintro _ ⟨T, hT, rfl⟩
    rw [h]
    have hall : ∀ P, ((T.map M'.φ).sum + b - c) + M.φ P ∈ sums M.φ g := by
      rcases M.finite_or_all ((T.map M'.φ).sum + b - c) with hf | hf
      · refine absurd (hf.subset ?_) (infinite_range_of_injective hψi)
        rintro _ ⟨Q, rfl⟩
        have hQ : ((Q ::ₘ T).map M'.φ).sum ∈ sums M'.φ g :=
          ⟨Q ::ₘ T, by rw [Multiset.card_cons, hT]; omega, rfl⟩
        rw [h, Multiset.map_cons, Multiset.sum_cons] at hQ
        show _ ∈ sums M.φ g
        rw [hψ, show (T.map M'.φ).sum + b - c + (M'.φ Q - b) = M'.φ Q + (T.map M'.φ).sum - c by
          abel]
        exact hQ
      · exact hf
    rw [show M.φ P + b + (T.map M'.φ).sum - c = (T.map M'.φ).sum + b - c + M.φ P by abel]
    exact hall P

private lemma exists_translate_one {g : ℕ} (hg : 1 ≤ g) (M : Sys X A (g + 1))
    (M' : Sys X' A (g + 1)) {c : A} (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g) :
    ∃ b, (∀ Q, M'.φ Q - b ∈ sums M.φ 1) ∨ ∀ Q, b - M'.φ Q ∈ sums M.φ 1 := by
  obtain ⟨N, hN, hNc⟩ := exists_neg_translate M M' h
  have key : ∀ d, d + 1 ≤ g → ∃ b, (∀ Q, M'.φ Q - b ∈ sums M.φ (g - d)) ∨
      ∀ Q, b - M'.φ Q ∈ sums M.φ (g - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      have := M'.unc
      obtain ⟨Q₀⟩ := (inferInstance : Nonempty X')
      refine ⟨c - (Multiset.replicate (g - 1) (M'.φ Q₀)).sum, Or.inl fun Q => ?_⟩
      have hQ : ((Q ::ₘ Multiset.replicate (g - 1) Q₀).map M'.φ).sum ∈ sums M'.φ g :=
        ⟨_, by rw [Multiset.card_cons, Multiset.card_replicate]; omega, rfl⟩
      rw [h, Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate] at hQ
      rw [Nat.sub_zero, show M'.φ Q - (c - (Multiset.replicate (g - 1) (M'.φ Q₀)).sum) =
        M'.φ Q + (Multiset.replicate (g - 1) (M'.φ Q₀)).sum - c by abel]
      exact hQ
    | succ d ih =>
      intro hd
      obtain ⟨b, hb | hb⟩ := ih (by omega)
      · exact M.descent M' h (r := g - (d + 1)) (by omega) (by omega) (a := b) fun Q => by
          rw [show g - (d + 1) + 1 = g - d by omega]
          exact hb Q
      · obtain ⟨b', hb'⟩ := N.descent M' hNc (r := g - (d + 1)) (by omega) (by omega) (a := b)
          fun Q => by
            rw [show g - (d + 1) + 1 = g - d by omega, hN, mem_sums_neg, neg_sub]
            exact hb Q
        refine ⟨b', ?_⟩
        rw [hN] at hb'
        simp only [mem_sums_neg, neg_sub] at hb'
        exact hb'.symm
  have h1 := key (g - 1) (by omega)
  rwa [show g - (g - 1) = 1 by omega] at h1

end MartensTheorem

open MartensTheorem in
theorem martensLemmas_holds : MartensLemmasOf := by
  intro _
  refine ⟨fun {X X' A} _ {g} M M' c h => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have s1 : sums M.φ 1 = univ := M.sums_top
    have s2 : sums M'.φ 1 = univ := M'.sums_top
    have e1 : range M.φ = univ := eq_univ_of_forall fun x => mem_sums_one.mp (s1 ▸ mem_univ x)
    have e2 : range M'.φ = univ := eq_univ_of_forall fun x => mem_sums_one.mp (s2 ▸ mem_univ x)
    exact ⟨0, Or.inl (by simp [e1, e2])⟩
  · obtain ⟨b, hb | hb⟩ := exists_translate_one hg M M' h
    · exact ⟨b, Or.inl (range_eq_of_subset hg M M' h fun Q => mem_sums_one.mp (hb Q))⟩
    · obtain ⟨N, hN, hNc⟩ := exists_neg_translate M M' h
      refine ⟨b, Or.inr ?_⟩
      have hr := range_eq_of_subset hg N M' hNc (b := b) fun Q => by
        rw [← mem_sums_one, hN, mem_sums_neg, neg_sub]
        exact hb Q
      rw [hr, hN, ← range_comp, ← range_comp]
      congr 1
      funext P
      simp only [Function.comp_apply]
      abel

end AbcNumberFields.Torelli
