import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open scoped Classical
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k}
def PointsInClosedDisc (O : ValuationSubring K) (B : Finset K) (c ρ : K) : Finset K := B.filter fun x => O.valuation (x - c) ≤ O.valuation ρ
def IsSpannedClosedDisc (O : ValuationSubring K) (B S : Finset K) (d : K × K) : Prop :=
  d.2 ≠ 0 ∧ d.1 ∈ B ∧ S = PointsInClosedDisc O B d.1 d.2 ∧ ((∃ b ∈ B, O.valuation (b - d.1) = O.valuation d.2) ∨ ∀ b ∈ B, b = d.1)
variable {B : Finset K}
theorem mem_pointsInClosedDisc_iff {c ρ x : K} : x ∈ PointsInClosedDisc O B c ρ ↔ x ∈ B ∧ O.valuation (x - c) ≤ O.valuation ρ := Finset.mem_filter
theorem valuation_sub_le_of_le_of_le {a b c : K} {g : O.ValueGroup} (h1 : O.valuation (a - b) ≤ g) (h2 : O.valuation (c - b) ≤ g) : O.valuation (a - c) ≤ g := by
  rw [show a - c = (a - b) - (c - b) by ring]; exact O.valuation.map_sub_le h1 h2
theorem valuation_sub_lt_of_lt_of_lt {a b c : K} {g : O.ValueGroup} (h1 : O.valuation (a - b) < g) (h2 : O.valuation (c - b) < g) : O.valuation (a - c) < g := by
  rw [show a - c = (a - b) - (c - b) by ring]; exact (O.valuation.map_sub _ _).trans_lt (max_lt h1 h2)
theorem pointsInClosedDisc_subset_of_mem {c ρ c' ρ' x : K} (h : x ∈ PointsInClosedDisc O B c ρ) (h' : x ∈ PointsInClosedDisc O B c' ρ') (hr : O.valuation ρ ≤ O.valuation ρ') : PointsInClosedDisc O B c ρ ⊆ PointsInClosedDisc O B c' ρ' := fun y hy => by
  rw [mem_pointsInClosedDisc_iff] at *
  refine ⟨hy.1, valuation_sub_le_of_le_of_le (b := x) (valuation_sub_le_of_le_of_le (hy.2.trans hr) (h.2.trans hr)) ?_⟩
  rw [Valuation.map_sub_swap]; exact h'.2
theorem isSpannedClosedDisc_pair {a b : K} (ha : a ∈ B) (hb : b ∈ B) (hab : b ≠ a) : IsSpannedClosedDisc O B (PointsInClosedDisc O B a (b - a)) (a, b - a) :=
  ⟨sub_ne_zero.2 hab, ha, rfl, .inl ⟨b, hb, rfl⟩⟩
theorem exists_isSpannedClosedDisc_self (hB : B.Nonempty) : ∃ d, IsSpannedClosedDisc O B B d := by
  obtain ⟨c, hc⟩ := hB
  obtain ⟨b, hb, hm⟩ := B.exists_max_image (fun x => O.valuation (x - c)) ⟨c, hc⟩
  by_cases e : b = c
  · have : ∀ x ∈ B, x = c := fun x hx => by simpa [e, sub_eq_zero] using hm x hx
    exact ⟨(c, 1), one_ne_zero, hc, (Finset.filter_true_of_mem fun x hx => by simp [this x hx]).symm, .inr this⟩
  · exact ⟨(c, b - c), sub_ne_zero.2 e, hc, (Finset.filter_true_of_mem hm).symm, .inl ⟨b, hb, rfl⟩⟩
theorem pointsInClosedDisc_ssubset_of_lt {S : Finset K} {d : K × K} (h : IsSpannedClosedDisc O B S d) {a b : K} (ha : a ∈ S) (hb : b ∈ B) (hab : b ≠ a) (hv : O.valuation (b - a) < O.valuation d.2) :
    PointsInClosedDisc O B a (b - a) ⊂ S := by
  obtain ⟨-, h1, rfl, h2⟩ := h
  have haB := (mem_pointsInClosedDisc_iff.1 ha).1
  refine ⟨pointsInClosedDisc_subset_of_mem (x := a) (mem_pointsInClosedDisc_iff.2 ⟨haB, by simp⟩) ha hv.le, fun hs => ?_⟩
  rcases h2 with ⟨x, hx, e⟩ | h2
  · have e1 := (mem_pointsInClosedDisc_iff.1 (hs (mem_pointsInClosedDisc_iff.2 ⟨hx, e.le⟩))).2
    have e2 := (mem_pointsInClosedDisc_iff.1 (hs (mem_pointsInClosedDisc_iff.2 ⟨h1, by simp⟩))).2
    exact absurd (e ▸ valuation_sub_le_of_le_of_le e1 e2) (not_le.2 hv)
  · exact hab ((h2 b hb).trans (h2 a haB).symm)
theorem div_mem_valuationSubring_iff_le {x ρ : K} (hρ : ρ ≠ 0) : x / ρ ∈ O ↔ O.valuation x ≤ O.valuation ρ := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hρ)]
theorem valuation_div_lt_one_iff_lt {x ρ : K} (hρ : ρ ≠ 0) : O.valuation (x / ρ) < 1 ↔ O.valuation x < O.valuation ρ := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 hρ)]
theorem cl_some_eq_none_iff {c ρ x : K} (hρ : ρ ≠ 0) : cl O π c ρ (some x) = none ↔ ¬ O.valuation (x - c) ≤ O.valuation ρ := by
  simp [cl, div_mem_valuationSubring_iff_le hρ]
theorem cl_some_eq_some_iff {c ρ x : K} {ξ : k} : cl O π c ρ (some x) = some ξ ↔ (x - c) / ρ ∈ O ∧ π ((x - c) / ρ) = ξ := by
  simp [cl]
theorem residue_discCoordinate_eq_iff_valuation_lt (h : IsResidueMap₂ O π) {c ρ x y : K} (hρ : ρ ≠ 0) (hx : (x - c) / ρ ∈ O) (hy : (y - c) / ρ ∈ O) :
    π ((x - c) / ρ) = π ((y - c) / ρ) ↔ O.valuation (x - y) < O.valuation ρ := by
  rw [h.eq_iff hx hy, ← sub_div, sub_sub_sub_cancel_right, valuation_div_lt_one_iff_lt hρ]
end
theorem tre_holds : DiscTreeStatement := by
  intro K _ _ _ k _ _ _ O π h B hB
  let I : Type := {S : Finset K // ∃ d, IsSpannedClosedDisc O B S d}
  have hsub : ∀ S : I, S.1 ⊆ B := fun S => by
    obtain ⟨d, -, -, e, -⟩ := S.2
    rw [e]; exact Finset.filter_subset _ _
  have hf : Finite I := Finite.of_injective (fun S : I => (⟨S.1, Finset.mem_powerset.2 (hsub S)⟩ : B.powerset)) fun S S' e => Subtype.ext (congrArg Subtype.val e :)
  let _ : Fintype I := Fintype.ofFinite I
  let o : I := ⟨B, exists_isSpannedClosedDisc_self hB⟩
  choose d hd using fun S : I => S.2
  have hm : ∀ (S : I) x, x ∈ S.1 ↔ x ∈ B ∧ O.valuation (x - (d S).1) ≤ O.valuation (d S).2 := fun S x => by rw [← mem_pointsInClosedDisc_iff, ← (hd S).2.2.1]
  have hc : ∀ S : I, (d S).1 ∈ S.1 := fun S => (hm S _).2 ⟨(hd S).2.1, by simp⟩
  have hn : ∀ (S S' : I) x, x ∈ S.1 → x ∈ S'.1 → O.valuation (d S).2 ≤ O.valuation (d S').2 → S.1 ⊆ S'.1 := fun S S' x h1 h2 h3 => by
    rw [(hd S).2.2.1] at h1 ⊢
    rw [(hd S').2.2.1] at h2 ⊢
    exact pointsInClosedDisc_subset_of_mem h1 h2 h3
  have hp : ∀ S : I, ∃ P : I, S ≠ o → S.1 ⊂ P.1 ∧ ∀ Q : I, S.1 ⊂ Q.1 → P.1.card ≤ Q.1.card := fun S => by
    by_cases e : S = o
    · exact ⟨S, fun n => absurd e n⟩
    · obtain ⟨P, h1, h2⟩ := (Finset.univ.filter fun Q : I => S.1 ⊂ Q.1).exists_min_image (fun Q => Q.1.card)
        ⟨o, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsub S).ssubset_of_ne fun e' => e (Subtype.ext e')⟩⟩
      exact ⟨P, fun _ => ⟨(Finset.mem_filter.1 h1).2, fun Q hQ => h2 Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)⟩⟩
  choose pa hp using hp
  have hr : ∀ S ≠ o, O.valuation (d S).2 < O.valuation (d (pa S)).2 := fun S hS =>
    not_le.1 fun e => (hp S hS).1.2 (hn _ _ _ ((hp S hS).1.1 (hc S)) (hc S) e)
  have hu : ∀ S ≠ o, ((d S).1 - (d (pa S)).1) / (d (pa S)).2 ∈ O := fun S hS => (div_mem_valuationSubring_iff_le (hd _).1).2 ((hm _ _).1 ((hp S hS).1.1 (hc S))).2
  have hL : ∀ S ≠ o, ∀ b ∈ B, O.valuation (b - (d S).1) < O.valuation (d (pa S)).2 → b ∈ S.1 := fun S hS b hb hv => by
    by_contra n
    have e : b ≠ (d S).1 := fun e => n (e ▸ hc S)
    have h1 := pointsInClosedDisc_ssubset_of_lt (hd (pa S)) ((hp S hS).1.1 (hc S)) hb e hv
    have h0 : O.valuation (d S).2 ≤ O.valuation (b - (d S).1) := (not_le.1 fun e => n ((hm S b).2 ⟨hb, e⟩)).le
    have h2 := (hp S hS).2 ⟨_, _, isSpannedClosedDisc_pair (hd S).2.1 hb e⟩ ⟨fun x hx => mem_pointsInClosedDisc_iff.2 ⟨((hm S x).1 hx).1, ((hm S x).1 hx).2.trans h0⟩, fun hs => n (hs (mem_pointsInClosedDisc_iff.2 ⟨hb, le_rfl⟩))⟩
    exact absurd (Finset.card_lt_card h1) (not_lt.2 h2)
  have ho : ∀ b ∈ B, cl O π (d o).1 (d o).2 (some b) ≠ none := fun b hb e => (cl_some_eq_none_iff (hd o).1).1 e ((hm o b).1 hb).2
  refine ⟨{ I := I, c := fun S => (d S).1, ρ := fun S => (d S).2, o := o, pa := pa }, fun S => ⟨(hd S).1, (hd S).2.1⟩,
    fun S hS => ⟨(valuation_div_lt_one_iff_lt (hd _).1).2 (hr S hS), hu S hS⟩, ?_, ?_, ?_⟩
  · have key : ∀ j ≠ o, ∀ l ≠ o, pa j = pa l → π (((d j).1 - (d (pa j)).1) / (d (pa j)).2) = π (((d l).1 - (d (pa l)).1) / (d (pa l)).2) → l.1 ⊆ j.1 := by
      intro j hj l hl e1 e2 b hb
      have u1 := hu l hl
      have u2 := hr l hl
      rw [← e1] at e2 u1 u2
      exact hL j hj b (hsub l hb) (valuation_sub_lt_of_lt_of_lt (((hm l b).1 hb).2.trans_lt u2) ((residue_discCoordinate_eq_iff_valuation_lt h (hd _).1 (hu j hj) u1).1 e2))
    intro (j : I) (l : I) e
    by_cases hj : j = o <;> by_cases hl : l = o
    · exact hj.trans hl.symm
    · simp [rd, hj, hl] at e
    · simp [rd, hj, hl] at e
    · simp only [rd, hj, hl, if_false, Option.some.injEq, Prod.mk.injEq] at e
      exact Subtype.ext ((key l hl j hj e.1.symm e.2.symm).antisymm (key j hj l hl e.1 e.2))
  · intro b hb (j : I) e
    by_cases hj : j = o
    · simp only [rd, hj, if_true, In] at e
      exact ho b hb e
    · simp only [rd, hj, if_false, In] at e
      obtain ⟨e1, e2⟩ := cl_some_eq_some_iff.1 e.1
      exact (cl_some_eq_none_iff (hd j).1).1 (e.2 j hj rfl) ((hm j b).1 (hL j hj b hb ((residue_discCoordinate_eq_iff_valuation_lt h (hd _).1 e1 (hu j hj)).1 e2))).2
  · rintro (_ | ⟨(P : I), ξ⟩) b hb b' hb' e e'
    · exact absurd e (ho b hb)
    · by_contra n
      obtain ⟨e1, e2⟩ := cl_some_eq_some_iff.1 e.1
      obtain ⟨e3, e4⟩ := cl_some_eq_some_iff.1 e'.1
      have hbP : b ∈ P.1 := (hm P b).2 ⟨hb, (div_mem_valuationSubring_iff_le (hd P).1).1 e1⟩
      have h1 := pointsInClosedDisc_ssubset_of_lt (hd P) hbP hb' (Ne.symm n) ((residue_discCoordinate_eq_iff_valuation_lt h (hd P).1 e3 e1).1 (e4.trans e2.symm))
      obtain ⟨S, h2, h3⟩ := (Finset.univ.filter fun Q : I => b ∈ Q.1 ∧ Q.1 ⊂ P.1).exists_max_image (fun Q => Q.1.card)
        ⟨⟨_, _, isSpannedClosedDisc_pair hb hb' (Ne.symm n)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_pointsInClosedDisc_iff.2 ⟨hb, by simp⟩, h1⟩⟩
      obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 h2
      have hS : S ≠ o := fun e => h5.2 (e ▸ hsub P)
      have hb2 := (hp S hS).1.1 h4
      have h6 : pa S = P := by
        apply Subtype.ext
        rcases le_total (O.valuation (d (pa S)).2) (O.valuation (d P).2) with t | t
        · by_contra n2
          exact absurd (Finset.card_lt_card (hp S hS).1) (not_lt.2 (h3 _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb2, (hn _ _ b hb2 hbP t).ssubset_of_ne n2⟩)))
        · exact (Finset.eq_of_subset_of_card_le (hn _ _ b hbP hb2 t) ((hp S hS).2 P h5)).symm
      exact (cl_some_eq_none_iff (hd S).1).1 (e.2 S hS h6) ((hm S b).1 h4).2
end ProPGrothendieck.NodalCurveReduction
