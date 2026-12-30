import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.LocalRingUnits

namespace AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section

section
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]

variable [IsLocalRing R] [Fintype ι]

theorem exists_symplectic_family_of_card_le (N : ℕ) : ∀ (T : Finset ι) (W : ι → ι → R), T.card ≤ N → (∀ i, W i i = 0) →
    (∀ i j, W j i = -W i j) → (∀ i j, i ∉ T → W i j = 0) →
    mk_Off (R := R) (T : Set ι) ≤ Submodule.span R (Set.range W) →
    ∃ (g : ℕ) (a b : Fin g → ι → R), T.card = 2 * g ∧
      (∀ i j, W i j = ∑ l : Fin g, (a l i * b l j - a l j * b l i)) ∧
      Submodule.span R (Set.range a ∪ Set.range b) = mk_Off (T : Set ι) := by
  induction N with
  | zero =>
    intro T W hT _ _ hr _
    obtain rfl : T = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hT)
    exact exists_symplectic_family_empty W hr
  | succ N ih =>
    intro T W hT h0 ha hr hs
    rcases T.eq_empty_or_nonempty with hT0 | ⟨i, hi⟩
    · subst hT0; exact exists_symplectic_family_empty W hr
    have hv : (Pi.single i 1 : ι → R) ∈ Submodule.span R (Set.range W) := by
      apply hs
      refine mk_mem_Off.2 fun l hl => ?_
      have : l ≠ i := fun h => hl (h ▸ hi)
      simp [this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hv
    have h1 : ∑ k, c k * W k i = 1 := by
      have := congrFun hc i
      simpa [Finset.sum_apply] using this
    obtain ⟨k, -, hk⟩ := mk_unit_sum (s := Finset.univ) (f := fun k => c k * W k i) (by rw [h1]; exact isUnit_one)
    have hu : IsUnit (W k i) := isUnit_of_mul_isUnit_right hk
    have hkT : k ∈ T := by
      by_contra h
      rw [hr k i h] at hu
      exact not_isUnit_zero hu
    have hki : k ≠ i := by
      rintro rfl
      rw [h0] at hu
      exact not_isUnit_zero hu
    obtain ⟨w, hw⟩ : ∃ w, w * W k i = 1 := ⟨_, hu.val_inv_mul⟩
    obtain ⟨W', hW'd⟩ : ∃ W' : ι → ι → R, ∀ l m, W' l m = W l m - w * (W k l * W i m - W i l * W k m) :=
      ⟨_, fun _ _ => rfl⟩
    set T' := (T.erase k).erase i with hT'
    have hiT : i ∈ T.erase k := Finset.mem_erase.2 ⟨hki.symm, hi⟩
    have hc1 := Finset.card_erase_add_one hkT
    have hc2 : T'.card + 1 = (T.erase k).card := Finset.card_erase_add_one hiT
    have hnot : ∀ l, l ∉ T' → l = i ∨ l = k ∨ l ∉ T := by
      intro l hl
      by_cases h1 : l = i
      · exact Or.inl h1
      by_cases h2 : l = k
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr fun h => hl (Finset.mem_erase.2 ⟨h1, Finset.mem_erase.2 ⟨h2, h⟩⟩))
    have hsub : ∀ l, l ∉ T → l ∉ T' := fun l hl h => hl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have h0' : ∀ l, W' l l = 0 := by
      intro l; rw [hW'd, h0]; ring
    have ha' : ∀ l m, W' m l = -W' l m := by
      intro l m; rw [hW'd, hW'd, ha l m]; ring
    have hr' : ∀ l m, l ∉ T' → W' l m = 0 := by
      intro l m hl
      rw [hW'd]
      rcases hnot l hl with h | h | hl
      · rw [h, h0 i]; linear_combination (-W i m) * hw
      · rw [h, h0 k, ha k i]; linear_combination (-W k m) * hw
      · rw [hr l m hl, ha l k, hr l k hl, ha l i, hr l i hl]; ring
    have hrowO : ∀ l, W' l ∈ mk_Off (R := R) (T' : Set ι) :=
      fun l => mk_mem_Off.2 fun m hm => by rw [ha' m l, hr' m l hm, neg_zero]
    have hspO : Submodule.span R (Set.range W') ≤ mk_Off (T' : Set ι) :=
      Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hrowO l)
    have hrow : ∀ l, W l = (w * W k l) • W i - (W i l) • (w • W k) + W' l := by
      intro l; funext m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hW'd]; ring
    have hrowk : ∀ l, W k l = 0 ∨ l ∈ T := by
      intro l
      by_cases h : l ∈ T
      · exact Or.inr h
      · exact Or.inl (by rw [ha l k, hr l k h, neg_zero])
    have hs' : mk_Off (R := R) (T' : Set ι) ≤ Submodule.span R (Set.range W') := by
      intro v hv
      have hvT : v ∈ mk_Off (R := R) (T : Set ι) := mk_mem_Off.2 fun l hl => mk_mem_Off.1 hv l (hsub l hl)
      have h2 : Submodule.span R (Set.range W) ≤
          Submodule.span R (insert (w • W k) (insert (W i) (Set.range W'))) := by
        apply Submodule.span_le.2
        rintro _ ⟨l, rfl⟩
        rw [hrow l]
        refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)) ?_
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨l, rfl⟩))
      obtain ⟨α, z, hz, hvz⟩ := Submodule.mem_span_insert.1 (h2 (hs hvT))
      obtain ⟨β, w0, hw0, hzw⟩ := Submodule.mem_span_insert.1 hz
      have hw0O := mk_mem_Off.1 (hspO hw0)
      have hkT' : k ∉ T' := fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
      have hiT' : i ∉ T' := fun h => (Finset.mem_erase.1 h).1 rfl
      have E1 : v k = α * (w * W k k) + (β * W i k + w0 k) := by
        rw [hvz, hzw]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have E2 : v i = α * (w * W k i) + (β * W i i + w0 i) := by
        rw [hvz, hzw]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mk_mem_Off.1 hv k hkT', h0 k, ha k i, hw0O k hkT'] at E1
      rw [mk_mem_Off.1 hv i hiT', h0 i, hw0O i hiT'] at E2
      have hβ : β = 0 := by linear_combination w * E1 - β * hw
      have hα : α = 0 := by linear_combination (-1) * E2 - α * hw
      rw [hvz, hzw, hα, hβ, zero_smul, zero_smul, zero_add, zero_add]
      exact hw0
    have hT'N : T'.card ≤ N := by omega
    obtain ⟨g, a, b, hcard, hW', hspan⟩ := ih T' W' hT'N h0' ha' hr' hs'
    refine ⟨g + 1, (Fin.cons (w • W k) a : Fin (g + 1) → ι → R), (Fin.cons (W i) b : Fin (g + 1) → ι → R),
      by omega, ?_, ?_⟩
    · intro l m
      have := hW' l m
      rw [hW'd] at this
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    · rw [Fin.range_cons, Fin.range_cons]
      apply le_antisymm
      · apply Submodule.span_le.2
        have hOT : mk_Off (R := R) (T' : Set ι) ≤ mk_Off (T : Set ι) :=
          fun v hv => mk_mem_Off.2 fun l hl => mk_mem_Off.1 hv l (hsub l hl)
        have hk0 : ∀ l, l ∉ (T : Set ι) → W k l = 0 := fun l hl => by rw [ha l k, hr l k hl, neg_zero]
        have hi0 : ∀ l, l ∉ (T : Set ι) → W i l = 0 := fun l hl => by rw [ha l i, hr l i hl, neg_zero]
        rintro _ ((rfl | ⟨j, rfl⟩) | (rfl | ⟨j, rfl⟩))
        · exact mk_mem_Off.2 fun l hl => by simp [hk0 l hl]
        · rw [← hspan] at hOT; exact hOT (Submodule.subset_span (Or.inl ⟨j, rfl⟩))
        · exact mk_mem_Off.2 fun l hl => hi0 l hl
        · rw [← hspan] at hOT; exact hOT (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      · refine le_trans hs (Submodule.span_le.2 ?_)
        rintro _ ⟨l, rfl⟩
        rw [hrow l]
        refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)) ?_
        · exact Submodule.subset_span (Or.inr (Set.mem_insert _ _))
        · exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
        · have h3 : Submodule.span R (Set.range a ∪ Set.range b) ≤
              Submodule.span R (insert (w • W k) (Set.range a) ∪ insert (W i) (Set.range b)) :=
            Submodule.span_mono (Set.union_subset_union (Set.subset_insert _ _) (Set.subset_insert _ _))
          exact h3 (hspan ▸ hrowO l)

end

theorem mk_symp : AlternatingMatrixSymplecticBasis := by
  intro R _ _ d W h0 ha hdet
  have hsp : mk_Off (R := R) ((Finset.univ : Finset (Fin d)) : Set (Fin d)) ≤
      Submodule.span R (Set.range (fun i j => W i j)) := by
    intro v _
    have h1 : Matrix.vecMul (Matrix.vecMul v W⁻¹) W = v := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul W hdet, Matrix.vecMul_one]
    refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨Matrix.vecMul v W⁻¹, ?_⟩
    conv_rhs => rw [← h1]
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨g, a, b, hc, hW, hs⟩ := exists_symplectic_family_of_card_le (R := R) (ι := Fin d) d Finset.univ (fun i j => W i j)
    (by simp) h0 ha (by simp) hsp
  refine ⟨g, a, b, by simpa using hc, hW, ?_⟩
  rw [hs, eq_top_iff]
  intro v _
  exact mk_mem_Off.2 fun l hl => absurd (Set.mem_univ l) (by simp at hl)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
