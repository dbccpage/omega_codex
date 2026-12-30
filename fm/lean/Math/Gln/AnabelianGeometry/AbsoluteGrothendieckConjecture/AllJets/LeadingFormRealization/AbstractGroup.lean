import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LeadingFormRealization.FoxRelatorSum

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
open AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {G K : Type} [Group G] [Field K] [CharZero K] {g : ℕ} {b : Fin g × Bool → G} {P : Fin g → G}
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] {N : Subgroup G}

omit [IsTopologicalGroup G] [T2Space K] in
theorem exists_lower_degree_foxRelatorSum_eq (hP : ∀ i : Fin g, i.val = 0 → P i = 1)
    (hex : ∀ i : Fin g, ∃ x : G → K, continuousRightInvariant N x ∧ (∀ u v, x (u * v) = x u + x v) ∧ x (b (i, false)) = 1)
    {m : Fin g × Bool → G → K} {k : ℕ} (hk : k ≤ 2) (he : continuousRightInvariant N (foxRelatorSum b P m)) (H : iteratedDifferenceDegreeLT k (foxRelatorSum b P m)) :
    ∃ m' : Fin g × Bool → G → K, (∀ r, continuousRightInvariant N (m' r) ∧ iteratedDifferenceDegreeLT (k + 1) (m' r)) ∧ ∀ w, foxRelatorSum b P m' w = foxRelatorSum b P m w := by
  have h0 : continuousRightInvariant N (fun _ : G => (0 : K)) ∧ iteratedDifferenceDegreeLT (k + 1) fun _ : G => (0 : K) :=
    ⟨⟨continuous_const, fun _ _ _ => rfl⟩, fun l _ _ => iteratedDifference_zero₂ l⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨fun _ _ => 0, fun _ => h0, fun w => by simp [foxRelatorSum]⟩
  obtain ⟨x, hx0, hx, ha⟩ := hex ⟨0, hg⟩
  obtain ⟨F, hF, hQ, h1, h2⟩ := exists_primitive_of_degree_le_one hk he H hx0 hx ha
  refine ⟨fun r => if r = (⟨0, hg⟩, true) then F else fun _ => 0, fun r => ?_, fun w => ?_⟩
  · beta_reduce
    split_ifs
    exacts [⟨hF, hQ⟩, h0]
  · rw [← h1, foxRelatorSum, Finset.sum_eq_single ⟨0, hg⟩]
    · simp [hP ⟨0, hg⟩ rfl, h2]
    · intro i _ hi
      simp [hi]
    · simp

theorem exists_function_with_leading_form [N.Normal] (hD : generatesDenselyWithSubgroup N b) (hP : ∀ i : Fin g, i.val = 0 → P i = 1)
    (hex : ∀ i : Fin g, ∃ x : G → K, continuousRightInvariant N x ∧ (∀ u v, x (u * v) = x u + x v) ∧ x (b (i, false)) = 1)
    (hcr : ∀ m : Fin g × Bool → G → K, (∀ r, continuousRightInvariant N (m r)) → (∀ w, foxRelatorSum b P m w = 0) →
      ∃ f : G → K, continuousRightInvariant N f ∧ f 1 = 0 ∧ ∀ r w, f (w * b r) - f w = m r w) (n : ℕ) :
    ∀ τ : List (Fin g × Bool) → K, n ≤ 4 → (∀ u v : List (Fin g × Bool), u.length + v.length + 2 = n →
      ∑ i : Fin g, (τ (u ++ (i, false) :: (i, true) :: v) - τ (u ++ (i, true) :: (i, false) :: v)) = 0) →
    ∃ f : G → K, continuousRightInvariant N f ∧ iteratedDifferenceDegreeLT (n + 1) f ∧ (0 < n → f 1 = 0) ∧
      ∀ u : List (Fin g × Bool), u.length = n → dif (u.map b) f = τ u := by
  induction n with
  | zero =>
    intro τ _ _
    refine ⟨fun _ => τ [], ⟨continuous_const, fun _ _ _ => rfl⟩, boundedDegree_of_leftDifference_const fun _ _ _ => rfl,
      fun h => absurd h (lt_irrefl 0), fun u hu => ?_⟩
    rw [List.length_eq_zero_iff.1 hu]
    rfl
  | succ n ih =>
    intro τ hn hτ
    choose m hm hQ _ hl using fun r : Fin g × Bool => ih (fun u => τ (u ++ [r])) (by omega) fun u v huv => by
      simpa only [List.append_assoc, List.cons_append] using hτ u (v ++ [r]) (by simp; omega)
    have he := continuousRightInvariant_foxRelatorSum b P hm
    obtain ⟨m', hm', hfx⟩ : ∃ m' : Fin g × Bool → G → K, (∀ r, continuousRightInvariant N (m' r) ∧ iteratedDifferenceDegreeLT n (m' r)) ∧
        ∀ w, foxRelatorSum b P m' w = foxRelatorSum b P m w := by
      rcases n with _ | j
      · refine ⟨fun _ _ => 0, fun _ => ⟨⟨continuous_const, fun _ _ _ => rfl⟩, fun l _ _ => iteratedDifference_zero₂ l⟩, fun w => ?_⟩
        have := foxRelatorSum_Q b P hQ [] rfl w
        simp only [iteratedDifferenceAt₂, dif, one_mul] at this
        rw [this]
        simp [foxRelatorSum]
      · refine exists_lower_degree_foxRelatorSum_eq hP hex (by omega) he (boundedDegree_of_leading_form_eq_zero hD j _ he (foxRelatorSum_Q b P hQ) fun u hu => ?_)
        rw [foxRelatorSum_lead b P hQ (by simpa using hu), ← hτ u [] (by simp [hu])]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := fun r s => hl r (u ++ [s]) (by simp [hu])
        simp only [List.map_append, List.map_singleton, List.append_assoc, List.cons_append, List.nil_append] at h1
        rw [h1, h1]
    obtain ⟨f, hf, hf1, hd⟩ := hcr (fun r z => m r z - m' r z) (fun r => continuousRightInvariant_sub (hm r) (hm' r).1) fun w => by
      rw [foxRelatorSum_sub, hfx, sub_self]
    refine ⟨f, hf, iteratedDifferenceDegreeLT_succ_of_generators hD hf fun r => ?_, fun _ => hf1, fun u hu => ?_⟩
    · simp only [hd]
      exact boundedDegree_sub (hQ r) (boundedDegree_succ (hm' r).2)
    · rcases u.eq_nil_or_concat with rfl | ⟨u, r, rfl⟩
      · simp at hu
      · have hu' : u.length = n := by simpa using hu
        rw [List.concat_eq_append, List.map_append, List.map_singleton, iteratedDifference_append_singleton]
        simp only [hd]
        rw [iteratedDifference_sub₂, hl r u hu', ← leftDifference_apply_one, (hm' r).2 _ (by simpa using hu'), sub_zero]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
