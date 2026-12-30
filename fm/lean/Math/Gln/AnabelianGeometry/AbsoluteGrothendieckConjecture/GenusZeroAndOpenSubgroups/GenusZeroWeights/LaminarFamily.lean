import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fin0_pair {A K : Type} [AddCommGroup A] [Finite A] [Field K] [CharZero K] {N : ℕ}
    (P R : Fin N → Prop) [DecidablePred P] [DecidablePred R] (Φ : Fin N → A → K)
    (h0 : ∀ c, Φ c 0 = 0)
    (hP : ∀ a, ∑ c, (if P c then Φ c a else 0) = 0) (hR : ∀ a, ∑ c, (if R c then Φ c a else 0) = 0)
    (h1 : ∀ a b, ∃ M : ℕ, ∑ c, Φ c ((if P c then a else 0) + (if R c then b else 0)) = M)
    (h2 : ∀ a, ∑ c, Φ c ((if P c then a else 0) + (if R c then -a else 0)) = 0) :
    ∀ a, ∑ c, (if P c ∧ R c then Φ c a else 0) = 0 := by
  set g : A → K := fun a => ∑ c, (if P c ∧ R c then Φ c a else 0) with hg
  have hS : ∀ a b, ∑ c, Φ c ((if P c then a else 0) + (if R c then b else 0)) =
      g (a + b) - g a - g b := by
    intro a b
    have hc : ∀ c, Φ c ((if P c then a else 0) + (if R c then b else 0)) =
        (if P c ∧ R c then Φ c (a + b) else 0) - (if P c ∧ R c then Φ c a else 0) -
          (if P c ∧ R c then Φ c b else 0) + (if P c then Φ c a else 0) +
          (if R c then Φ c b else 0) := by
      intro c
      by_cases h : P c <;> by_cases h' : R c <;> simp [h, h', h0] <;> ring
    simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hR, add_zero, hg]
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hodd : ∀ a, g (-a) = - g a := fun a => by
    have := h2 a
    rw [hS, add_neg_cancel, hg0] at this
    linear_combination - this
  have hadd : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    obtain ⟨M, hM⟩ := h1 a b
    obtain ⟨M', hM'⟩ := h1 (-a) (-b)
    rw [hS] at hM hM'
    rw [← neg_add, hodd, hodd, hodd] at hM'
    have : ((M + M' : ℕ) : K) = 0 := by push_cast; linear_combination - hM - hM'
    have hz : M = 0 := by
      have := Nat.cast_eq_zero.1 this
      omega
    rw [hz, Nat.cast_zero] at hM
    linear_combination hM
  have hns : ∀ (j : ℕ) a, g (j • a) = j * g a := by
    intro j a
    induction j with
    | zero => simp [hg0]
    | succ j ih => rw [succ_nsmul, hadd, ih]; push_cast; ring
  intro a
  have := hns (Nat.card A) a
  rw [card_nsmul_eq_zero', hg0] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne')

theorem fin0_comb (hBUN : LaminarFamilySingletons p) {A : Type} [AddCommGroup A] [Finite A] {n N : ℕ} (b0 : Fin n)
    (J : Fin N → Finset (Fin n)) (hJi : Function.Injective J) (hJn : ∀ c, (J c).Nonempty)
    (hJ0 : ∀ c, b0 ∉ J c) (hJs : ∀ b, b ≠ b0 → ∃ c, J c = {b})
    (hJl : ∀ c c', J c ⊆ J c' ∨ J c' ⊆ J c ∨ Disjoint (J c) (J c'))
    (Φ : Fin N → A → ℂ_[p]) (h0 : ∀ c, Φ c 0 = 0)
    (h1 : ∀ t : Fin n → A, ∃ M : ℕ, ∑ c, Φ c (∑ b ∈ J c, t b) = M)
    (h2 : ∀ i, i ≠ b0 → ∀ a, ∑ c, Φ c (∑ b ∈ J c, (Pi.single i a : Fin n → A) b) = 0)
    (h3 : ∀ i j, i ≠ b0 → j ≠ b0 → i ≠ j → ∀ a,
      ∑ c, Φ c (∑ b ∈ J c, (Pi.single i a + Pi.single j (-a) : Fin n → A) b) = 0) :
    ∀ c a, Φ c a = 0 := by
  intro c a
  have hG : ∀ i, i ≠ b0 → ∀ a, ∑ c, (if i ∈ J c then Φ c a else 0) = 0 := by
    intro i hi a
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h2 i hi a)
    rw [Finset.sum_pi_single']
    split_ifs <;> simp [h0]
  have hsum2 : ∀ i j (a b : A) c, ∑ b' ∈ J c, (Pi.single i a + Pi.single j b : Fin n → A) b' =
      (if i ∈ J c then a else 0) + (if j ∈ J c then b else 0) := by
    intro i j a b c
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
  have hg : ∀ i j, i ≠ b0 → j ≠ b0 → i ≠ j → ∀ a,
      ∑ c, (if i ∈ J c ∧ j ∈ J c then Φ c a else 0) = 0 := by
    intro i j hi hj hij
    refine fin0_pair (fun c => i ∈ J c) (fun c => j ∈ J c) Φ h0 (hG i hi) (hG j hj)
      (fun a b => ?_) (fun a => ?_)
    · obtain ⟨M, hM⟩ := h1 (Pi.single i a + Pi.single j b)
      exact ⟨M, by simpa only [hsum2] using hM⟩
    · simpa only [hsum2] using h3 i j hi hj hij a
  have key := hBUN (Fin n) (Option (Fin N)) (fun o => o.elim {b0} J)
    (fun o => o.elim 0 fun c => Φ c a) ?_ ?_ ?_ ?_ ?_
  · exact congrFun key (some c)
  · rintro (_ | c) (_ | c') h
    · rfl
    · exact absurd (by rw [← show ({b0} : Finset (Fin n)) = J c' from h]; simp) (hJ0 c')
    · exact absurd (by rw [show J c = ({b0} : Finset (Fin n)) from h]; simp) (hJ0 c)
    · exact congrArg some (hJi h)
  · rintro (_ | c)
    · exact Finset.singleton_nonempty b0
    · exact hJn c
  · intro b
    by_cases hb : b = b0
    · exact ⟨none, by rw [hb]; rfl⟩
    · obtain ⟨c, hc⟩ := hJs b hb
      exact ⟨some c, hc⟩
  · rintro (_ | c) (_ | c')
    · exact Or.inl subset_rfl
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.2 (hJ0 c')))
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.2 (hJ0 c)))
    · exact hJl c c'
  · intro b b'
    rw [Finset.sum_filter, Fintype.sum_option]
    show (if _ then (0 : ℂ_[p]) else 0) + ∑ c, (if b ∈ J c ∧ b' ∈ J c then Φ c a else 0) = 0
    rw [ite_self, zero_add]
    by_cases hb : b = b0
    · refine Finset.sum_eq_zero fun c _ => if_neg fun h : b ∈ J c ∧ b' ∈ J c => hJ0 c (hb ▸ h.1)
    by_cases hb' : b' = b0
    · refine Finset.sum_eq_zero fun c _ => if_neg fun h : b ∈ J c ∧ b' ∈ J c => hJ0 c (hb' ▸ h.2)
    by_cases hbb : b = b'
    · subst hbb
      simpa only [and_self] using hG b hb a
    · exact hg b b' hb hb' hbb a

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
