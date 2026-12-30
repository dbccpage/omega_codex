import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CartanBruhatDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.RankOneIntertwiner
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh
section
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
variable [IsDomain A] {P Q : Subgroup (GG n A)} {good good' : (FlagIndex n → A) → FlagIndex n → Prop}
theorem exists_mul_mul_monomial_rows (cl : ∀ x b0, Iso x → b0 ≠ mid n → x b0 ≠ 0 → good x b0 → ∃ T ∈ Q, Cl x b0 T)
    (cl' : ∀ x b0, Iso x → b0 ≠ mid n → x b0 ≠ 0 → good' x b0 → ∃ T ∈ P, Cl x b0 T)
    (piv : ∀ (g : GG n A) (R : Finset (FlagIndex n)), (∀ a ∈ R, a.rev ∈ R) → (∃ a ∉ R, a ≠ mid n) → (∀ a ∉ R, ∀ b, M g a b ≠ 0 → ∀ c ∈ R, M g c b = 0) →
      ∃ a0 ∉ R, a0 ≠ mid n ∧ ∃ b0 ≠ mid n, M g a0 b0 ≠ 0 ∧ good (M g a0) b0 ∧ good' (M g⁻¹ b0.rev) a0.rev)
    (k : ℕ) : ∀ (R : Finset (FlagIndex n)) (g : GG n A), Rᶜ.card ≤ k → (∀ a ∈ R, a.rev ∈ R) → (∀ a ∈ R, ∃ b, Sg g a b) →
    ∃ p ∈ P, ∃ q ∈ Q, ∀ a ≠ mid n, ∃ b, Sg (p * g * q) a b := by
  induction k with
  | zero =>
    intro R g hk _ h
    have : R = Finset.univ := by simpa using hk
    exact ⟨1, one_mem _, 1, one_mem _, fun a _ => by simpa using h a (by simp [this])⟩
  | succ k ih =>
    intro R g hk hs h
    classical
    by_cases ex : ∃ a ∉ R, a ≠ mid n
    swap
    · exact ⟨1, one_mem _, 1, one_mem _, fun a e => by simpa using h a (not_not.1 fun x => ex ⟨a, x, e⟩)⟩
    have col : ∀ {g : GG n A}, (∀ a ∈ R, ∃ b, Sg g a b) → ∀ a ∈ R, ∀ b c, M g a b ≠ 0 →
        M g c b ≠ 0 → c = a := fun {g} h a ha b c h1 h2 => by
      obtain ⟨b', hb'⟩ := h _ (hs a ha)
      obtain ⟨b1, hb1⟩ := h a ha
      have e1 : b = b1 := not_not.1 fun e => h1 (hb1 b e)
      obtain rfl := hb1.sw hb'
      simpa using hb'.col (c := c) (by simpa [← e1] using h2)
    obtain ⟨a0, m0, n0, b0, n1, h0, g1, g2⟩ := piv g R hs ex fun a ha b x c hc =>
      not_not.1 fun y => ha (col h c hc b a y x ▸ hc)
    obtain ⟨T, t1, t⟩ := cl _ b0 (row_iso g n0) n1 h0 g1
    obtain ⟨t2, t3, t4⟩ := half n1 t
    have h1 : ∀ a ∈ R, ∃ b, Sg (g * T) a b := fun a ha => by
      obtain ⟨b, hb⟩ := h a ha
      refine ⟨b, hb.mul (t4 b (fun e => m0 (col h a ha b a0 hb.ne (e ▸ h0) ▸ ha)) fun x => ?_)⟩
      exact (m0 (hb.col x ▸ hs a ha)).elim
    have nR : ∀ a, M (g * T) a b0 ≠ 0 → a ∉ R := fun a x ha => m0 (col h1 a ha b0 a0 x t3.ne ▸ ha)
    have nm : ∀ {a : FlagIndex n}, a ≠ mid n → a.rev ≠ mid n := fun h e => h (by rw [← rev_mid, ← e, Fin.rev_rev])
    have e : M (g * T)⁻¹ b0.rev = M g⁻¹ b0.rev := funext fun c => by simp only [M_inv_apply, Fin.rev_rev, t2]
    obtain ⟨S, s1, s⟩ := cl' _ a0.rev (row_iso (g * T)⁻¹ (nm n1)) (nm n0) (inv_ne.2 (by simpa using t3.ne)) (e ▸ g2)
    obtain ⟨-, s3, s4⟩ := half (nm n0) s
    obtain ⟨p, p1, q, q1, H⟩ := ih (insert a0 (insert a0.rev R)) (S⁻¹ * (g * T)) (by
        have : (insert a0 (insert a0.rev R))ᶜ ⊂ Rᶜ := Finset.compl_ssubset_compl.2
          ((Finset.ssubset_iff_of_subset (fun x hx => by simp [hx])).2 ⟨a0, by simp, m0⟩)
        have := Finset.card_lt_card this
        omega) (by
        intro a ha
        simp only [Finset.mem_insert] at ha ⊢
        rcases ha with rfl | rfl | ha
        exacts [.inr (.inl rfl), .inl (by simp), .inr (.inr (hs a ha))]) (by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨_, (s4 a (Ne.symm (mt rev_eq.1 n0)) fun _ => rfl).inv.mul t3⟩
        · exact ⟨_, by simpa using s3.inv⟩
        · obtain ⟨b, hb⟩ := h1 a ha
          refine ⟨b, (s4 a (fun e => m0 (by simpa [e] using hs a ha)) fun x => ?_).inv.mul hb⟩
          exact (nR a (by simpa using inv_ne.1 x) ha).elim)
    exact ⟨p * S⁻¹, mul_mem p1 (inv_mem s1), T * q, mul_mem t1 q1, by simpa only [mul_assoc] using H⟩
end
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def CommutesWithReversal (π : Equiv.Perm (FlagIndex n)) : Prop := ∀ a, π a.rev = (π a).rev
theorem CommutesWithReversal.mul {π ρ : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) (h' : CommutesWithReversal ρ) : CommutesWithReversal (π * ρ) := fun a => by
  simp only [Equiv.Perm.mul_apply, h' a, h (ρ a)]
theorem CommutesWithReversal.mid {π : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) : π (mid n) = mid n := rev_eq.1 (by rw [← h, rev_mid])
open Classical in
def wp (v : V E) (π : Equiv.Perm (FlagIndex n)) : LocalOddUnitary n v := if h : CommutesWithReversal π then (perm_K (v := v) π h).choose else 1
theorem wp_K (π : Equiv.Perm (FlagIndex n)) : wp v π ∈ OddUnitaryIntegralPoints n v := by
  unfold wp; split_ifs with h
  exacts [(perm_K (v := v) π h).choose_spec.1, one_mem _]
theorem M_wp {π : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) (a b) : M (wp v π) a b = if b = π a then 1 else 0 := by
  unfold wp; rw [dif_pos h]; exact (perm_K (v := v) π h).choose_spec.2 a b
theorem wp_mul {π : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) (g : LocalOddUnitary n v) (a b) : M (wp v π * g) a b = M g (π a) b := by
  simp [M_mul, mul_apply, M_wp h]
theorem wp_wp {π ρ : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) (h' : CommutesWithReversal ρ) : wp v ρ * wp v π = wp v (π * ρ) :=
  M_inj (by ext a b; rw [wp_mul h', M_wp h, M_wp (h.mul h')]; rfl)
theorem wp_one : wp v (1 : Equiv.Perm (FlagIndex n)) = 1 :=
  M_inj (by ext a b; rw [M_wp (fun _ => rfl), M_one, one_apply]; simp [eq_comm])
theorem mul_wp {π : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) (g : LocalOddUnitary n v) (a b) : M (g * wp v π) a (π b) = M g a b := by
  simp [M_mul, mul_apply, M_wp h, eq_comm]
theorem conj_wp {π : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) (g : LocalOddUnitary n v) (a b) :
    M ((wp v π)⁻¹ * g * wp v π) (π a) (π b) = M g a b := by
  rw [mul_wp h, ← wp_mul h, mul_inv_cancel_left]
def IsIwahoriSubgroup₂ (I : Subgroup (LocalOddUnitary n v)) : Prop := ∀ g, g ∈ I ↔ g ∈ OddUnitaryIntegralPoints n v ∧ ∀ a b, b < a → ‖M g a b‖ < 1
theorem nontriv : Nontrivial (SemilocalCompletion v) := (evO (chosenPlaceAbove₂ v)).domain_nontrivial
theorem sum_lt {ι : Type} {s : Finset ι} {f : ι → SemilocalCompletion v} {r : ℝ} (h0 : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := Finset.sum_induction f (‖·‖ < r)
  (fun a b x y => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt x y)) (by simpa) h
theorem sum_le {ι : Type} {s : Finset ι} {f : ι → SemilocalCompletion v} {r : ℝ} (h0 : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := Finset.sum_induction f (‖·‖ ≤ r) (fun a b => localAlgebra_norm_add_le) (by simpa) h
theorem bruhat_iwahori_decomposition (h : ¬ Split v) {I : Subgroup (LocalOddUnitary n v)} (hI : IsIwahoriSubgroup₂ I) (g : LocalOddUnitary n v) :
    ∃ b ∈ UpperTriangularSubgroup₂ n v, ∃ π, CommutesWithReversal π ∧ ∃ i ∈ I, g = b * wp v π * i := by
  classical
  have := (isField h).isDomain
  have nm : ∀ {a : FlagIndex n}, a ≠ mid n → a.rev ≠ mid n := fun h e => h (by rw [← rev_mid, ← e, Fin.rev_rev])
  refine Exists.elim (exists_mul_mul_monomial_rows (P := UpperTriangularSubgroup₂ n v) (Q := I)
    (good := fun x b0 => (∀ b, ‖x b‖ ≤ ‖x b0‖) ∧ ∀ b < b0, ‖x b‖ < ‖x b0‖) (good' := fun x b0 => ∀ b < b0, x b = 0)
    (fun x b0 a b c d => ?_) (fun x b0 a b c d => ?_) (fun g R hs ⟨a1, m1, n1⟩ H => ?_) _ ∅ g le_rfl (by simp) (by simp))
    fun p ⟨hp, q, hq, H⟩ => ?_
  rotate_right
  · obtain ⟨π, hπ, S⟩ := mono_of H
    refine ⟨p⁻¹ * (p * g * q * (wp v π)⁻¹), mul_mem (inv_mem hp) (mem_B.2 fun a b l => ?_), π, hπ, q⁻¹, inv_mem hq, by group⟩
    rw [← mul_wp hπ, inv_mul_cancel_right]
    exact S a _ (π.injective.ne l.ne)
  · have c0 := norm_pos_iff.2 c
    obtain ⟨c, hc⟩ := (isField h).mul_inv_cancel c
    obtain ⟨T, t⟩ := clear x a b0 b c hc
    have e1 : ‖c‖ * ‖x b0‖ = 1 := by rw [← norm_one (α := SemilocalCompletion v), ← hc, Wh.norm_mul_of_not_split₂ h, mul_comm]
    have cp : 0 < ‖c‖ := (norm_nonneg c).lt_of_ne fun z => by simp [← z] at e1
    have k : ∀ b, ‖c * x b‖ ≤ 1 := fun b => by
      rw [← e1, Wh.norm_mul_of_not_split₂ h]; exact mul_le_mul_of_nonneg_left (d.1 b) cp.le
    have k' : ∀ b < b0, ‖c * x b‖ < 1 := fun b l => by
      rw [← e1, Wh.norm_mul_of_not_split₂ h]; exact mul_lt_mul_of_pos_left (d.2 b l) cp
    refine ⟨T, (hI T).2 ⟨mem_K.2 fun i j => ?_, fun i j l => ?_⟩, cl_of t⟩
    · rcases t.2 i j with e | ⟨-, -, e | e⟩ | ⟨-, -, e⟩ <;> simp only [e, norm_neg, norm_star, k, one_int]
    · rcases t.2 i j with e | ⟨rfl, -, e | e⟩ | ⟨rfl, -, e⟩
      · simp [e, one_apply_ne l.ne']
      · simp only [e, norm_neg, k' j l]
      · simp only [e, norm_star, k' j l]
      · simp only [e, norm_star, k' _ (Fin.rev_lt_iff.1 l)]
  · obtain ⟨c, hc⟩ := (isField h).mul_inv_cancel c
    obtain ⟨T, t⟩ := clear x a b0 b c hc
    refine ⟨T, mem_B.2 fun i j l => ?_, cl_of t⟩
    rcases t.2 i j with e | ⟨rfl, -, e | e⟩ | ⟨rfl, -, e⟩
    · simp [e, one_apply_ne l.ne']
    · simp [e, d j l]
    · simp [e, d j l]
    · simp [e, d _ (Fin.rev_lt_iff.1 l)]
  obtain ⟨a0, m0, mx⟩ := Rᶜ.exists_max_image id ⟨a1, by simpa using m1⟩
  simp only [Finset.mem_compl, id] at m0 mx
  have n0 : a0 ≠ mid n := by
    rintro rfl
    have x := mx a1 m1
    have y := mx a1.rev fun e => m1 (by simpa using hs _ e)
    rw [Fin.rev_le_iff, rev_mid] at y
    exact n1 (le_antisymm x y)
  obtain ⟨b1, -, mb⟩ := Finset.univ.exists_max_image (fun b => ‖M g a0 b‖) ⟨a0, Finset.mem_univ _⟩
  obtain ⟨b0, hb, mn⟩ := (Finset.univ.filter fun b => ‖M g a0 b1‖ ≤ ‖M g a0 b‖).exists_min_image id ⟨b1, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, forall_const] at hb mn mb
  have r : ∀ b, ‖M g a0 b‖ ≤ ‖M g a0 b0‖ := fun b => (mb b).trans hb
  have r' : ∀ b < b0, ‖M g a0 b‖ < ‖M g a0 b0‖ := fun b l =>
    (not_le.1 fun e => (mn b e).not_gt l).trans_le hb
  have h0 : M g a0 b0 ≠ 0 := fun z => let ⟨b, k⟩ := row_ne g a0; k (by simpa [z] using r b)
  refine ⟨a0, m0, n0, b0, ?_, h0, ⟨r, r'⟩, fun c l => ?_⟩
  · rintro rfl
    have p := norm_pos_iff.2 h0
    have iso := row_iso g n0
    rw [Iso, ← Finset.add_sum_erase _ _ (Finset.mem_univ (mid n)), add_eq_zero_iff_eq_neg, rev_mid] at iso
    have := congrArg norm iso
    rw [Wh.norm_mul_of_not_split₂ h, norm_star, norm_neg] at this
    refine this.not_gt (sum_lt (mul_pos p p) fun b hb => ?_)
    rw [Wh.norm_mul_of_not_split₂ h, norm_star]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with l | l
    · exact (mul_le_mul_of_nonneg_left (r _) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (r' b l) p)
    · exact mul_lt_mul' (r b) (r' _ (by rwa [Fin.rev_lt_iff, rev_mid])) (norm_nonneg _) p
  · rw [M_inv_apply, Fin.rev_rev, H a0 m0 b0 h0 _ (not_not.1 fun e => (mx _ e).not_gt (Fin.lt_rev_iff.1 l)), star_zero]
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open UnitaryLift UnitaryLift.Wh
variable {n : ℕ}
abbrev SR (n : ℕ) := {p : FlagIndex n // (p : ℕ) < n}
namespace SR
variable (r : SR n)
def q : FlagIndex n := ⟨if (r.1 : ℕ) + 1 = n then n + 1 else r.1 + 1, by have := r.2; split_ifs <;> omega⟩
theorem q_val : (r.q : ℕ) = if (r.1 : ℕ) + 1 = n then n + 1 else r.1 + 1 := rfl
def sf (a : FlagIndex n) : FlagIndex n := if a = r.1 then r.q else if a = r.q then r.1 else if a = r.1.rev then r.q.rev else
  if a = r.q.rev then r.1.rev else a
theorem val_sf_eq_ite (a : FlagIndex n) : (r.sf a : ℕ) = if (a : ℕ) = r.1 then (r.q : ℕ) else if (a : ℕ) = r.q then (r.1 : ℕ) else
    if (a : ℕ) = 2 * n - r.1 then 2 * n - r.q else if (a : ℕ) = 2 * n - r.q then 2 * n - r.1 else a := by
  simp only [sf, Fin.ext_iff, Fin.val_rev, apply_ite Fin.val]
  simp only [show ∀ x, 2 * n + 1 - (x + 1) = 2 * n - x from fun x => by omega]
theorem sf_involutive (a : FlagIndex n) : r.sf (r.sf a) = a := by
  have := r.2; have := a.2; have := r.q_val; have := r.val_sf_eq_ite a; have := r.val_sf_eq_ite (r.sf a)
  ext; split_ifs at * <;> omega
def s : Equiv.Perm (FlagIndex n) := ⟨r.sf, r.sf, r.sf_involutive, r.sf_involutive⟩
theorem s_s (a) : r.s (r.s a) = a := r.sf_involutive a
theorem ss : r.s * r.s = 1 := Equiv.ext r.s_s
def blk (a : FlagIndex n) : ℕ := if (a : ℕ) = r.q then r.1 else if (a : ℕ) = n ∧ (r.1 : ℕ) + 1 = n then r.1 else
  if (a : ℕ) = 2 * n - r.1 then 2 * n - r.q else a
theorem s_val (a : FlagIndex n) : (r.s a : ℕ) = if (a : ℕ) = r.1 then (r.q : ℕ) else if (a : ℕ) = r.q then (r.1 : ℕ) else
    if (a : ℕ) = 2 * n - r.1 then 2 * n - r.q else if (a : ℕ) = 2 * n - r.q then 2 * n - r.1 else a := r.val_sf_eq_ite a
theorem sy : CommutesWithReversal r.s := fun a => by
  have := r.2; have := a.2; have := r.q_val; have := r.s_val a; have := r.s_val a.rev
  have := a.val_rev; have := (r.s a).val_rev
  ext; split_ifs at * <;> omega
theorem s_p : r.s r.1 = r.q := if_pos rfl
theorem s_q : r.s r.q = r.1 := by rw [← s_p, s_s]
theorem pq : r.1 < r.q := by have := r.q_val; rw [Fin.lt_def]; split_ifs at * <;> omega
theorem blk_q : r.blk r.q = r.blk r.1 := by have := r.q_val; have := r.2; unfold blk; split_ifs at * <;> omega
theorem blk_s (a) : r.blk (r.s a) = r.blk a := by
  have := r.2; have := a.2; have := r.q_val; have := r.s_val a; unfold blk; split_ifs at * <;> omega
theorem blk_lt {a b : FlagIndex n} (h : r.blk a < r.blk b) : a < b := by
  have := r.2; have := a.2; have := b.2; have := r.q_val; rw [Fin.lt_def]; unfold blk at h; split_ifs at * <;> omega
theorem blk_le {a b : FlagIndex n} (h : a ≤ b) : r.blk a ≤ r.blk b := not_lt.1 fun l => (r.blk_lt l).not_ge h
theorem blk_flip {a b : FlagIndex n} (h : r.blk a = r.blk b) (l : a < b) : r.s b < r.s a := by
  have := r.2; have := a.2; have := b.2; have := r.q_val; have := r.s_val a; have := r.s_val b
  rw [Fin.lt_def] at *; unfold blk at *; split_ifs at * <;> omega
theorem blk_low {a b : FlagIndex n} (h : r.blk a = r.blk b) (l : b < a) : a = r.q ∨ b = r.q.rev := by
  have := r.2; have := a.2; have := b.2; have := r.q_val; have := r.q.val_rev
  rw [Fin.lt_def, Fin.ext_iff, Fin.ext_iff] at *; unfold blk at *; split_ifs at * <;> omega
theorem blk_first {a : FlagIndex n} (h : r.blk a = r.blk r.1) : r.1 ≤ a ∧ a ≤ r.q := by
  have := r.2; have := a.2; have := r.q_val
  rw [Fin.le_def, Fin.le_def]; unfold blk at *; split_ifs at * <;> omega
theorem blk_one {a b : FlagIndex n} (l : a < mid n) (h1 : a ≠ r.1) (h2 : a ≠ r.q) (h : r.blk b = r.blk a) : b = a := by
  have := r.2; have := a.2; have := b.2; have := r.q_val
  rw [Fin.lt_def, Ne, Fin.ext_iff] at *; simp only [mid] at l; unfold blk at *; split_ifs at * <;> omega
theorem pairs {a b : FlagIndex n} : r.blk a = r.blk b ∧ a < b ↔ if (r.1 : ℕ) + 1 = n then
    (a = r.1 ∧ b = mid n) ∨ (a = r.1 ∧ b = r.q) ∨ (a = mid n ∧ b = r.q) else
    (a = r.1 ∧ b = r.q) ∨ (a = r.q.rev ∧ b = r.1.rev) := by
  have := r.2; have := a.2; have := b.2; have := r.q_val; have := r.q.val_rev; have := r.1.val_rev
  simp only [Fin.lt_def, Fin.ext_iff, mid, blk]; split_ifs at * <;> omega
theorem q_rev (h : (r.1 : ℕ) + 1 = n) : r.q = r.1.rev := by
  have := r.q_val; have := r.1.val_rev; ext; split_ifs at *; omega
theorem blk_rev {a b : FlagIndex n} (h : r.blk a = r.blk b) : r.blk a.rev = r.blk b.rev := by
  have k : ∀ {a b : FlagIndex n}, r.blk a = r.blk b → a < b → r.blk b.rev = r.blk a.rev := fun {a b} h l => by
    have k := r.pairs.1 ⟨h, l⟩
    refine (r.pairs.2 ?_).1
    split_ifs at k ⊢ with c
    · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r.q_rev c, rev_mid]
    · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rcases lt_trichotomy a b with l | rfl | l
  exacts [(k h l).symm, rfl, k h.symm l]
theorem lt_s {a b : FlagIndex n} (h : r.blk a ≠ r.blk b) : r.s a < r.s b ↔ a < b := by
  rcases h.lt_or_gt with l | l
  · exact iff_of_true (r.blk_lt (by rwa [blk_s, blk_s])) (r.blk_lt l)
  · exact iff_of_false (r.blk_lt (by rwa [blk_s, blk_s])).not_gt (r.blk_lt l).not_gt
theorem inc {π : Equiv.Perm (FlagIndex n)} (h : CommutesWithReversal π) (l : π r.1 < π r.q) {a b} (e : r.blk a = r.blk b) (l' : a < b) :
    π a < π b := by
  have k := r.pairs.1 ⟨e, l'⟩
  split_ifs at k with c
  · have e1 := h r.1
    have := (π r.1).val_rev
    rw [← r.q_rev c] at e1
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h.mid]; rw [e1, Fin.lt_def] at l; rw [Fin.lt_def]; simp only [mid]; omega
    · exact l
    · rw [h.mid, e1]; rw [e1, Fin.lt_def] at l; rw [Fin.lt_def]; simp only [mid]; omega
  · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact l
    · rw [h, h]; exact Fin.rev_lt_rev.2 l
end SR
def InversionProduct {R : Type} [CommMonoid R] (h : FlagIndex n → FlagIndex n → R) (π : Equiv.Perm (FlagIndex n)) : R :=
  ∏ x : FlagIndex n × FlagIndex n, if x.1 < x.2 ∧ π x.2 < π x.1 then h (π x.2) (π x.1) else 1
theorem Pr_mul_s_eq_mul_prod_block {R : Type} [CommMonoid R] (h : FlagIndex n → FlagIndex n → R) (r : SR n) {π : Equiv.Perm (FlagIndex n)} (hπ : CommutesWithReversal π)
    (l : π r.1 < π r.q) : InversionProduct h (π * r.s) = InversionProduct h π *
      ∏ x : FlagIndex n × FlagIndex n, if r.blk x.1 = r.blk x.2 ∧ x.1 < x.2 then h (π x.1) (π x.2) else 1 := by
  rw [InversionProduct, InversionProduct, ← (r.s.prodCongr r.s).prod_comp, ← (Equiv.prodComm _ _).prod_comp fun x : FlagIndex n × FlagIndex n =>
    if r.blk x.1 = r.blk x.2 ∧ x.1 < x.2 then h (π x.1) (π x.2) else 1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ⟨a, b⟩ _ => ?_
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.Perm.mul_apply, r.s_s, Equiv.prodComm_apply, Prod.swap]
  by_cases e : r.blk a = r.blk b
  · rcases lt_trichotomy a b with c | c | c
    · simp [(r.blk_flip e c).not_gt, (r.inc hπ l e c).not_gt, c.not_gt]
    · simp [c]
    · simp [r.blk_flip e.symm c, r.inc hπ l e.symm c, c.not_gt, c, e]
  · simp [r.lt_s e, Ne.symm e]
theorem Pr_mul_s_eq_mul_ite {R : Type} [CommMonoid R] (h : FlagIndex n → FlagIndex n → R) (r : SR n) {π : Equiv.Perm (FlagIndex n)} (hπ : CommutesWithReversal π)
    (l : π r.1 < π r.q) : InversionProduct h (π * r.s) = InversionProduct h π * if (r.1 : ℕ) + 1 = n then
      h (π r.1) (mid n) * (h (π r.1) (π r.q) * h (mid n) (π r.q)) else h (π r.1) (π r.q) * h (π r.q).rev (π r.1).rev := by
  rw [Pr_mul_s_eq_mul_prod_block h r hπ l, ← Finset.prod_filter]
  congr 1
  have := r.2; have := r.q_val; have := r.q.val_rev; have := r.1.val_rev
  split_ifs with c
  · rw [show (Finset.univ.filter fun x : FlagIndex n × FlagIndex n => r.blk x.1 = r.blk x.2 ∧ x.1 < x.2) =
      {(r.1, mid n), (r.1, r.q), (mid n, r.q)} by ext ⟨a, b⟩; simp [r.pairs, c],
      Finset.prod_insert (by simp [Fin.ext_iff, mid]; split_ifs at *; omega),
      Finset.prod_pair (by simp [Fin.ext_iff, mid]; omega), hπ.mid]
  · rw [show (Finset.univ.filter fun x : FlagIndex n × FlagIndex n => r.blk x.1 = r.blk x.2 ∧ x.1 < x.2) =
      {(r.1, r.q), (r.q.rev, r.1.rev)} by ext ⟨a, b⟩; simp [r.pairs, c],
      Finset.prod_pair (by simp only [Ne, Prod.mk.injEq, Fin.ext_iff]; split_ifs at *; omega), hπ, hπ]
def TwoPowInversionCount (π : Equiv.Perm (FlagIndex n)) : ℕ := InversionProduct (fun _ _ => 2) π
theorem Ln_perm_pos (π : Equiv.Perm (FlagIndex n)) : 0 < TwoPowInversionCount π := Finset.prod_pos fun _ _ => by split_ifs <;> simp
def SR.d (r : SR n) : ℕ := if (r.1 : ℕ) + 1 = n then 8 else 4
theorem SR.d_gt (r : SR n) : 1 < r.d := by unfold SR.d; split_ifs <;> simp
theorem Ln_mul_s_of_lt (r : SR n) {π : Equiv.Perm (FlagIndex n)} (hπ : CommutesWithReversal π) (l : π r.1 < π r.q) : TwoPowInversionCount (π * r.s) = TwoPowInversionCount π * r.d :=
  Pr_mul_s_eq_mul_ite _ r hπ l
theorem desc (r : SR n) {π : Equiv.Perm (FlagIndex n)} (l : ¬ π r.1 < π r.q) : (π * r.s) r.1 < (π * r.s) r.q := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, r.s_p, r.s_q]
  exact lt_of_le_of_ne (not_lt.1 l) (π.injective.ne r.pq.ne')
theorem ind {P : Equiv.Perm (FlagIndex n) → Prop} (h1 : P 1) (hs : ∀ (r : SR n) π, CommutesWithReversal π → π r.1 < π r.q → P π → P (π * r.s))
    {π} (h : CommutesWithReversal π) : P π := by
  induction' e : TwoPowInversionCount π using Nat.strong_induction_on with k ih generalizing π
  by_cases c : ∀ r : SR n, π r.1 < π r.q
  · have m : StrictMono π := Fin.strictMono_iff_lt_succ.2 fun i => by
      have := i.2
      by_cases x : (i : ℕ) < n
      · let r : SR n := ⟨i.castSucc, x⟩
        refine r.inc h (c r) ?_ Fin.castSucc_lt_succ
        have := r.q_val
        simp only [SR.blk, r, Fin.val_succ, Fin.val_castSucc] at *; split_ifs at * <;> omega
      · let r : SR n := ⟨⟨2 * n - 1 - i, by omega⟩, by simp only; omega⟩
        refine r.inc h (c r) ?_ Fin.castSucc_lt_succ
        have := r.q_val
        simp only [SR.blk, r, Fin.val_succ, Fin.val_castSucc] at *; split_ifs at * <;> omega
    rwa [show π = 1 from Equiv.ext fun a => (m.le_apply.antisymm' m.apply_le)]
  · obtain ⟨r, c⟩ := not_forall.1 c
    have a := Ln_mul_s_of_lt r (h.mul r.sy) (desc r c)
    have b : π * r.s * r.s = π := by rw [mul_assoc, r.ss, mul_one]
    rw [← b]
    refine hs r _ (h.mul r.sy) (desc r c) (ih _ ?_ (h.mul r.sy) rfl)
    rw [b] at a
    rw [← e, a]; exact lt_mul_of_one_lt_right (Ln_perm_pos _) r.d_gt
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def nu (x : SemilocalCompletion v) : ℤ := Classical.epsilon fun m : ℤ => ‖x‖ = residueCardAbove v ^ (-m)
theorem nu_eq {x : SemilocalCompletion v} {m : ℤ} (e : ‖x‖ = residueCardAbove v ^ (-m)) : nu x = m :=
  neg_injective (zpow_right_injective₀ (residueCardAbove_pos₂ v) (one_lt_placeResidueCard v).ne'
    ((Classical.epsilon_spec (p := fun m : ℤ => ‖x‖ = residueCardAbove v ^ (-m)) ⟨m, e⟩).symm.trans e))
theorem nu_spec (h : ¬ Split v) {x : SemilocalCompletion v} (x0 : x ≠ 0) : ‖x‖ = residueCardAbove v ^ (-nu x) := by
  obtain ⟨k, hk⟩ := exists_norm_zpow (x := evO (chosenPlaceAbove₂ v) x) fun e => x0 (semilocalEval_injective_of_not_split h _ (by simpa using e))
  rw [← semilocalCompletion_norm_eq_of_not_split h] at hk
  exact Classical.epsilon_spec (p := fun m : ℤ => ‖x‖ = residueCardAbove v ^ (-m)) ⟨-k, by rw [neg_neg]; exact hk⟩
theorem disc (h : ¬ Split v) {x : SemilocalCompletion v} {k : ℤ} : ‖x‖ < residueCardAbove v ^ (k + 1) ↔ ‖x‖ ≤ residueCardAbove v ^ k := by
  rw [semilocalCompletion_norm_eq_of_not_split h (chosenPlaceAbove₂ v)]; exact norm_lt_zpow_iff _ _
theorem B_mul {b c : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (hc : c ∈ UpperTriangularSubgroup₂ n v) (a) : M (b * c) a a = M b a a * M c a a := by
  rw [M_mul, mul_apply, Finset.sum_eq_single a (fun k _ e => ?_) (by simp)]
  rcases e.lt_or_gt with l | l
  · rw [mem_B.1 hb _ _ l, zero_mul]
  · rw [mem_B.1 hc _ _ l, mul_zero]
theorem B_diag {b : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (a) : M b a a * star (M b a.rev a.rev) = 1 := by
  rw [← M_inv_apply, ← B_mul hb (inv_mem hb), mul_inv_cancel, M_one, one_apply_eq]
theorem B_ne {b : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (a) : M b a a ≠ 0 :=
  have := nontriv (v := v); left_ne_zero_of_mul_eq_one (B_diag hb a)
def nv (b : LocalOddUnitary n v) (a : FlagIndex n) : ℤ := nu (M b a a)
theorem borelValuation_mul (h : ¬ Split v) {b c : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (hc : c ∈ UpperTriangularSubgroup₂ n v) : nv (b * c) = nv b + nv c :=
  funext fun a => nu_eq (by
    rw [B_mul hb hc, Wh.norm_mul_of_not_split₂ h, nu_spec h (B_ne hb a), nu_spec h (B_ne hc a), ← zpow_add₀ (residueCardAbove_pos₂ v).ne', ← neg_add]; rfl)
theorem nv_rev_eq_neg (h : ¬ Split v) {b : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (a) : nv b a.rev = -nv b a := nu_eq (by
  have := congrArg norm (B_diag hb a)
  rw [Wh.norm_mul_of_not_split₂ h, norm_star, nu_spec h (B_ne hb a), norm_one] at this
  rw [eq_inv_of_mul_eq_one_right this, ← _root_.zpow_neg]; rfl)
theorem nv_eq_zero_of_mem_KG (h : ¬ Split v) {b : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (k : b ∈ OddUnitaryIntegralPoints n v) : nv b = 0 := funext fun a => nu_eq (by
  have := congrArg norm (B_diag hb a)
  rw [Wh.norm_mul_of_not_split₂ h, norm_star, norm_one] at this
  have x := mem_K.1 k a a; have y := mem_K.1 k a.rev a.rev
  simp only [Pi.zero_apply, neg_zero, zpow_zero]
  nlinarith [norm_nonneg (M b a a), norm_nonneg (M b a.rev a.rev)])
theorem nv_eq_zero_of_mem_NG {b : LocalOddUnitary n v} (hb : b ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : nv b = 0 := funext fun a => nu_eq (by simp [mem_N.1 hb a a le_rfl])
def be (v : V E) (α : FlagIndex n → ℂ) (a : FlagIndex n) : ℂ := α a * (residueCardAbove v : ℂ) ^ (((a : ℕ) : ℤ) - n)
def cw (v : V E) (α : FlagIndex n → ℂ) (ν : FlagIndex n → ℤ) : ℂ := ∏ a, if a < mid n then be v α a ^ ν a else 1
def Sym (α : FlagIndex n → ℂ) : Prop := (∀ a, α a * α a.rev = 1) ∧ α (mid n) = 1
theorem Sym.ne {α : FlagIndex n → ℂ} (h : Sym α) (a) : α a ≠ 0 := left_ne_zero_of_mul_eq_one (h.1 a)
theorem Sym.comp {α : FlagIndex n → ℂ} (h : Sym α) {π} (hπ : CommutesWithReversal π) : Sym (α ∘ π) :=
  ⟨fun a => by simp [hπ a, h.1], by simp [hπ.mid, h.2]⟩
theorem qC : (residueCardAbove v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCardAbove_pos₂ v).ne'
theorem Sym.be {α : FlagIndex n → ℂ} (h : Sym α) (a) : be v α a ≠ 0 := mul_ne_zero (h.ne a) (zpow_ne_zero _ qC)
theorem borelCharacter_congr {α : FlagIndex n → ℂ} {μ ν : FlagIndex n → ℤ} (h : ∀ a < mid n, μ a = ν a) : cw v α μ = cw v α ν :=
  Finset.prod_congr rfl fun a _ => by split_ifs with c; rw [h a c]; rfl
theorem borelCharacter_add₂ {α : FlagIndex n → ℂ} (h : Sym α) (μ ν) : cw v α (μ + ν) = cw v α μ * cw v α ν := by
  rw [cw, cw, cw, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by split_ifs <;> simp [zpow_add₀ (h.be a)]
theorem borelCharacter_zsmul {α : FlagIndex n → ℂ} (j : ℤ) (ν) : cw v α (j • ν) = cw v α ν ^ j := by
  rw [cw, cw, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun a _ => by split_ifs <;> simp [mul_comm j, _root_.zpow_mul]
theorem cw_zero_eq_one {α : FlagIndex n → ℂ} : cw v α 0 = 1 := by simp [cw]
theorem borelCharacter_ne_zero {α : FlagIndex n → ℂ} (h : Sym α) (ν) : cw v α ν ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => by
  split_ifs; exacts [zpow_ne_zero _ (h.be a), one_ne_zero]
section
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
def Eig (π : Representation ℂ (LocalOddUnitary n v) Y) (α : FlagIndex n → ℂ) (L : Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ b ∈ UpperTriangularSubgroup₂ n v, ∀ y, L (π b y) = cw v α (nv b) * L y
theorem B_dec {b : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) : ∃ u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∃ t, (∀ a, Sg t a a) ∧ b = u * t := by
  let t : LocalOddUnitary n v := mkM (diagonal fun a => M b a a) (by
    rw [show sig (diagonal fun a => M b a a) = diagonal fun a => star (M b a.rev a.rev) by
      ext a c; simp [sig_apply, diagonal_apply, apply_ite star]; split_ifs <;> simp_all, diagonal_mul_diagonal]
    simp [B_diag hb])
  have S : ∀ a, Sg t a a := fun a c e => by simp [t, diagonal_apply_ne _ e.symm]
  have tB : t ∈ UpperTriangularSubgroup₂ n v := mem_B.2 fun a c l => S a c l.ne
  refine ⟨b * t⁻¹, mem_N.2 fun a c l => ?_, t, S, by group⟩
  rcases l.eq_or_lt with rfl | l
  · rw [B_mul hb (inv_mem tB), M_inv_apply, one_apply_eq]; simpa [t] using B_diag hb c
  · rw [mem_B.1 (mul_mem hb (inv_mem tB)) _ _ l, one_apply_ne l.ne']
theorem mem_BG_of_Sg_diagonal {t : LocalOddUnitary n v} (S : ∀ a, Sg t a a) : t ∈ UpperTriangularSubgroup₂ n v := mem_B.2 fun a c l => S a c l.ne
theorem Eig.of (h : ¬ Split v) {π : Representation ℂ (LocalOddUnitary n v) Y} {α L} (h1 : ∀ u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ y, L (π u y) = L y)
    (h2 : ∀ t, (∀ a, Sg t a a) → ∀ y, L (π t y) = cw v α (nv t) * L y) : Eig π α L := fun b hb y => by
  obtain ⟨u, hu, t, S, rfl⟩ := B_dec hb
  rw [LB.pi_mul, h1 u hu, h2 t S, borelValuation_mul h (N_le_B hu) (mem_BG_of_Sg_diagonal S), nv_eq_zero_of_mem_NG hu, zero_add]
theorem Eig.N {π : Representation ℂ (LocalOddUnitary n v) Y} {α L} (e : Eig π α L) {u} (hu : u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (y) :
    L (π u y) = L y := by rw [e u (N_le_B hu), nv_eq_zero_of_mem_NG hu, cw_zero_eq_one, one_mul]
end
variable (r : SR n)
def pm (X : MM n (SemilocalCompletion v)) : MM n (SemilocalCompletion v) := of fun a b => if r.blk a = r.blk b then X a b else 0
theorem blockPart_mul_of_blockTriangular {X Y : MM n (SemilocalCompletion v)} (hX : ∀ a b, r.blk b < r.blk a → X a b = 0) (hY : ∀ a b, r.blk b < r.blk a → Y a b = 0) :
    pm r (X * Y) = pm r X * pm r Y := by
  ext a b
  simp only [pm, of_apply, mul_apply]
  split_ifs with e
  · refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (r.blk a) (r.blk c) with l | l | l
    · rw [hY c b (e ▸ l)]; simp
    · simp [l, ← e]
    · rw [hX a c l]; simp
  · exact (Finset.sum_eq_zero fun c _ => by split_ifs with x y; exacts [(e (x.trans y)).elim, mul_zero _, zero_mul _, zero_mul _]).symm
theorem blk_rev' {a b : FlagIndex n} : r.blk a.rev = r.blk b.rev ↔ r.blk a = r.blk b :=
  ⟨fun h => by simpa using r.blk_rev h, r.blk_rev⟩
theorem sig_pm_comm (X : MM n (SemilocalCompletion v)) : sig (pm r X) = pm r (sig X) := by
  ext a b; simp [pm, sig_apply, blk_rev', apply_ite star, eq_comm]
theorem pm_one : pm r (1 : MM n (SemilocalCompletion v)) = 1 := by
  ext a b; simp only [pm, of_apply, one_apply]; split_ifs <;> simp_all
theorem B_blk {b : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (a c) (l : r.blk c < r.blk a) : M b a c = 0 := mem_B.1 hb _ _ (r.blk_lt l)
theorem pm_mul_of_mem_BG {b c : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (hc : c ∈ UpperTriangularSubgroup₂ n v) : pm r (M (b * c)) = pm r (M b) * pm r (M c) := by
  rw [M_mul, blockPart_mul_of_blockTriangular r (B_blk r hb) (B_blk r hc)]
variable (v) in
def LG : Subgroup (LocalOddUnitary n v) where
  carrier := {g | ∀ a b, r.blk a ≠ r.blk b → M g a b = 0}
  one_mem' a b e := by rw [M_one, one_apply_ne fun x => e (congrArg _ x)]
  mul_mem' {g h} x y a b e := by
    rw [M_mul, mul_apply]
    exact Finset.sum_eq_zero fun c _ => by
      by_cases z : r.blk a = r.blk c
      · rw [y c b (z ▸ e), mul_zero]
      · rw [x a c z, zero_mul]
  inv_mem' {g} x a b e := by rw [M_inv_apply, x _ _ ((blk_rev' r).not.2 e.symm), star_zero]
theorem mem_L {g : LocalOddUnitary n v} : g ∈ LG v r ↔ ∀ a b, r.blk a ≠ r.blk b → M g a b = 0 := Iff.rfl
theorem pm_eq_self_of_mem_LG {g : LocalOddUnitary n v} (h : g ∈ LG v r) : pm r (M g) = M g := by
  ext a b; simp only [pm, of_apply]; split_ifs with e; exacts [rfl, (h a b e).symm]
theorem matrix_reflection_conj_apply (g : LocalOddUnitary n v) (a b) : M (wp v r.s * g * wp v r.s) a b = M g (r.s a) (r.s b) := by
  rw [← r.s_s b, mul_wp r.sy, wp_mul r.sy, r.s_s]
theorem s_L : wp v r.s ∈ LG v r := fun a b e => by
  rw [M_wp r.sy, if_neg]; rintro rfl; exact e (r.blk_s a).symm
theorem N_dec {u : LocalOddUnitary n v} (hu : u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x ∈ LG v r ∧ ∃ u' ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), u = x * u' ∧
    ∀ y ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), wp v r.s * (y * u' * y⁻¹) * wp v r.s ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := by
  let x : LocalOddUnitary n v := mkM (pm r (M u)) (by
    rw [sig_pm_comm, ← M_inv, ← pm_mul_of_mem_BG r (N_le_B hu) (N_le_B (inv_mem hu)), mul_inv_cancel, M_one, pm_one])
  have xN : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := mem_N.2 fun a b l => by
    rw [← pm_one r]; simp only [x, M_mk, pm, of_apply, mem_N.1 hu a b l]
  have xL : x ∈ LG v r := fun a b e => by simp [x, pm, e]
  refine ⟨x, xN, xL, x⁻¹ * u, mul_mem (inv_mem xN) hu, by group, fun y hy => mem_N.2 fun a b l => ?_⟩
  have p1 : pm r (M (x⁻¹ * u)) = 1 := by
    rw [pm_mul_of_mem_BG r (N_le_B (inv_mem xN)) (N_le_B hu), pm_eq_self_of_mem_LG r (inv_mem xL), show pm r (M u) = M x from (M_mk _ _).symm, ← M_mul, inv_mul_cancel, M_one]
  have uN := mul_mem (inv_mem xN) hu
  have p2 : pm r (M (y * (x⁻¹ * u) * y⁻¹)) = 1 := by
    rw [pm_mul_of_mem_BG r (N_le_B (mul_mem hy uN)) (N_le_B (inv_mem hy)), pm_mul_of_mem_BG r (N_le_B hy) (N_le_B uN), p1, Matrix.mul_one,
      ← pm_mul_of_mem_BG r (N_le_B hy) (N_le_B (inv_mem hy)), mul_inv_cancel, M_one, pm_one]
  rw [matrix_reflection_conj_apply]
  rcases (r.blk_le l).eq_or_lt with e | e
  · have := congrFun (congrFun p2 (r.s a)) (r.s b)
    rw [pm, of_apply, if_pos (by rw [r.blk_s, r.blk_s, e])] at this
    rw [this]; simp [one_apply]
  · rw [B_blk r (N_le_B (mul_mem (mul_mem hy uN) (inv_mem hy))) _ _ (by rwa [r.blk_s, r.blk_s]),
      one_apply_ne (r.blk_lt e).ne']
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} (r : SR n)
variable (v) in
def rho : ℝ := if (r.1 : ℕ) + 1 = n then √(residueCardAbove v) else residueCardAbove v
theorem rho_gt : 1 < rho v r := by
  unfold rho; split_ifs; exacts [Real.lt_sqrt_of_sq_lt (by simpa using one_lt_placeResidueCard v), one_lt_placeResidueCard v]
theorem rho_pos : 0 < rho v r := one_pos.trans (rho_gt r)
theorem rho_sq (c : (r.1 : ℕ) + 1 = n) (j : ℤ) : rho v r ^ j * rho v r ^ j = residueCardAbove v ^ j := by
  rw [← mul_zpow, rho, if_pos c, Real.mul_self_sqrt (residueCardAbove_pos₂ v).le]
theorem rho_zpow_eq_residueCard_zpow (j : ℤ) : rho v r ^ (j * ((r.q : ℕ) - (r.1 : ℕ))) = residueCardAbove v ^ j := by
  have := r.q_val
  split_ifs at this with c
  · rw [show ((r.q : ℕ) - (r.1 : ℕ) : ℤ) = 1 + 1 by omega, mul_add, zpow_add₀ (rho_pos r).ne', mul_one, rho_sq r c]
  · rw [show ((r.q : ℕ) - (r.1 : ℕ) : ℤ) = 1 by omega, mul_one, rho, if_neg c]
variable (v) in
def XX (j : ℤ) : Subgroup (LocalOddUnitary n v) where
  carrier := {g | g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) ∧ g ∈ LG v r ∧ ∀ a b, ‖M g a b‖ ≤ rho v r ^ (j * ((b : ℕ) - (a : ℕ)))}
  one_mem' := ⟨one_mem _, one_mem _, fun a b => by
    rw [M_one, one_apply]; split_ifs with e
    · simp [e]
    · simpa using (zpow_pos (rho_pos r) _).le⟩
  mul_mem' {g h} x y := ⟨mul_mem x.1 y.1, mul_mem x.2.1 y.2.1, fun a b => by
    rw [M_mul, mul_apply]
    refine sum_le (zpow_pos (rho_pos r) _).le fun c _ => (norm_mul_le _ _).trans
      ((mul_le_mul (x.2.2 a c) (y.2.2 c b) (norm_nonneg _) (zpow_pos (rho_pos r) _).le).trans_eq ?_)
    rw [← zpow_add₀ (rho_pos r).ne']; congr 1; ring⟩
  inv_mem' {g} x := ⟨inv_mem x.1, inv_mem x.2.1, fun a b => by
    rw [M_inv_apply, norm_star]
    refine (x.2.2 _ _).trans_eq ?_
    have := a.2; have := b.2
    rw [Fin.val_rev, Fin.val_rev]; congr 2; omega⟩
theorem row_sum {g : LocalOddUnitary n v} (hN : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (hL : g ∈ LG v r) (f : FlagIndex n → SemilocalCompletion v) : ∑ c, M g r.1 c * f c =
    f r.1 + M g r.1 r.q * f r.q + if (r.1 : ℕ) + 1 = n then M g r.1 (mid n) * f (mid n) else 0 := by
  have z : ∀ c, ¬ (r.blk r.1 = r.blk c ∧ r.1 < c) → c ≠ r.1 → M g r.1 c * f c = 0 := fun c x y => by
    by_cases e : r.blk r.1 = r.blk c
    · exact (x ⟨e, lt_of_le_of_ne (r.blk_first e.symm).1 y.symm⟩).elim
    · rw [hL _ _ e, zero_mul]
  have o : M g r.1 r.1 = 1 := by rw [mem_N.1 hN _ _ le_rfl, one_apply_eq]
  have := r.2; have := r.q_val; have := r.q.val_rev
  split_ifs with c
  · rw [← Finset.sum_subset (Finset.subset_univ {r.1, r.q, mid n}) fun x _ hx => z x (by
      simp only [r.pairs, if_pos c]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, mid] at hx ⊢; omega)
      (by rintro rfl; simp at hx), Finset.sum_insert (by simp [Fin.ext_iff, mid]; split_ifs at *; omega),
      Finset.sum_pair (by simp [Fin.ext_iff, mid]; split_ifs at *; omega), o, one_mul, add_assoc]
  · rw [← Finset.sum_subset (Finset.subset_univ {r.1, r.q}) fun x _ hx => z x (by
      simp only [r.pairs, if_neg c]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx ⊢
      split_ifs at *; omega) (by rintro rfl; simp at hx), Finset.sum_pair r.pq.ne, o, one_mul, add_zero]
theorem uni {g : LocalOddUnitary n v} (hN : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (hL : g ∈ LG v r) {b} (e : r.1 ≠ b) :
    star (M g b.rev r.1.rev) + M g r.1 r.q * star (M g b.rev r.q.rev) +
      (if (r.1 : ℕ) + 1 = n then M g r.1 (mid n) * star (M g b.rev (mid n)) else 0) = 0 := by
  have := congrFun (congrFun (M_sig g) r.1) b
  rwa [mul_apply, row_sum r hN hL, one_apply_ne e, sig_apply, sig_apply, sig_apply, rev_mid] at this
theorem p_mid : r.1 < mid n := r.2
theorem long_rel (c : (r.1 : ℕ) + 1 = n) {g : LocalOddUnitary n v} (hN : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (hL : g ∈ LG v r) :
    star (M g r.1 r.q) + M g r.1 r.q + M g r.1 (mid n) * star (M g r.1 (mid n)) = 0 ∧
    M g (mid n) r.q = -star (M g r.1 (mid n)) := by
  have a := uni r hN hL r.pq.ne
  have b := uni r hN hL (p_mid r).ne
  have e : r.q.rev = r.1 := by rw [r.q_rev c, Fin.rev_rev]
  rw [if_pos c, e, ← r.q_rev c] at a b
  rw [mem_N.1 hN _ _ le_rfl, one_apply_eq, star_one, mul_one] at a
  rw [rev_mid, mem_N.1 hN _ _ le_rfl, mem_N.1 hN _ _ (p_mid r).le, one_apply_eq, one_apply_ne (p_mid r).ne'] at b
  refine ⟨a, ?_⟩
  have := congrArg star b
  simp at this; linear_combination this
theorem top (h : ¬ Split v) {g : LocalOddUnitary n v} (hN : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (hL : g ∈ LG v r) {j : ℤ}
    (e : ‖M g r.1 r.q‖ ≤ residueCardAbove v ^ j) : g ∈ XX v r j := ⟨hN, hL, fun a b => by
  by_cases x : r.blk a = r.blk b ∧ a < b
  swap
  · by_cases y : r.blk a = r.blk b
    · rw [mem_N.1 hN _ _ (not_lt.1 fun l => x ⟨y, l⟩), ← M_one]; exact (one_mem (XX v r j)).2.2 a b
    · rw [hL _ _ y, norm_zero]; exact (zpow_pos (rho_pos r) _).le
  have k := r.pairs.1 x
  have := r.q_val; have := r.q.val_rev; have := r.1.val_rev; have := r.2
  split_ifs at * with c
  · obtain ⟨a1, a2⟩ := long_rel r c hN hL
    have : ‖M g r.1 (mid n)‖ ≤ rho v r ^ j := by
      have z := Wh.norm_mul_of_not_split₂ h (M g r.1 (mid n)) (star (M g r.1 (mid n)))
      rw [norm_star] at z
      refine (mul_self_le_mul_self_iff (norm_nonneg _) (zpow_pos (rho_pos r) _).le).2 ?_
      rw [rho_sq r c, ← z, eq_neg_of_add_eq_zero_right a1, norm_neg]
      exact localAlgebra_norm_add_le (by rwa [norm_star]) e
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [show (((mid n : ℕ) : ℤ) - (r.1 : ℕ)) = 1 by simp only [mid]; omega, mul_one]
    · rwa [rho_zpow_eq_residueCard_zpow]
    · rwa [show (((r.q : ℕ) : ℤ) - (mid n : ℕ)) = 1 by simp only [mid]; omega, mul_one, a2, norm_neg, norm_star]
  · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [rho_zpow_eq_residueCard_zpow]
    · have a := uni r hN hL r.pq.ne
      rw [if_neg c, mem_N.1 hN _ _ le_rfl, one_apply_eq, star_one, mul_one, add_zero] at a
      rwa [show (((r.1.rev : ℕ) : ℤ) - (r.q.rev : ℕ)) = (r.q : ℕ) - (r.1 : ℕ) by omega, rho_zpow_eq_residueCard_zpow, ← norm_star,
        eq_neg_of_add_eq_zero_left a, norm_neg]⟩
theorem X_top {g : LocalOddUnitary n v} {j} (x : g ∈ XX v r j) : ‖M g r.1 r.q‖ ≤ residueCardAbove v ^ j := rho_zpow_eq_residueCard_zpow (v := v) r j ▸ x.2.2 _ _
theorem ex {x : FlagIndex n → SemilocalCompletion v} (hx : Iso x) (h1 : x r.1 = 1) (h0 : ∀ b, x b ≠ 0 → r.blk b = r.blk r.1) :
    ∃ g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), g ∈ LG v r ∧ M g r.1 = x := by
  obtain ⟨T, t⟩ := clear x hx r.1 (p_mid r).ne 1 (by rw [h1, one_mul])
  have c := cl_of t
  refine ⟨T⁻¹, inv_mem (mem_N.2 fun a b l => not_not.1 fun e => ?_), inv_mem fun a b e => not_not.1 fun z => ?_,
    funext fun b => by rw [c.1 b, h1, one_mul]⟩
  · rcases c.2 a b e with ⟨rfl, y, z⟩ | ⟨rfl, y, z⟩
    · exact y (l.antisymm (r.blk_first (h0 b z)).1)
    · exact y ((Fin.rev_le_iff.1 l).antisymm (r.blk_first (h0 _ z)).1)
  · rcases c.2 a b (by rwa [one_apply_ne fun x => e (congrArg _ x)]) with ⟨rfl, y, z⟩ | ⟨rfl, y, z⟩
    · exact e (h0 b z).symm
    · exact e (by simpa using r.blk_rev (h0 _ z))
def dl : FlagIndex n → ℤ := fun a => (if a = r.1 then 1 else 0) - if a = r.q then 1 else 0
theorem q_mid : r.q ≠ mid n := by have := r.q_val; have := r.2; simp only [Ne, Fin.ext_iff, mid]; split_ifs at * <;> omega
theorem dec (h : ¬ Split v) {j : ℤ} {u : LocalOddUnitary n v} (hu : u ∈ XX v r j) (hu' : u ∉ XX v r (j - 1)) :
    ∃ u' ∈ XX v r (-j), ∃ b ∈ UpperTriangularSubgroup₂ n v, (∀ a < mid n, nv b a = (j • dl r) a) ∧
      wp v r.s * u = b * (wp v r.s * u' * wp v r.s) := by
  have := (isField h).isDomain
  have e0 : ‖M u r.1 r.q‖ = residueCardAbove v ^ j := (X_top r hu).eq_or_lt.resolve_right fun l =>
    hu' (top r h hu.1 hu.2.1 ((disc h).1 (by simpa using l)))
  have x0 : M u r.1 r.q ≠ 0 := norm_pos_iff.1 (e0 ▸ zpow_pos (residueCardAbove_pos₂ v) _)
  obtain ⟨c, hc⟩ := (isField h).mul_inv_cancel x0
  have nc : ‖c‖ = residueCardAbove v ^ (-j) := by
    have := congrArg norm hc
    rw [Wh.norm_mul_of_not_split₂ h, e0, norm_one] at this
    rw [eq_inv_of_mul_eq_one_right this, _root_.zpow_neg]
  obtain ⟨T, t⟩ := clear _ (row_iso u (p_mid r).ne) r.q (q_mid r) c hc
  have cl := cl_of t
  have h0 : ∀ b, M u r.1 b ≠ 0 → r.blk b = r.blk r.q := fun b z => r.blk_q ▸ (not_not.1 fun e => z (hu.2.1 _ _ e)).symm
  have lo : ∀ a b, M T a b ≠ (1 : MM n (SemilocalCompletion v)) a b → r.blk a = r.blk b ∧ b < a := fun a b e => by
    rcases cl.2 a b e with ⟨rfl, y, z⟩ | ⟨rfl, y, z⟩
    · exact ⟨(h0 b z).symm, lt_of_le_of_ne (r.blk_first (r.blk_q ▸ h0 b z)).2 y⟩
    · exact ⟨by simpa using r.blk_rev (h0 _ z),
        Fin.rev_lt_iff.1 (lt_of_le_of_ne (r.blk_first (r.blk_q ▸ h0 _ z)).2 y)⟩
  have TL : T ∈ LG v r := fun a b e => not_not.1 fun z =>
    e (lo a b (by rwa [one_apply_ne fun x => e (congrArg _ x)])).1
  have upp : M u r.1 r.1 = 1 := by rw [mem_N.1 hu.1 _ _ le_rfl, one_apply_eq]
  have Tq : M T r.q r.1 = 0 ∨ ‖M T r.q r.1‖ = residueCardAbove v ^ (-j) := by
    rcases t.2 r.q r.1 with e | ⟨-, -, e | e⟩ | ⟨x, -, e⟩
    · exact .inl (e.trans (one_apply_ne r.pq.ne'))
    · exact .inr (by rw [e, upp, mul_one, norm_neg, nc])
    · exact .inr (by rw [e, upp, mul_one, norm_star, nc])
    · exact .inr (by rw [e, ← x, upp, mul_one, norm_star, nc])
  have ss : wp v r.s * wp v r.s = 1 := by rw [wp_wp r.sy r.sy, r.ss, wp_one]
  have hb : wp v r.s * (u * T) ∈ UpperTriangularSubgroup₂ n v := mem_B.2 fun a b l => by
    have S : Sg (wp v r.s * (u * T)) r.q r.q := fun b e => by
      rw [wp_mul r.sy, r.s_q]; exact (half (q_mid r) cl).2.1 b e
    by_cases e : r.blk a = r.blk b
    · rcases r.blk_low e l with rfl | rfl
      · exact S b l.ne
      · exact not_not.1 fun z => l.ne' (S.col z)
    · exact mul_mem (s_L r) (mul_mem hu.2.1 TL) a b e
  refine ⟨(wp v r.s * T * wp v r.s)⁻¹, inv_mem (top r h (mem_N.2 fun a b l => not_not.1 fun e => ?_)
    (mul_mem (mul_mem (s_L r) TL) (s_L r)) ?_), wp v r.s * (u * T), hb, fun a l => nu_eq ?_, ?_⟩
  · rw [matrix_reflection_conj_apply] at e
    obtain ⟨x, y⟩ := lo (r.s a) (r.s b) (by simpa [one_apply] using e)
    have := r.blk_flip x.symm y
    rw [r.s_s, r.s_s] at this; exact this.not_ge l
  · rw [matrix_reflection_conj_apply, r.s_p, r.s_q]
    rcases Tq with e | e <;> simp [e, (zpow_pos (residueCardAbove_pos₂ v) _).le]
  · have ne := B_ne hb a
    rw [wp_mul r.sy] at ne ⊢
    by_cases a1 : a = r.1
    · have : M (u * T) r.q r.1 = M T r.q r.1 := by
        rw [M_mul, mul_apply, Finset.sum_eq_single r.q (fun k _ e => ?_) (by simp), mem_N.1 hu.1 _ _ le_rfl,
          one_apply_eq, one_mul]
        by_cases z : r.blk r.q = r.blk k
        · rw [mem_N.1 hu.1 _ _ (r.blk_first (r.blk_q ▸ z.symm)).2, one_apply_ne e.symm, zero_mul]
        · rw [hu.2.1 _ _ z, zero_mul]
      rw [a1, r.s_p, this] at ne ⊢
      simpa [dl, r.pq.ne] using Tq.resolve_left ne
    by_cases a2 : a = r.q
    · rw [a2, r.s_q, (half (q_mid r) cl).1, e0]; simp [dl, r.pq.ne']
    rw [r.blk_one l a1 a2 (r.blk_s a), M_mul, mul_apply, Finset.sum_eq_single a (fun k _ e => by
      rw [hu.2.1 _ _ fun z => e (r.blk_one l a1 a2 z.symm), zero_mul]) (by simp), mem_N.1 hu.1 _ _ le_rfl,
      not_not.1 fun z => (lo a a z).2.false]
    simp [dl, a1, a2]
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right ss]
    simp only [mul_assoc, ss, mul_one]
    rw [← mul_assoc (wp v r.s) (wp v r.s), ss]; group
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
