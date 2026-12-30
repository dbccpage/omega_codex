import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
namespace Comb
open AutomorphicRepresentationsGL Complex

def ends (a : SymmetricPowerDeduction.RI × ℝ) : Multiset ℂ := match a.1 with
  | .inl c => {(a.2 : ℂ) + c.2 * I}
  | .inr c => {(a.2 : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, (a.2 : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2}

theorem exponents_restrict_eq_bind_ends (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : pz (restrictRealParameterToComplex φ) = φ.bind ends := by
  unfold pz restrictRealParameterToComplex
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp [ends]
  · simp [ends, Multiset.insert_eq_cons, sub_eq_add_neg, neg_div]

theorem re_p (x t : ℝ) (n : ℕ) : ((x : ℂ) + t * I + (n : ℂ) / 2).re = x + n / 2 := by simp
theorem re_m (x t : ℝ) (n : ℕ) : ((x : ℂ) + t * I - (n : ℂ) / 2).re = x - n / 2 := by simp
theorem im_p (x t : ℝ) (n : ℕ) : ((x : ℂ) + t * I + (n : ℂ) / 2).im = t := by simp
theorem im_m (x t : ℝ) (n : ℕ) : ((x : ℂ) + t * I - (n : ℂ) / 2).im = t := by simp

theorem mem_p {θ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {k : ℕ+} {t x : ℝ} (h : ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∈ θ) :
    (x : ℂ) + t * I + ((k : ℕ) : ℂ) / 2 ∈ θ.bind ends :=
  Multiset.mem_bind.2 ⟨_, h, by simp [ends]⟩
theorem mem_m {θ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {k : ℕ+} {t x : ℝ} (h : ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∈ θ) :
    (x : ℂ) + t * I - ((k : ℕ) : ℂ) / 2 ∈ θ.bind ends :=
  Multiset.mem_bind.2 ⟨_, h, by simp [ends]⟩

theorem one_le (k : ℕ+) : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.pos

theorem top (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (θ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (hs : ∀ a ∈ θ, |a.2 - c| < 1 / 2)
    (u : ℂ) (hu : u ∈ θ.bind ends) (hb : 1 / 2 ≤ σ * (u.re - c))
    (hm : ∀ v ∈ θ.bind ends, |v.re - c| ≤ |u.re - c|) :
    ∃ (k : ℕ+) (t x : ℝ), ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∈ θ ∧ u.re = x + σ * ((k : ℕ) : ℝ) / 2 ∧
      u.im = t ∧ 0 ≤ σ * (x - c) := by
  obtain ⟨a, ha, hua⟩ := Multiset.mem_bind.1 hu
  have hsa := abs_lt.1 (hs a ha)
  rcases a with ⟨⟨e, t⟩ | ⟨k, t⟩, x⟩
  · have e1 : u = (x : ℂ) + t * I := by simpa [ends] using hua
    subst e1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] at hb
    simp only at hsa
    rcases hσ with rfl | rfl <;> linarith [hsa.1, hsa.2]
  · have hk := one_le k
    simp only at hsa
    have h1 := hm _ (mem_p ha)
    have h2 := hm _ (mem_m ha)
    rw [re_p] at h1
    rw [re_m] at h2
    rcases (by simpa [ends, Multiset.insert_eq_cons] using hua :
      u = (x : ℂ) + t * I + ((k : ℕ) : ℂ) / 2 ∨ u = (x : ℂ) + t * I - ((k : ℕ) : ℂ) / 2) with e1 | e1
    · subst e1
      rw [re_p] at hb h1 h2
      rcases hσ with rfl | rfl
      · refine ⟨k, t, x, ha, by rw [re_p]; ring, im_p _ _ _, ?_⟩
        rw [abs_of_pos (a := x + ((k : ℕ) : ℝ) / 2 - c) (by linarith)] at h2
        linarith [neg_le_abs (x - ((k : ℕ) : ℝ) / 2 - c)]
      · exfalso; linarith [hsa.1, hsa.2]
    · subst e1
      rw [re_m] at hb h1 h2
      rcases hσ with rfl | rfl
      · exfalso; linarith [hsa.1, hsa.2]
      · refine ⟨k, t, x, ha, by rw [re_m]; ring, im_m _ _ _, ?_⟩
        rw [abs_of_neg (a := x - ((k : ℕ) : ℝ) / 2 - c) (by linarith)] at h1
        linarith [le_abs_self (x + ((k : ℕ) : ℝ) / 2 - c)]

theorem same (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (k k' : ℕ+) (x x' r : ℝ)
    (e : r = x + σ * ((k : ℕ) : ℝ) / 2) (e' : r = x' + σ * ((k' : ℕ) : ℝ) / 2)
    (b : 0 ≤ σ * (x - c)) (b' : 0 ≤ σ * (x' - c)) (s : |x - c| < 1 / 2) (s' : |x' - c| < 1 / 2) :
    k = k' ∧ x = x' := by
  have s := abs_lt.1 s
  have s' := abs_lt.1 s'
  have l1 : ((k : ℕ) : ℝ) < ((k' : ℕ) : ℝ) + 1 := by
    rcases hσ with rfl | rfl <;> linarith [s.1, s.2, s'.1, s'.2]
  have l2 : ((k' : ℕ) : ℝ) < ((k : ℕ) : ℝ) + 1 := by
    rcases hσ with rfl | rfl <;> linarith [s.1, s.2, s'.1, s'.2]
  have l1 : (k : ℕ) < (k' : ℕ) + 1 := by exact_mod_cast l1
  have l2 : (k' : ℕ) < (k : ℕ) + 1 := by exact_mod_cast l2
  have hk : k = k' := PNat.eq (by omega)
  subst hk
  exact ⟨rfl, by linarith⟩

theorem far (c : ℝ) (θ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (k : ℕ+) (t x : ℝ) (h : ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∈ θ) :
    ∃ v ∈ θ.bind ends, 1 / 2 ≤ |v.re - c| := by
  have hk := one_le k
  rcases le_total c x with l | l
  · refine ⟨_, mem_p h, ?_⟩
    rw [re_p]
    linarith [le_abs_self (x + ((k : ℕ) : ℝ) / 2 - c)]
  · refine ⟨_, mem_m h, ?_⟩
    rw [re_m]
    linarith [neg_le_abs (x - ((k : ℕ) : ℝ) / 2 - c)]

theorem common (c : ℝ) (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (s : ∀ a ∈ φ, |a.2 - c| < 1 / 2)
    (s' : ∀ a ∈ ψ, |a.2 - c| < 1 / 2) (hM : φ.bind ends = ψ.bind ends) (k : ℕ+) (t x : ℝ)
    (h : ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∈ φ) : ∃ a, a ∈ φ ∧ a ∈ ψ := by
  obtain ⟨v, hv, hvb⟩ := far c φ k t x h
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (φ.bind ends).toFinset (fun v => |v.re - c|)
    ⟨v, Multiset.mem_toFinset.2 hv⟩
  have hu := Multiset.mem_toFinset.1 hu
  have hm : ∀ w ∈ φ.bind ends, |w.re - c| ≤ |u.re - c| := fun w hw => hmax w (Multiset.mem_toFinset.2 hw)
  have hb : 1 / 2 ≤ |u.re - c| := hvb.trans (hm v hv)
  obtain ⟨σ, hσ, hbσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 1 / 2 ≤ σ * (u.re - c) := by
    rcases le_total 0 (u.re - c) with l | l
    · rw [abs_of_nonneg l] at hb
      exact ⟨1, .inl rfl, by linarith⟩
    · rw [abs_of_nonpos l] at hb
      exact ⟨-1, .inr rfl, by linarith⟩
  obtain ⟨k1, t1, x1, m1, r1, i1, p1⟩ := top c σ hσ φ s u hu hbσ hm
  obtain ⟨k2, t2, x2, m2, r2, i2, p2⟩ := top c σ hσ ψ s' u (hM ▸ hu) hbσ (hM ▸ hm)
  obtain ⟨rfl, rfl⟩ := same c σ hσ k1 k2 x1 x2 _ r1 r2 p1 p2 (s _ m1) (s' _ m2)
  obtain rfl : t1 = t2 := i1.symm.trans i2
  exact ⟨_, m1, m2⟩

theorem poleCount_cons (a : SymmetricPowerDeduction.RI × ℝ) (θ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (z : ℂ) :
    ArchimedeanBaseChange.InducingCharacterParityCount (a ::ₘ θ) z = ArchimedeanBaseChange.InducingCharacterParityCount {a} z + ArchimedeanBaseChange.InducingCharacterParityCount θ z := by
  simp [ArchimedeanBaseChange.InducingCharacterParityCount]

theorem poleCount_singleton_inl (e e' : Bool) (t t' x x' : ℝ) (hx : |x' - x| < 1) :
    ArchimedeanBaseChange.InducingCharacterParityCount {((.inl (e', t'), x') : SymmetricPowerDeduction.RI × ℝ)} ((x : ℂ) + t * I + (e.toNat : ℕ)) =
      if ((.inl (e', t'), x') : SymmetricPowerDeduction.RI × ℝ) = (.inl (e, t), x) then 1 else 0 := by
  by_cases q : ((.inl (e', t'), x') : SymmetricPowerDeduction.RI × ℝ) = (.inl (e, t), x)
  · rw [if_pos q, q]
    simp only [ArchimedeanBaseChange.InducingCharacterParityCount, Multiset.map_singleton, Multiset.sum_singleton]
    rw [if_pos ⟨0, by simp⟩]
  · rw [if_neg q]
    simp only [ArchimedeanBaseChange.InducingCharacterParityCount, Multiset.map_singleton, Multiset.sum_singleton]
    rw [if_neg]
    rintro ⟨m, hm⟩
    apply q
    have r := congrArg Complex.re hm
    have i := congrArg Complex.im hm
    simp at r i
    have hx := abs_lt.1 hx
    have l1 : ((-1 : ℤ) : ℝ) < (((e.toNat : ℤ) - e'.toNat + 2 * m : ℤ) : ℝ) := by push_cast; linarith [hx.1]
    have l2 : (((e.toNat : ℤ) - e'.toNat + 2 * m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hx.2]
    have l1 := Int.cast_lt.1 l1
    have l2 := Int.cast_lt.1 l2
    have j : (e.toNat : ℤ) - e'.toNat + 2 * m = 0 := by omega
    have j' : (((e.toNat : ℤ) - e'.toNat + 2 * m : ℤ) : ℝ) = 0 := by rw [j]; simp
    push_cast at j'
    have hxx : x' = x := by linarith
    have hee : e' = e := by
      cases e <;> cases e' <;> simp at j ⊢ <;> omega
    subst hxx hee i
    rfl

theorem cnt (c : ℝ) (e : Bool) (t x : ℝ) (hx : |x - c| < 1 / 2) (θ : Multiset (SymmetricPowerDeduction.RI × ℝ))
    (s : ∀ a ∈ θ, |a.2 - c| < 1 / 2) (hi : ∀ (k : ℕ+) (t x : ℝ), ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∉ θ) :
    ArchimedeanBaseChange.InducingCharacterParityCount θ ((x : ℂ) + t * I + (e.toNat : ℕ)) = θ.count (.inl (e, t), x) := by
  induction θ using Multiset.induction_on with
  | empty => simp [ArchimedeanBaseChange.InducingCharacterParityCount]
  | cons b θ ih =>
    rw [poleCount_cons, Multiset.count_cons, ih (fun a ha => s a (Multiset.mem_cons_of_mem ha))
      (fun k t x h => hi k t x (Multiset.mem_cons_of_mem h)), add_comm]
    congr 1
    rcases b with ⟨⟨e', t'⟩ | ⟨k', t'⟩, x'⟩
    · have h1 := abs_lt.1 hx
      have h2 := abs_lt.1 (s _ (Multiset.mem_cons_self _ _))
      simp only at h2
      rw [poleCount_singleton_inl _ _ _ _ _ _ (abs_lt.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩)]
      simp only [eq_comm]
    · exact absurd (Multiset.mem_cons_self _ _) (hi k' t' x')

theorem chars (c : ℝ) (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (s : ∀ a ∈ φ, |a.2 - c| < 1 / 2)
    (s' : ∀ a ∈ ψ, |a.2 - c| < 1 / 2)
    (hi : ∀ (k : ℕ+) (t x : ℝ), ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∉ φ)
    (hi' : ∀ (k : ℕ+) (t x : ℝ), ((.inr (k, t), x) : SymmetricPowerDeduction.RI × ℝ) ∉ ψ)
    (hP : ∀ z, ArchimedeanBaseChange.InducingCharacterParityCount φ z = ArchimedeanBaseChange.InducingCharacterParityCount ψ z) : φ = ψ := by
  refine Multiset.ext.2 fun a => ?_
  by_cases m : a ∈ φ ∨ a ∈ ψ
  · rcases a with ⟨⟨e, t⟩ | ⟨k, t⟩, x⟩
    · have hx : |x - c| < 1 / 2 := by
        rcases m with m | m
        · exact s _ m
        · exact s' _ m
      rw [← cnt c e t x hx φ s hi, ← cnt c e t x hx ψ s' hi', hP]
    · rcases m with m | m
      · exact absurd m (hi k t x)
      · exact absurd m (hi' k t x)
  · rw [not_or] at m
    rw [Multiset.count_eq_zero.2 m.1, Multiset.count_eq_zero.2 m.2]

theorem main (c : ℝ) (n : ℕ) : ∀ (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)), φ.card = n → (∀ a ∈ φ, |a.2 - c| < 1 / 2) →
    (∀ a ∈ ψ, |a.2 - c| < 1 / 2) → φ.bind ends = ψ.bind ends → (∀ z, ArchimedeanBaseChange.InducingCharacterParityCount φ z = ArchimedeanBaseChange.InducingCharacterParityCount ψ z) → φ = ψ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ ψ hn s s' hM hP
    by_cases hc : ∃ a, a ∈ φ ∧ a ∈ ψ
    · obtain ⟨a, h1, h2⟩ := hc
      obtain ⟨φ', rfl⟩ := Multiset.exists_cons_of_mem h1
      obtain ⟨ψ', rfl⟩ := Multiset.exists_cons_of_mem h2
      rw [Multiset.card_cons] at hn
      rw [ih φ'.card (by omega) φ' ψ' rfl (fun b hb => s b (Multiset.mem_cons_of_mem hb))
        (fun b hb => s' b (Multiset.mem_cons_of_mem hb)) ?_ ?_]
      · simpa using hM
      · intro z
        have := hP z
        rw [poleCount_cons, poleCount_cons a ψ'] at this
        omega
    · refine chars c φ ψ s s' (fun k t x h => hc ?_) (fun k t x h => hc ?_) hP
      · exact common c φ ψ s s' hM k t x h
      · obtain ⟨a, h1, h2⟩ := common c ψ φ s' s hM.symm k t x h
        exact ⟨a, h2, h1⟩

end Comb

theorem comb : InducedModule.Comb := by
  intro c φ ψ h hp hP
  rw [Comb.exponents_restrict_eq_bind_ends, Comb.exponents_restrict_eq_bind_ends] at hp
  exact Comb.main c _ φ ψ rfl (fun a ha => h a (Multiset.mem_add.2 (.inl ha)))
    (fun a ha => h a (Multiset.mem_add.2 (.inr ha))) hp hP

end InducedModule
