import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Statement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnlinkedMultisetUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

lemma realDegree_complex : dd ℂ = 2 := Complex.finrank_real_complex
lemma holomorphicExponent_complex_eq (x : CharacterEntry) : rA ℂ x = x.2 + (x.1 : ℂ) / 2 := by unfold rA; rw [realDegree_complex]; push_cast; ring
lemma antiholomorphicExponent_complex_eq (x : CharacterEntry) : rB ℂ x = x.2 - (x.1 : ℂ) / 2 := by unfold rB; rw [realDegree_complex]; push_cast; ring

def IsPositiveNatCast (u : ℂ) : Prop := ∃ k : ℕ, 0 < k ∧ u = (k : ℂ)

lemma exponent_ext {x y : CharacterEntry} (h1 : rA ℂ x = rA ℂ y) (h2 : rB ℂ x = rB ℂ y) : x = y := by
  rw [holomorphicExponent_complex_eq, holomorphicExponent_complex_eq] at h1
  rw [antiholomorphicExponent_complex_eq, antiholomorphicExponent_complex_eq] at h2
  have e1 : (x.1 : ℂ) = y.1 := by linear_combination h1 - h2
  have e2 : x.2 = y.2 := by linear_combination (h1 + h2) / 2
  exact Prod.ext (by exact_mod_cast e1) e2

lemma lt_of {x y : CharacterEntry} (h1 : IsPositiveNatCast (rA ℂ x - rA ℂ y)) (h2 : IsPositiveNatCast (rB ℂ x - rB ℂ y)) : IsLinkedBelow ℂ y x := by
  obtain ⟨p, hp, e1⟩ := h1
  obtain ⟨q, hq, e2⟩ := h2
  rw [holomorphicExponent_complex_eq, holomorphicExponent_complex_eq] at e1
  rw [antiholomorphicExponent_complex_eq, antiholomorphicExponent_complex_eq] at e2
  have i1 : ((y.1 - x.1 : ℤ) : ℂ) = ((q : ℤ) - (p : ℤ) : ℤ) := by push_cast; linear_combination e2 - e1
  have i1' : y.1 - x.1 = (q : ℤ) - p := by exact_mod_cast i1
  have i2 : y.2 - x.2 = -((p : ℂ) + q) / 2 := by linear_combination -(e1 + e2) / 2
  unfold IsLinkedBelow iL
  have hd : ¬ dd ℂ = 1 := by rw [realDegree_complex]; norm_num
  rw [if_neg hd, inv_eq_zero]
  unfold wt
  rw [if_neg hd]
  have hs : ∃ m : ℕ, (y - x + ((0, 1) : CharacterEntry)).2 + (((y - x + ((0, 1) : CharacterEntry)).1.natAbs : ℕ) : ℂ) / 2 = -(m : ℂ) := by
    have f1 : (y - x + ((0, 1) : CharacterEntry)).1 = (q : ℤ) - p := by
      show y.1 - x.1 + 0 = _
      rw [add_zero, i1']
    have f2 : (y - x + ((0, 1) : CharacterEntry)).2 = -((p : ℂ) + q) / 2 + 1 := by
      show y.2 - x.2 + 1 = _
      rw [i2]
    rw [f1, f2]
    rcases le_total p q with h | h
    · refine ⟨p - 1, ?_⟩
      have : (((q : ℤ) - p).natAbs : ℂ) = (q : ℂ) - p := by
        have h' : ((q : ℤ) - p).natAbs = q - p := by omega
        rw [h', Nat.cast_sub h]
      rw [this, Nat.cast_sub hp]; push_cast; ring
    · refine ⟨q - 1, ?_⟩
      have : (((q : ℤ) - p).natAbs : ℂ) = (p : ℂ) - q := by
        have h' : ((q : ℤ) - p).natAbs = p - q := by omega
        rw [h', Nat.cast_sub h]
      rw [this, Nat.cast_sub hq]; push_cast; ring
  obtain ⟨m, hm⟩ := hs
  rw [hm, Complex.Gammaℂ_def, Complex.Gamma_neg_nat_eq_zero, mul_zero]

lemma int_cases (j : ℤ) : IsPositiveNatCast (j : ℂ) ∨ j = 0 ∨ IsPositiveNatCast (-(j : ℂ)) := by
  rcases lt_trichotomy j 0 with h | h | h
  · exact Or.inr (Or.inr ⟨(-j).toNat, by omega, by
      have : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega)
      have h2 : (((-j).toNat : ℤ) : ℂ) = ((-j : ℤ) : ℂ) := by rw [this]
      push_cast at h2
      exact h2.symm⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl ⟨j.toNat, by omega, by
      have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have h2 : ((j.toNat : ℤ) : ℂ) = (j : ℂ) := by rw [this]
      push_cast at h2
      exact h2.symm⟩

lemma re_pos_of_Pz {u : ℂ} (h : IsPositiveNatCast u) : 0 < u.re := by
  obtain ⟨k, hk, rfl⟩ := h
  simpa using hk

theorem pick (Φ : Multiset CharacterEntry) (a : ℂ) (ha : a ∈ Φ.map (rA ℂ)) (hmax : ∀ y ∈ Φ, (rA ℂ y).re ≤ a.re) (hn : ∀ x ∈ Φ, ∀ y ∈ Φ, ¬ IsLinkedBelow ℂ x y) :
    ∃ x ∈ Φ, rA ℂ x = a ∧ ∀ y ∈ Φ, ¬ IsPositiveNatCast (rB ℂ x - rB ℂ y) := by
  obtain ⟨x₁, hx₁, e₁⟩ := Multiset.mem_map.mp ha
  have hne : (Φ.toFinset.filter fun y => rA ℂ y = a).Nonempty := ⟨x₁, by simp [hx₁, e₁]⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun y => (rB ℂ y).re) hne
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hx hmin
  refine ⟨x, hx.1, hx.2, fun y hy hP => ?_⟩
  have hj : rA ℂ x - rA ℂ y = ((x.1 - y.1 : ℤ) : ℂ) + (rB ℂ x - rB ℂ y) := by
    rw [holomorphicExponent_complex_eq, holomorphicExponent_complex_eq, antiholomorphicExponent_complex_eq, antiholomorphicExponent_complex_eq]; push_cast; ring
  obtain ⟨k, hk, ek⟩ := hP
  have hj' : rA ℂ x - rA ℂ y = ((x.1 - y.1 + k : ℤ) : ℂ) := by rw [hj, ek]; push_cast; ring
  rcases int_cases (x.1 - y.1 + k) with h | h | h
  · exact hn y hy x hx.1 (lt_of (by rw [hj']; exact h) ⟨k, hk, ek⟩)
  · have e : rA ℂ y = a := by
      rw [h] at hj'
      rw [← hx.2]
      have : rA ℂ x - rA ℂ y = 0 := by rw [hj']; simp
      exact (sub_eq_zero.mp this).symm
    have h1 := hmin y ⟨hy, e⟩
    have h2 : 0 < (rB ℂ x - rB ℂ y).re := re_pos_of_Pz ⟨k, hk, ek⟩
    rw [Complex.sub_re] at h2
    linarith
  · have h1 := re_pos_of_Pz h
    rw [← hj', hx.2] at h1
    have h2 := hmax y hy
    simp only [Complex.neg_re, Complex.sub_re] at h1
    linarith

theorem uniq : ∀ (k : ℕ) (Φ Φ' : Multiset CharacterEntry), Multiset.card Φ = k → Φ.map (rA ℂ) = Φ'.map (rA ℂ) → Φ.map (rB ℂ) = Φ'.map (rB ℂ) →
    (∀ x ∈ Φ, ∀ y ∈ Φ, ¬ IsLinkedBelow ℂ x y) → (∀ x ∈ Φ', ∀ y ∈ Φ', ¬ IsLinkedBelow ℂ x y) → Φ = Φ' := by
  intro k
  induction k with
  | zero =>
    intro Φ Φ' hc hA _ _ _
    have h0 : Φ = 0 := Multiset.card_eq_zero.mp hc
    have : Multiset.card Φ' = 0 := by
      have := congrArg Multiset.card hA
      rw [Multiset.card_map, Multiset.card_map, hc] at this
      exact this.symm
    rw [h0, Multiset.card_eq_zero.mp this]
  | succ k ih =>
    intro Φ Φ' hc hA hB hn hn'
    have hne : Φ.toFinset.Nonempty := by
      have : Φ ≠ 0 := fun h => by rw [h] at hc; simp at hc
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero this
      exact ⟨x, by simpa using hx⟩
    obtain ⟨x₁, hx₁, hmax⟩ := Finset.exists_max_image _ (fun y => (rA ℂ y).re) hne
    simp only [Multiset.mem_toFinset] at hx₁ hmax
    set a := rA ℂ x₁ with ha
    have hmax' : ∀ y ∈ Φ', (rA ℂ y).re ≤ a.re := by
      intro y hy
      have : rA ℂ y ∈ Φ.map (rA ℂ) := by rw [hA]; exact Multiset.mem_map_of_mem _ hy
      obtain ⟨y₀, hy₀, e⟩ := Multiset.mem_map.mp this
      rw [← e]; exact hmax y₀ hy₀
    obtain ⟨x, hx, ex, hxm⟩ := pick Φ a (Multiset.mem_map_of_mem _ hx₁) hmax hn
    obtain ⟨x', hx', ex', hxm'⟩ := pick Φ' a (by rw [← hA]; exact Multiset.mem_map_of_mem _ hx₁) hmax' hn'
    have n1 : ¬ IsPositiveNatCast (rB ℂ x' - rB ℂ x) := by
      have : rB ℂ x ∈ Φ'.map (rB ℂ) := by rw [← hB]; exact Multiset.mem_map_of_mem _ hx
      obtain ⟨y, hy, e⟩ := Multiset.mem_map.mp this
      rw [← e]; exact hxm' y hy
    have n2 : ¬ IsPositiveNatCast (rB ℂ x - rB ℂ x') := by
      have : rB ℂ x' ∈ Φ.map (rB ℂ) := by rw [hB]; exact Multiset.mem_map_of_mem _ hx'
      obtain ⟨y, hy, e⟩ := Multiset.mem_map.mp this
      rw [← e]; exact hxm y hy
    have hj : rB ℂ x - rB ℂ x' = ((x'.1 - x.1 : ℤ) : ℂ) := by
      have e : rA ℂ x = rA ℂ x' := by rw [ex, ex']
      rw [holomorphicExponent_complex_eq, holomorphicExponent_complex_eq] at e
      rw [antiholomorphicExponent_complex_eq, antiholomorphicExponent_complex_eq]; push_cast; linear_combination e
    have hxx : x = x' := by
      refine exponent_ext (by rw [ex, ex']) ?_
      rcases int_cases (x'.1 - x.1) with h | h | h
      · exact absurd (by rw [hj]; exact h) n2
      · rw [h] at hj; simpa [sub_eq_zero] using hj
      · exact absurd (by rw [← neg_sub, hj]; exact h) n1
    subst hxx
    have hAe : (Φ.erase x).map (rA ℂ) = (Φ'.erase x).map (rA ℂ) := by
      have h1 := hA
      rw [← Multiset.cons_erase hx, ← Multiset.cons_erase hx', Multiset.map_cons, Multiset.map_cons] at h1
      exact (Multiset.cons_inj_right _).mp h1
    have hBe : (Φ.erase x).map (rB ℂ) = (Φ'.erase x).map (rB ℂ) := by
      have h1 := hB
      rw [← Multiset.cons_erase hx, ← Multiset.cons_erase hx', Multiset.map_cons, Multiset.map_cons] at h1
      exact (Multiset.cons_inj_right _).mp h1
    have := ih (Φ.erase x) (Φ'.erase x) (by rw [Multiset.card_erase_of_mem hx, hc]; rfl) hAe hBe
      (fun u hu v hv => hn u (Multiset.mem_of_mem_erase hu) v (Multiset.mem_of_mem_erase hv))
      (fun u hu v hv => hn' u (Multiset.mem_of_mem_erase hu) v (Multiset.mem_of_mem_erase hv))
    rw [← Multiset.cons_erase hx, ← Multiset.cons_erase hx', this]

theorem main : ArchimedeanWhittaker.UnlinkedRearrangementUnique := by
  intro L Φ Φ' h h'
  exact uniq _ Φ Φ' rfl (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm) h.2.2 h'.2.2

end GeneralLinearForms.Proofs₂.UnlinkedMultisetUniqueness
