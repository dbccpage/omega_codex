import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.PoleDivisorDegree

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


theorem max_zero_neg_ne_zero_iff₂ (z : ℤ) : max 0 (-z) ≠ 0 ↔ z < 0 := by
  rcases le_total 0 (-z) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem sigma_fin_ext₂ {α : Type} {n : α → ℕ} (i j : Σ a, Fin (n a)) (h1 : i.1 = j.1)
    (h2 : (i.2 : ℕ) = j.2) : i = j := by
  rcases i with ⟨a, x⟩
  rcases j with ⟨b, y⟩
  simp only at h1 h2
  subst h1
  obtain rfl := Fin.ext h2
  rfl

theorem finsum_pole_order_le_finrank₂ {f : F} (hf : Transcendental k f) [FiniteDimensional k⟮f⟯ F] :
    ∑ᶠ V : Place k F, max 0 (-ord V f) ≤ (Module.finrank k⟮f⟯ F : ℤ) := by
  classical
  set S : Finset (Place k F) := (finite_support_pole_order₃ (k := k) f).toFinset with hS
  have hmemS : ∀ V, V ∈ S ↔ ord V f < 0 := fun V => by
    rw [hS, Set.Finite.mem_toFinset, Function.mem_support]; exact max_zero_neg_ne_zero_iff₂ _
  have hpdS : ∀ V ∈ S, ord V f = -poleDivisor₇ k f V := fun V hV => by
    have := (hmemS V).1 hV
    rw [poleDivisor_apply₅, max_eq_right (by omega)]; ring
  have hs : ∀ (P : Place k F) (j : ℤ), ∃ x : F, ∀ V ∈ S,
      x ≠ 0 ∧ ord V x = if V = P then j else poleDivisor₇ k f V := fun P j => by
    obtain ⟨x, hx⟩ := approx S (fun _ => 0) (fun V => if V = P then j else poleDivisor₇ k f V)
    exact ⟨x, fun V hV => by simpa using hx V hV⟩
  choose sx hsx using hs
  obtain ⟨v, hvdef⟩ : ∃ v : (Σ P : S, Fin (poleDivisor₇ k f P.1).toNat) → F,
      ∀ i, v i = sx i.1.1 ((i.2 : ℕ) : ℤ) := ⟨_, fun _ => rfl⟩
  have hind : LinearIndependent k⟮f⟯ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    have hcoe : ∀ i, c i • v i = (c i : F) * v i := fun i => rfl
    simp only [hcoe] at hc
    have ha : ∀ i, ∃ a : ℤ, (c i : F) ≠ 0 → ∀ V : Place k F, ord V f < 0 →
        ord V (c i) = a * ord V f := fun i => by
      by_cases h : (c i : F) = 0
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨a, ha⟩ := exists_ord_eq_mul_ord_of_mem_adjoin_of_neg (c i).2 h
        exact ⟨a, fun _ => ha⟩
    choose a ha using ha
    set T := Finset.univ.filter (fun i => (c i : F) ≠ 0) with hT
    have hTm : ∀ i, i ∈ T ↔ (c i : F) ≠ 0 := fun i => by simp [hT]
    have hTne : T.Nonempty := ⟨i0, (hTm i0).2 fun h => hi0 (Subtype.ext h)⟩
    obtain ⟨i1, hi1, hmax⟩ := T.exists_max_image a hTne
    set T2 := T.filter (fun i => a i = a i1 ∧ i.1 = i1.1) with hT2
    obtain ⟨i2, hi2, hmin⟩ := T2.exists_min_image (fun i => (i.2 : ℕ))
      ⟨i1, Finset.mem_filter.2 ⟨hi1, rfl, rfl⟩⟩
    obtain ⟨hi2T, hai2, hfst⟩ := Finset.mem_filter.1 hi2
    have hc2 := (hTm i2).1 hi2T
    have hlt2 : ((i2.2 : ℕ) : ℤ) < poleDivisor₇ k f i2.1.1 := by
      have := i2.2.2
      have h0 := poleDivisor_apply_nonneg₂ f i2.1.1
      omega
    set P := i2.1 with hP
    have hPS : P.1 ∈ S := P.2
    have hE := (hmemS _).1 hPS
    have hfP := hpdS _ hPS
    have hord : ∀ i, (c i : F) ≠ 0 → (c i : F) * v i ≠ 0 ∧ ord P.1 ((c i : F) * v i) =
        a i * ord P.1 f + (if P.1 = i.1.1 then ((i.2 : ℕ) : ℤ) else poleDivisor₇ k f P.1) := fun i hi => by
      obtain ⟨h1, h2⟩ := hsx i.1.1 ((i.2 : ℕ) : ℤ) P.1 hPS
      rw [hvdef]
      refine ⟨mul_ne_zero hi h1, ?_⟩
      rw [ord_mul _ hi h1, ha i hi _ hE, h2]
    refine absurd hc (sum_ne_zero_of_ord_strict_min P.1 Finset.univ (fun i => (c i : F) * v i) (Finset.mem_univ i2)
      (hord i2 hc2).1 ?_)
    intro j _ hj
    by_cases hcj : (c j : F) = 0
    · left; simp [hcj]
    right
    have hjT := (hTm j).2 hcj
    rw [(hord i2 hc2).2, (hord j hcj).2, if_pos rfl]
    have haj : a j ≤ a i2 := hai2 ▸ hmax j hjT
    have hEpos : 0 < poleDivisor₇ k f P.1 := by rw [hfP] at hE; omega
    rw [hfP]
    rcases lt_or_eq_of_le haj with hlt | heq
    · have h7 : a j * poleDivisor₇ k f P.1 ≤ (a i2 - 1) * poleDivisor₇ k f P.1 :=
        mul_le_mul_of_nonneg_right (by omega) hEpos.le
      have h8 : (0 : ℤ) ≤ (if P.1 = j.1.1 then ((j.2 : ℕ) : ℤ) else poleDivisor₇ k f P.1) := by
        split_ifs <;> omega
      nlinarith
    · by_cases hPj : P.1 = j.1.1
      · rw [if_pos hPj]
        have hj1 : j.1 = i2.1 := (Subtype.ext hPj).symm
        have hjT2 : j ∈ T2 := Finset.mem_filter.2 ⟨hjT, heq.trans hai2, hj1.trans hfst⟩
        have h9 := hmin j hjT2
        have h10 : (j.2 : ℕ) ≠ (i2.2 : ℕ) := fun h => hj (sigma_fin_ext₂ j i2 hj1 h)
        have h11 : ((i2.2 : ℕ) : ℤ) + 1 ≤ ((j.2 : ℕ) : ℤ) := by omega
        rw [heq]; linarith
      · rw [if_neg hPj, heq]; linarith
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin] at hcard
  have hsum : ∑ᶠ V : Place k F, max 0 (-ord V f) = ∑ V ∈ S, poleDivisor₇ k f V := by
    rw [finsum_eq_sum_of_support_subset _ (s := S) (by rw [hS, Set.Finite.coe_toFinset])]
    rfl
  rw [hsum, ← Finset.sum_coe_sort S]
  have h12 : ∀ P : S, poleDivisor₇ k f P.1 = ((poleDivisor₇ k f P.1).toNat : ℤ) := fun P =>
    (Int.toNat_of_nonneg (poleDivisor_apply_nonneg₂ _ _)).symm
  rw [Finset.sum_congr rfl (fun P _ => h12 P)]
  exact_mod_cast hcard

theorem finrank_eq_deg_poleDivisor₂ {f : F} (hf : Transcendental k f) :
    FiniteDimensional k⟮f⟯ F ∧ (Module.finrank k⟮f⟯ F : ℤ) = deg (poleDivisor₇ k f) := by
  have := finiteDimensional_adjoin_of_transcendental₅ hf
  refine ⟨this, le_antisymm (finrank_le_deg_poleDivisor₂ hf) ?_⟩
  rw [deg_poleDivisor_eq_finsum]; exact finsum_pole_order_le_finrank₂ hf


theorem deg_principal_divisor_eq_zero₃ (f : F) : deg (dv k f) = 0 := by
  by_cases hf : IsAlgebraic k f
  · obtain ⟨c, rfl⟩ := const_of_algebraic hf
    have : dv k (algebraMap k F c) = 0 := Finsupp.ext fun V => by rw [principalDivisor_apply₂, ord_const]; rfl
    rw [this, deg_zero]
  have hi : Transcendental k f⁻¹ := fun h => hf (by simpa using h.inv)
  have e : dv k f = poleDivisor₇ k f⁻¹ - poleDivisor₇ k f := Finsupp.ext fun V => by
    rw [Finsupp.sub_apply, principalDivisor_apply₂, poleDivisor_apply₅, poleDivisor_apply₅, ord_inv]; omega
  have e2 : k⟮f⁻¹⟯ = k⟮f⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact inv_mem (IntermediateField.mem_adjoin_simple_self k f)
    · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k f⁻¹)
  rw [e, deg_sub, ← (finrank_eq_deg_poleDivisor₂ hi).2, ← (finrank_eq_deg_poleDivisor₂ hf).2, e2, sub_self]

theorem deg_nonneg_of_mem {D : Dv k F} {f : F} (h : ∀ V : Place k F, -D V ≤ ord V f) : 0 ≤ deg D := by
  have h0 := divisor_deg_nonneg_of_forall_nonneg (G := D + dv k f) fun V => by
    rw [Finsupp.add_apply, principalDivisor_apply₂]
    linarith [h V]
  rwa [deg_add, deg_principal_divisor_eq_zero₃, add_zero] at h0

theorem dim_riemannRochSpace_eq_zero_of_deg_neg {D : Dv k F} (h : deg D < 0) : dm k (LL D) = 0 := by
  by_contra h0
  obtain ⟨f, -, hf⟩ := (riemannRochDim_pos_iff D).1 (Nat.pos_of_ne_zero h0)
  have := deg_nonneg_of_mem hf
  omega

end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
