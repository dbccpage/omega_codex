import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open R

private theorem exists_forall_dvd_iv_div {ι : Type} [Finite ι] (q : ι → ℚ) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ∣ N → ∀ i, RationalScalarCondition (q i / N) := by
  classical
  haveI := Fintype.ofFinite ι
  refine ⟨∏ i, (q i)⁻¹.den, Finset.prod_pos fun i _ => (q i)⁻¹.den_pos, fun N hN i => ?_⟩
  obtain ⟨k, hk⟩ := (Finset.dvd_prod_of_mem (fun i => (q i)⁻¹.den) (Finset.mem_univ i)).trans hN
  refine ⟨(q i)⁻¹.num * k, ?_⟩
  have h := Rat.mul_den_eq_num (q i)⁻¹
  rw [inv_div, div_eq_mul_inv, hk]
  push_cast
  rw [← h]; ring

private theorem exists_rat_strict_upper_bound_of_finite {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ C : ℚ, ∀ i, q i < C := by
  obtain ⟨C, hC⟩ := (Set.finite_range q).bddAbove
  exact ⟨C + 1, fun i => lt_of_le_of_lt (hC ⟨i, rfl⟩) (lt_add_one C)⟩

theorem rationalGaugeClauseThree_holds : rationalGaugeClauseThree := by
  intro ra fl B s hs I J _ _ _ a α β b ha hb hab
  have hx : a none ≠ 0 := ha none
  obtain ⟨C, hC⟩ := exists_rat_strict_upper_bound_of_finite (ι := J ⊕ J × J)
    (Sum.elim (fun j => - α j) fun p => (β p.1 + β p.2) / (2 * a none))
  have hA : ∀ j, 0 < α j + C := fun j => by
    have := hC (.inl j); simp only [Sum.elim_inl] at this; linarith
  have hB : ∀ j l, (β j - C * a none) + (β l - C * a none) ≠ 0 := fun j l h => by
    have h1 := hC (.inr (j, l))
    simp only [Sum.elim_inr] at h1
    have h2 : (β j + β l) / (2 * a none) = C := by
      field_simp; linarith
    exact h1.ne h2
  let z : J × J → ℚ := fun p =>
    - ((β p.1 - C * a none) + (β p.2 - C * a none)) / ((α p.1 + C) + (α p.2 + C))
  have hz : ∀ j l, ((α j + C) + (α l + C)) * z (j, l)
      + ((β j - C * a none) + (β l - C * a none)) = 0 := fun j l => by
    have : (α j + C) + (α l + C) ≠ 0 := (add_pos (hA j) (hA l)).ne'
    simp only [z]
    rw [mul_div_cancel₀ _ this]; ring
  let T : Set ℚ := Set.range (fun i : I => a (some i)) ∪ Set.range z
  haveI : Finite T := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have hT : ∀ t ∈ T, t ≠ 0 ∧ t ≠ a none := by
    rintro t (⟨i, rfl⟩ | ⟨⟨j, l⟩, rfl⟩)
    · exact ⟨ha _, fun h => by simpa using a.injective h⟩
    · refine ⟨fun h => hB j l ?_, fun h => ?_⟩
      · have := hz j l; rw [h] at this; simpa using this
      · have h1 := hz j l
        rw [h] at h1
        have h2 := hb j
        have h3 := hb l
        rw [hab] at h2 h3
        nlinarith
  let j : I ↪ T := ⟨fun i => ⟨a (some i), Or.inl ⟨i, rfl⟩⟩, fun i i' h => by
    have := a.injective (congrArg Subtype.val h)
    simpa using this⟩
  haveI : Nontrivial T := j.injective.nontrivial
  obtain ⟨N0, hN0, hiv⟩ := exists_forall_dvd_iv_div (ι := J × J ⊕ J × J)
    (Sum.elim (fun p => 3 * ((α p.1 + C) + (α p.2 + C))) fun p => (α p.1 + C) - (α p.2 + C))
  refine ⟨N0, hN0, fun N a' hN hd ha' => ?_⟩
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  let e : Option T ↪ ℚ := ⟨fun o => N * o.elim (a none) Subtype.val, fun o o' h => by
    have h' := mul_left_cancel₀ hN'.ne' h
    rcases o with _ | t <;> rcases o' with _ | t'
    · rfl
    · exact absurd h'.symm (hT _ t'.2).2
    · exact absurd h' (hT _ t.2).2
    · exact congrArg some (Subtype.ext h')⟩
  have e0 : e none = N * a none := rfl
  have e1 : ∀ t : T, e (some t) = N * t.1 := fun _ => rfl
  have he : ∀ o, e o ≠ 0 := by
    rintro (_ | t)
    · rw [e0]; exact mul_ne_zero hN'.ne' hx
    · rw [e1]; exact mul_ne_zero hN'.ne' (hT _ t.2).1
  have h1 : GaugesKeepFormGraph B (s _ e) (s J b) e (fun j => (α j + C) / N) fun j => β j - C * a none := by
    refine hs.lin T J e _ _ b he (fun j => ?_) (fun j => div_pos (hA j) hN') fun j l => ⟨?_, ?_, ?_⟩
    · rw [e0, hab]; field_simp; ring
    · have := hiv N hd (.inl (j, l))
      simp only [Sum.elim_inl] at this
      convert this using 1; ring
    · have := hiv N hd (.inr (j, l))
      simp only [Sum.elim_inr] at this
      convert this using 1; ring
    · refine ⟨⟨z (j, l), Or.inr ⟨_, rfl⟩⟩, ?_⟩
      rw [e1, ← hz j l]
      field_simp
  have h2 := fl B T I J j _ _ _ e _ _ (hs.gaugeLiesOverOfNeZero _ _ j.optionMap e he) h1
  have h3 : j.optionMap.trans e = a' := by
    ext o
    rw [ha']
    rcases o with _ | i <;> rfl
  rw [h3] at h2
  refine ra B I J _ _ a' a _ _ α β (N : ℚ)⁻¹ 0 1 (C / N) (- (C * a none))
    (inv_ne_zero hN'.ne') one_ne_zero (fun i => ?_) (fun j => ⟨?_, ?_⟩) h2
  · rw [ha']; field_simp; ring
  · ring
  · ring

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
