module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Expansion
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Product
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Product

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex

variable {g M : ℕ}

private theorem abs_le_exponentTrace {m : SiegelIndex g → ℤ} (hm : IsAdmissibleExponent m) (p : SiegelIndex g) :
    |m p| ≤ exponentTrace m := by
  have hdiag : ∀ j, 0 ≤ m (diagIndex j) := fun j => by
    have h := hm (diagIndex j)
    change 2 * |m (diagIndex j)| ≤ m (diagIndex j) + m (diagIndex j) at h
    linarith [abs_nonneg (m (diagIndex j)), le_abs_self (m (diagIndex j))]
  have hle : ∀ j, m (diagIndex j) ≤ exponentTrace m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagIndex k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem exponentTrace_add (m m' : SiegelIndex g → ℤ) :
    exponentTrace (m + m') = exponentTrace m + exponentTrace m' := by
  simp [exponentTrace, Finset.sum_add_distrib]

private theorem seriesTerm_add (d d' : ℕ) (m m' : SiegelIndex g → ℤ) (x : BaseIndex g → ℂ) :
    seriesTerm M (d + d') (m + m') x = seriesTerm M d m x * seriesTerm M d' m' x := by
  simp only [seriesTerm, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem seriesCoeff_mul (hM : 0 < M) {F G : BaseRing g} {d d' : ℕ} (hF : IsThetaSeries ⊤ M F)
    (hG : IsThetaSeries ⊤ M G) (hdF : IsFormOfDegree d F) (hdG : IsFormOfDegree d' G) (m : SiegelIndex g → ℤ)
    (s : Finset (SiegelIndex g → ℤ))
    (hs : ∀ m₁, IsAdmissibleExponent m₁ → IsAdmissibleExponent (m - m₁) → m₁ ∈ s) :
    seriesCoeff M (d + d') m (F * G) = ∑ m₁ ∈ s, seriesCoeff M d m₁ F * seriesCoeff M d' (m - m₁) G := by
  let T : Set ((ℕ × (SiegelIndex g → ℤ)) × (ℕ × (SiegelIndex g → ℤ))) :=
    {p | IsAdmissibleExponent p.1.2 ∧ IsAdmissibleExponent p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ exponentTrace (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have hbox := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : SiegelIndex g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((hbox.prod hbox).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := exponentTrace_nonneg h₁
    have t₂ := exponentTrace_nonneg h₂
    rw [exponentTrace_add] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((abs_le_exponentTrace h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((abs_le_exponentTrace h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : baseOpen g,
      HasSum (fun i : T => seriesCoeff M i.1.1.1 i.1.1.2 F * seriesCoeff M i.1.2.1 i.1.2.2 G *
        seriesTerm M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖seriesCoeff M i.1.1.1 i.1.1.2 F * seriesCoeff M i.1.2.1 i.1.2.2 G *
        seriesTerm M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨hFx, hFn⟩ := hF.hasSum_seriesCoeff hM x
    obtain ⟨hGx, hGn⟩ := hG.hasSum_seriesCoeff hM x
    let fF : ℕ × (SiegelIndex g → ℤ) → ℂ := fun q => seriesCoeff M q.1 q.2 F * seriesTerm M q.1 q.2 x.1
    let gG : ℕ × (SiegelIndex g → ℤ) → ℂ := fun q => seriesCoeff M q.1 q.2 G * seriesTerm M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (SiegelIndex g → ℤ)) × (ℕ × (SiegelIndex g → ℤ)) => fF p.1 * gG p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := fF) (g := gG) hFx hGx (summable_mul_of_summable_norm (f := fF) (g := gG) hFn hGn)
    have hnorm : Summable fun p : (ℕ × (SiegelIndex g → ℤ)) × (ℕ × (SiegelIndex g → ℤ)) => ‖fF p.1 * gG p.2‖ :=
      Summable.mul_norm (f := fF) (g := gG) hFn hGn
    have hsupp : Function.support
        (fun p : (ℕ × (SiegelIndex g → ℤ)) × (ℕ × (SiegelIndex g → ℤ)) => fF p.1 * gG p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change seriesCoeff M p.1.1 p.1.2 F * seriesTerm M p.1.1 p.1.2 x.1 * gG p.2 = 0
        rw [hF.seriesCoeff_eq_zero_of_not_admissible hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change fF p.1 * (seriesCoeff M p.2.1 p.2.2 G * seriesTerm M p.2.1 p.2.2 x.1) = 0
        rw [hG.seriesCoeff_eq_zero_of_not_admissible hM _ h, zero_mul, mul_zero]
    have hterm : ∀ i : T, seriesCoeff M i.1.1.1 i.1.1.2 F * seriesCoeff M i.1.2.1 i.1.2.2 G *
        seriesTerm M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = fF i.1.1 * gG i.1.2 := by
      intro i
      simp only [fF, gG]
      rw [seriesTerm_add]
      ring
    have hv : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [hterm, hv]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [seriesCoeff_eq_tsum (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (SiegelIndex g → ℤ)) × (ℕ × (SiegelIndex g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      seriesCoeff M p.1.1 p.1.2 F * seriesCoeff M p.2.1 p.2.2 G else 0
  have hsuppf : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.seriesCoeff_eq_zero_of_not_admissible hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.seriesCoeff_eq_zero_of_not_admissible hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : IsAdmissibleExponent m₁
          · by_cases a₂ : IsAdmissibleExponent m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.seriesCoeff_eq_zero_of_not_admissible hM _ a₂, mul_zero]
          · rw [hF.seriesCoeff_eq_zero_of_not_admissible hM _ a₁, zero_mul]
        · rw [seriesCoeff_eq_zero_of_isFormOfDegree hM hG hdG h₂, mul_zero]
      · rw [seriesCoeff_eq_zero_of_isFormOfDegree hM hF hdF h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          seriesCoeff M i.1.1.1 i.1.1.2 F * seriesCoeff M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset hsuppf
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end AbcNumberFields.ThetaHeights.Relations
