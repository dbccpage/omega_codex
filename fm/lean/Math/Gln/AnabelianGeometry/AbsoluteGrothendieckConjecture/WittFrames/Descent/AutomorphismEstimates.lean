import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.WittFrames.De
noncomputable section
open AbsoluteGrothendieck.WittFrames

theorem norm_sub_le_max_of_ultrametric₃ {K : Type} [NormedField K] [IsUltrametricDist K] (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_sub_eq_max_of_norm_ne {K : Type} [NormedField K] [IsUltrametricDist K] {x y : K} (h : ‖x‖ ≠ ‖y‖) :
    ‖x - y‖ = max ‖x‖ ‖y‖ := by
  have h' : ‖x‖ ≠ ‖-y‖ := by rwa [norm_neg]
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'

theorem isometricAutomorphismMovesPoint_of_factorisation (hF : FactorisationProperty) (hE : ExtensionStatement) : IsometricAutomorphismMovesPoint := by
  intro E _ _ K _ j y y' hB hR hy
  have := hB.ultra; have := hB.completeSpace₂; have := hB.alg
  let φ : Polynomial E →+* K × K :=
    RingHom.prod (Polynomial.eval₂RingHom j y) (Polynomial.eval₂RingHom j y')
  have hφ : ∀ P : Polynomial E, φ P = (P.eval₂ j y, P.eval₂ j y') := fun P => rfl
  have hG1 : ∀ x : K × K, x ∈ φ.range → ‖x.1‖ = ‖x.2‖ := by
    rintro x ⟨P, rfl⟩
    rw [hφ]
    exact hF E K K j j y y' (fun _ => rfl) hy P
  have hG2 : ∀ z : K, ‖z‖ ≤ 1 → ∃ x : K × K, x ∈ φ.range ∧ ‖z - x.1‖ < 1 := by
    intro z hz
    obtain ⟨a, ha⟩ := hR z hz
    exact ⟨φ (Polynomial.C a), ⟨_, rfl⟩, by simpa [hφ] using ha⟩
  obtain ⟨i, hi, hG⟩ := hE K K φ.range hB hG1 hG2
  refine ⟨i, ⟨hi, fun a => ?_⟩, ?_⟩
  · have := hG (φ (Polynomial.C a)) ⟨_, rfl⟩
    simpa [hφ] using this
  · have := hG (φ Polynomial.X) ⟨_, rfl⟩
    simpa [hφ] using this

theorem exists_kappa {E : Type} [Field E] [IsAlgClosed E] {K : Type} [NormedField K]
    [IsUltrametricDist K] (j : E →+* K) (hR : ResOnto j) (T : Finset K) :
    ∃ κ : E, ‖j κ‖ = 1 ∧ ∀ t ∈ T, 1 ≤ ‖j κ - t‖ := by
  classical
  let a : K → E := fun t => if h : ‖t‖ ≤ 1 then (hR t h).choose else 0
  have ha1 : ∀ t : K, ‖j (a t)‖ ≤ 1 := by
    intro t
    by_cases h : ‖t‖ ≤ 1
    · have hc := (hR t h).choose_spec
      simp only [a, dif_pos h]
      calc ‖j (hR t h).choose‖ = ‖t - (t - j (hR t h).choose)‖ := by rw [sub_sub_cancel]
        _ ≤ max ‖t‖ ‖t - j (hR t h).choose‖ := norm_sub_le_max_of_ultrametric₃ _ _
        _ ≤ 1 := max_le h hc.le
    · simp [a, dif_neg h]
  have ha2 : ∀ t : K, ‖t‖ ≤ 1 → ‖t - j (a t)‖ < 1 := by
    intro t h
    simp only [a, dif_pos h]
    exact (hR t h).choose_spec
  let Q : Polynomial E := Polynomial.X * ∏ t ∈ T, (Polynomial.X - Polynomial.C (a t))
  have hQm : Q.Monic :=
    Polynomial.monic_X.mul (Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _)
  have hQ0 : 0 < Q.degree := Polynomial.degree_pos_of_root (a := 0) hQm.ne_zero (by simp [Q])
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_root (Q - Polynomial.C 1)
    (by rw [Polynomial.degree_sub_C hQ0]; exact hQ0.ne')
  have hQκ : Q.eval κ = 1 := by
    have h0 := hκ
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h0
    exact h0
  have hev : j κ * ∏ t ∈ T, (j κ - j (a t)) = 1 := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C] at hQκ
    have h1 := congrArg j hQκ
    rw [map_mul, map_prod, map_one] at h1
    simpa [map_sub] using h1
  have hn : ‖j κ‖ * ∏ t ∈ T, ‖j κ - j (a t)‖ = 1 := by
    rw [← norm_prod, ← norm_mul, hev, norm_one]
  have hs : ‖j κ‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hf : ∀ t ∈ T, 1 ≤ ‖j κ - j (a t)‖ := by
      intro t _
      have h2 : ‖j κ‖ ≤ max ‖j κ - j (a t)‖ ‖j (a t)‖ := by
        calc ‖j κ‖ = ‖(j κ - j (a t)) + j (a t)‖ := by rw [sub_add_cancel]
          _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
      rcases le_max_iff.1 h2 with h3 | h3
      · linarith
      · linarith [ha1 t]
    have hp : 1 ≤ ∏ t ∈ T, ‖j κ - j (a t)‖ := Finset.one_le_prod₀ hf
    nlinarith
  have hf1 : ∀ t ∈ T, ‖j κ - j (a t)‖ ≤ 1 := fun t _ => (norm_sub_le_max_of_ultrametric₃ _ _).trans (max_le hs (ha1 t))
  have hp1 : ∏ t ∈ T, ‖j κ - j (a t)‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hf1
  have hs1 : ‖j κ‖ = 1 := by
    refine le_antisymm hs ?_
    by_contra hlt
    push Not at hlt
    have := mul_le_mul_of_nonneg_left hp1 (norm_nonneg (j κ))
    linarith
  refine ⟨κ, hs1, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have htn : ‖t‖ ≤ 1 := by
    calc ‖t‖ = ‖j κ - (j κ - t)‖ := by rw [sub_sub_cancel]
      _ ≤ max ‖j κ‖ ‖j κ - t‖ := norm_sub_le_max_of_ultrametric₃ _ _
      _ ≤ 1 := max_le hs1.le hlt.le
  have hft : ‖j κ - j (a t)‖ < 1 := by
    calc ‖j κ - j (a t)‖ = ‖(j κ - t) + (t - j (a t))‖ := by ring_nf
      _ ≤ max ‖j κ - t‖ ‖t - j (a t)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt hlt (ha2 t htn)
  have he := Finset.mul_prod_erase T (fun t => ‖j κ - j (a t)‖) ht
  have hq : ∏ x ∈ T.erase t, ‖j κ - j (a x)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun x hx => hf1 x (Finset.mem_of_mem_erase hx))
  have hq0 : 0 ≤ ∏ x ∈ T.erase t, ‖j κ - j (a x)‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have : ∏ t ∈ T, ‖j κ - j (a t)‖ < 1 := by
    rw [← he]
    calc ‖j κ - j (a t)‖ * ∏ x ∈ T.erase t, ‖j κ - j (a x)‖ ≤ ‖j κ - j (a t)‖ * 1 :=
          mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hft
  rw [hs1, one_mul] at hn
  linarith

theorem residueSurjectiveFieldStep_of_movesPoint (h : IsometricAutomorphismMovesPoint) : ResidueSurjectiveFieldStep := by
  intro E _ _ K _ j y T hB hR hT
  have := hB.ultra
  by_contra hno
  push Not at hno
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hno 0 (by simp)
  obtain ⟨κ, hκ1, hκT⟩ := exists_kappa j hR T
  have hκ0 : j κ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hκ1
    exact zero_ne_one hκ1
  have h1 : ‖(j κ)⁻¹ * y‖ = ‖y‖ := by rw [norm_mul, norm_inv, hκ1, inv_one, one_mul]
  obtain ⟨i, hi, hiy⟩ := h E K j y ((j κ)⁻¹ * y) hB hR (fun a => by
    rw [norm_sub_eq_max_of_norm_ne (Ne.symm (hno a)), norm_sub_eq_max_of_norm_ne (by rw [h1]; exact Ne.symm (hno a)), h1])
  obtain ⟨t, ht, hlt⟩ := hT i hi
  have hq : y / i y = j κ := by
    rw [hiy, div_eq_iff (mul_ne_zero (inv_ne_zero hκ0) hy0)]
    field_simp
  rw [hq] at hlt
  exact absurd (hκT t ht) (not_le.2 hlt)

theorem automorphismMovesOffFiniteSet_of_movesPoint (h : IsometricAutomorphismMovesPoint) : AutomorphismMovesOffFiniteSet := by
  intro E _ _ K _ j y q T hB hR hq hT
  have := hB.ultra
  by_contra hno
  push Not at hno
  obtain ⟨κ, hκ1, hκT⟩ := exists_kappa j hR T
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq κ hq
  have hl1 : ‖j l‖ = 1 := by
    have h2 : ‖j l‖ ^ q = 1 := by rw [← norm_pow, ← map_pow, hl, hκ1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').1 h2
  obtain ⟨i, hi, hiy⟩ := h E K j y (y + j l) hB hR (fun a => by
    have h3 : y + j l - j a = (y - j a) + j l := by ring
    rw [h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hl1]; exact (hno a).ne'),
      hl1, max_eq_left (hno a).le])
  obtain ⟨t, ht, hlt⟩ := hT i hi
  have he : (i y - y) ^ q = j κ := by rw [hiy, add_sub_cancel_left, ← map_pow, hl]
  rw [he] at hlt
  exact absurd (hκT t ht) (not_le.2 hlt)

end
end AbsoluteGrothendieck.WittFrames.De
