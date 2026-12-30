import Gln.AbelianVarieties.EllipticCurves.TateAdditiveIndex

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

noncomputable def lpoly {k : Type*} [Field k] (W : WeierstrassCurve k) : ℤ[X] :=
  if W.Δ = 0 then 1 - C (Nat.card k - Nat.card W.toAffine.Point : ℤ) * X
  else 1 - C (Nat.card k + 1 - Nat.card W.toAffine.Point : ℤ) * X + C (Nat.card k : ℤ) * X ^ 2

section
variable {k : Type*} [Field k]

lemma card_smul (W : WeierstrassCurve k) (γ : VariableChange k) :
    Nat.card (γ • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr (exists_pointEquiv W γ).choose.toEquiv

lemma card_node [Finite k] (a b : k) :
    Nat.card (⟨a, b, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Point +
      {l : k | l ^ 2 + a * l - b = 0}.ncard = Nat.card k + 1 := by
  have h (l : ↥{l : k | l ^ 2 + a * l - b = 0}ᶜ) :
      (⟨a, b, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Nonsingular
        (l ^ 2 + a * l - b) (l * (l ^ 2 + a * l - b)) := by
    have : l.1 ^ 2 + a * l - b ≠ 0 := l.2
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    grind
  have e := Nat.card_eq_of_bijective
    (fun l => l.elim Affine.Point.zero fun l => .some _ _ (h l) : Option _ → _) <| by
    constructor
    · rintro (_ | l) (_ | m) e <;> simp at e ⊢
      have : l.1 ^ 2 + a * l - b ≠ 0 := l.2
      grind
    · rintro (_ | ⟨x, y, hP⟩)
      · exact ⟨none, rfl⟩
      rw [Affine.nonsingular_iff, Affine.equation_iff] at hP
      have hx : x ≠ 0 := by grind
      have e : (y / x) ^ 2 + a * (y / x) - b = x := by grind
      exact ⟨some ⟨y / x, fun h => hx (e.symm.trans h)⟩, by simp [e, hx]⟩
  rw [← e, Finite.card_option, ← Set.ncard_add_ncard_compl {l : k | l ^ 2 + a * l - b = 0},
    Nat.card_coe_set_eq]
  ring

lemma exists_node [PerfectField k] {W : WeierstrassCurve k} (h : W.Δ = 0) :
    ∃ a b r t, W = (⟨1, r, 0, t⟩ : VariableChange k) • (⟨a, b, 0, 0, 0⟩ : WeierstrassCurve k) := by
  obtain ⟨x, y, he, hs⟩ := exists_singular h
  rw [Affine.nonsingular_iff, not_and] at hs
  replace hs := hs he
  rw [Affine.equation_iff] at he
  refine ⟨W.a₁, W.a₂ + 3 * x, -x, -y, ?_⟩
  ext <;> simp [variableChange_def] <;> grind

lemma lpoly_of_Δ_eq_zero [Finite k] {W : WeierstrassCurve k} (h : W.Δ = 0) : lpoly W =
    if W.c₄ = 0 then 1 else if (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
      C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits then 1 - X else 1 + X := by
  rw [lpoly, if_pos h]
  obtain ⟨a, b, r, t, hW⟩ := exists_node h
  have hc : W.c₄ = (a ^ 2 + 4 * b) ^ 2 := by
    simp [hW, c₄, b₂, b₄, variableChange_def]
    ring
  have hb : 54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ = W.c₄ * b := by
    simp [hW, c₄, b₂, b₄, b₆, variableChange_def]
    ring
  have ha : W.a₁ = a := by simp [hW, variableChange_def]
  have hn := congrArg (Nat.cast : ℕ → ℤ) (card_node a b)
  rw [← card_smul _ ⟨1, r, 0, t⟩, ← hW] at hn
  rw [hb, ha, hc]
  clear hW hb hc ha h
  by_cases hl : ∃ l, l ^ 2 + a * l - b = 0
  · obtain ⟨l, hl⟩ := hl
    obtain rfl : b = l ^ 2 + a * l := (sub_eq_zero.1 hl).symm
    have e : {m : k | m ^ 2 + a * m - (l ^ 2 + a * l) = 0} = {l, -a - l} := by
      ext
      grind
    rw [e] at hn
    split_ifs with h hs
    · rw [show -a - l = l by grind] at hn
      simp at hn
      simp [hn]
    · rw [Set.ncard_pair (by grind)] at hn
      rw [show (Nat.card k : ℤ) - _ = 1 by push_cast at hn; linarith]
      simp
    · refine (hs ?_).elim
      refine Eq.subst ?_ (((Splits.X_sub_C l).mul (.X_sub_C (-a - l))).C_mul
        ((a ^ 2 + 4 * (l ^ 2 + a * l)) ^ 2))
      generalize (a ^ 2 + 4 * (l ^ 2 + a * l)) ^ 2 = c
      simp only [map_mul, map_add, map_sub, map_neg, map_pow]
      ring
  · have h0 : (a ^ 2 + 4 * b) ^ 2 ≠ 0 := fun h => by
      by_cases h2 : (2 : k) = 0
      · obtain ⟨s, rfl⟩ := exists_pow_eq Nat.prime_two (by exact_mod_cast h2) b
        exact hl ⟨s, by grind⟩
      · refine hl ⟨-a / 2, ?_⟩
        field_simp
        linear_combination -(pow_eq_zero_iff two_ne_zero).1 h
    rw [show {l | l ^ 2 + a * l - b = 0} = ∅ from
      Set.eq_empty_of_forall_notMem (not_exists.1 hl)] at hn
    rw [if_neg h0, if_neg fun hs => ?_, show (Nat.card k : ℤ) - _ = -1 by simp at hn; linarith]
    · simp
    obtain ⟨l, h⟩ := hs.exists_eval_eq_zero
      (by rw [show degree _ = 2 by compute_degree!; simpa using h0]; norm_num)
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
    exact hl ⟨l, mul_left_cancel₀ h0 (by linear_combination h)⟩
end

theorem localPolynomial_eq [Finite (ResidueField R)] (W : WeierstrassCurve K) :
    W.localPolynomial R = lpoly ((W.minimal R).reduction R) := by
  have key (r : R) : val R K (algebraMap R K r) = 1 ↔ residue R r ≠ 0 := by
    rw [ne_eq, residue_eq_zero_iff]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _
  have hΔ := key ((W.minimal R).integralModel R).Δ
  have hc := key ((W.minimal R).integralModel R).c₄
  have hle : val R K _ ≤ 1 := mem_val.2 ⟨((W.minimal R).integralModel R).Δ, rfl⟩
  rw [integralModel_Δ_eq, ← map_Δ] at hΔ
  rw [integralModel_c₄_eq, ← map_c₄] at hc
  rw [integralModel_Δ_eq] at hle
  have hm : (W.minimal R).IsMinimal R := inferInstance
  by_cases h : ((W.minimal R).reduction R).Δ = 0
  · rw [lpoly_of_Δ_eq_zero h]
    have hlt := hle.lt_of_ne (mt hΔ.1 (not_not.2 h))
    simp only [localPolynomial, hasGoodReduction_iff, hasSplitMultiplicativeReduction_iff,
      hasMultiplicativeReduction_iff, hm, hlt, hlt.ne, hc, true_and, if_false, reduction]
    simp only [exists_prop, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_X, ResidueField.algebraMap_eq, map_a₁, map_a₂, map_b₂, map_b₄,
      map_b₆, map_c₄, map_sub (residue R), map_add (residue R), map_mul (residue R), map_ofNat]
    split_ifs <;> simp_all
  · rw [lpoly, if_neg h, localPolynomial, if_pos ⟨hΔ.2 h⟩]

end Map
