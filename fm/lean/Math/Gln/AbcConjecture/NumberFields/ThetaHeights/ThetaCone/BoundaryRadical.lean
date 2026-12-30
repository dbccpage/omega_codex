module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Boundary
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Preliminaries₃

variable {g : ℕ}

private theorem isPrimitiveRoot_levelRoot {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (levelRoot M) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  exact h

private theorem thetaPolyValue_mul_left {M d : ℕ} {r : ThetaPoly g M}
    (hr : r.IsWeightedHomogeneous (thetaPolyWeight g M) d) (t : ℂ) (v : Characteristic g M → ℂ) :
    thetaPolyValue (fun a => t * v a) r = t ^ d * thetaPolyValue v r := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq hp' hq' => rw [map_add, map_add, hp', hq', mul_add]
  | monomial m c hm =>
    subst hm
    simp only [thetaPolyValue, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o with
    | none => simp [thetaPolyWeight]
    | some a => simp [thetaPolyWeight, mul_pow]

private theorem thetaPolyValue_thetaSubst {M : ℕ} (s : SubstData g M) (v : Characteristic g M → ℂ)
    (r : ThetaPoly g M) :
    thetaPolyValue v (thetaSubst s r) =
      thetaPolyValue (fun a => levelRoot M ^ (s.2 a : ℕ) * v (s.1 a)) r := by
  rw [thetaSubst, ← AlgHom.comp_apply, comp_aeval, thetaPolyValue]
  refine congrArg (fun f => aeval f r) (funext fun o => ?_)
  cases o <;> simp

private theorem isWeightedHomogeneous_thetaSubst {M d : ℕ} (s : SubstData g M) {r : ThetaPoly g M}
    (hr : r.IsWeightedHomogeneous (thetaPolyWeight g M) d) :
    (thetaSubst s r).IsWeightedHomogeneous (thetaPolyWeight g M) d := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial m c hm =>
    subst hm
    have hX : ∀ o, (Option.elim o (X none) fun a =>
        (X none : ThetaPoly g M) ^ (s.2 a : ℕ) * X (some (s.1 a))).IsWeightedHomogeneous
          (thetaPolyWeight g M) (thetaPolyWeight g M o) := by
      intro o
      cases o with
      | none => exact isWeightedHomogeneous_X ℚ _ none
      | some a =>
        have h := ((isWeightedHomogeneous_X ℚ (thetaPolyWeight g M) none).pow (s.2 a : ℕ)).mul
          (isWeightedHomogeneous_X ℚ (thetaPolyWeight g M) (some (s.1 a)))
        simpa [thetaPolyWeight] using h
    rw [AbcNumberFields.ThetaHeights.thetaSubst, aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum m _), algebraMap_eq]
    exact (isWeightedHomogeneous_C _ c).mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hX o).pow _)

private theorem thetaEval_apply {M : ℕ} (q : ThetaPoly g M) (x : baseOpen g) :
    (thetaEval g M q).1 x = thetaPolyValue (fun a => x.1 none * thetaConstant M (baseMatrix x.1) a) q := by
  change ((smoothRing.value x).restrictScalars ℚ) (thetaEval g M q) = _
  rw [thetaEval, ← AlgHom.comp_apply, comp_aeval, thetaPolyValue]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (smoothRing.value x).commutes _
  | some a => exact thetaNull_apply M a x

private theorem degenerateEval_apply {g' M : ℕ} (j : Fin (g' + 1)) (q : ThetaPoly (g' + 1) M) (y : baseOpen g') :
    (degenerateEval M j q).1 y = thetaPolyValue (fun a => if (a.1 j : ℕ) = 0 then
      y.1 none * thetaConstant M (baseMatrix y.1) (a.erase j) else 0) q := by
  change ((smoothRing.value y).restrictScalars ℚ) (degenerateEval M j q) = _
  rw [degenerateEval, ← AlgHom.comp_apply, comp_aeval, thetaPolyValue]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (smoothRing.value y).commutes _
  | some a =>
    simp only [Option.elim_some]
    split_ifs
    · exact thetaNull_apply M _ y
    · exact map_zero _

private theorem isFormOfDegree_thetaEval {M d : ℕ} {q : ThetaPoly g M}
    (hq : q.IsWeightedHomogeneous (thetaPolyWeight g M) d) : IsFormOfDegree d (thetaEval g M q) :=
  ⟨fun τ => thetaPolyValue (thetaConstant M τ) q, fun x => by
    rw [thetaEval_apply, thetaPolyValue_mul_left hq]⟩

private theorem IsFormOfDegree.pow' {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) (n : ℕ) :
    IsFormOfDegree (n * d) (F ^ n) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => f τ ^ n, fun x => ?_⟩
  change smoothRing.value x (F ^ n) = _
  rw [map_pow]
  change F.1 x ^ n = _
  rw [hf, mul_pow, ← pow_mul, mul_comm d n]

private theorem exists_norm_thetaPolyValue_le_of_norm_le {M : ℕ} (q : ThetaPoly g M) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Characteristic g M → ℂ, ‖v‖ ≤ R → ‖thetaPolyValue v q‖ ≤ B := by
  have hc : Continuous fun v : Characteristic g M → ℂ => thetaPolyValue v q := by
    have h : (fun v : Characteristic g M → ℂ => thetaPolyValue v q) =
        (fun w => eval w (map (algebraMap ℚ ℂ) q)) ∘ fun v o => Option.elim o (levelRoot M) v := by
      funext v
      rw [Function.comp_apply, thetaPolyValue, aeval_def, eval₂_eq_eval_map]
    rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun o => ?_)
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Characteristic g M → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun v hv => (hB v (by simpa using hv)).trans (le_max_left _ _)⟩

private theorem thetaEval_eq_zero_of_degree_zero {g' M : ℕ} {q : ThetaPoly (g' + 1) M} (s : SubstData (g' + 1) M)
    (j : Fin (g' + 1)) (hq : q.IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) 0)
    (h : degenerateEval M j (thetaSubst s q) = 0) : thetaEval (g' + 1) M q = 0 := by
  have hconst : ∀ v, thetaPolyValue v q = thetaPolyValue (fun _ => 0) q := fun v => by
    have h0 := thetaPolyValue_mul_left hq 0 v
    simp only [zero_mul, pow_zero, one_mul] at h0
    exact h0.symm
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g')
  have hy := congrArg (fun F : BaseRing g' => F.1 ⟨fun o => o.elim 0 t, ht⟩) h
  simp only [degenerateEval_apply, thetaPolyValue_thetaSubst] at hy
  rw [hconst] at hy
  refine Subtype.ext (funext fun x => ?_)
  rw [thetaEval_apply, hconst]
  exact hy

private def transversalPowPoly {M : ℕ} (ℓ : ℕ)
    (i : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} × Characteristic g M) :
    ThetaPoly g M :=
  (∏ t, X (some (i.1.1 t))) * X (some i.2) ^ ℓ

private theorem isWeightedHomogeneous_transversalPowPoly {M : ℕ} (ℓ : ℕ)
    (i : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} × Characteristic g M) :
    (transversalPowPoly ℓ i).IsWeightedHomogeneous (thetaPolyWeight g M) (Fintype.card (Characteristic g 2) + ℓ) := by
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun t => (X (some (i.1.1 t)) : ThetaPoly g M))
    (fun _ => 1) fun t _ => isWeightedHomogeneous_X ℚ (thetaPolyWeight g M) (some (i.1.1 t))
  have h2 := (isWeightedHomogeneous_X ℚ (thetaPolyWeight g M) (some i.2)).pow ℓ
  simpa [transversalPowPoly, thetaPolyWeight] using h1.mul h2

private theorem thetaPolyValue_transversalPowPoly {M : ℕ} (ℓ : ℕ)
    (i : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} × Characteristic g M)
    (v : Characteristic g M → ℂ) :
    thetaPolyValue v (transversalPowPoly ℓ i) = (∏ t, v (i.1.1 t)) * v i.2 ^ ℓ := by
  simp [transversalPowPoly, thetaPolyValue, map_prod]

private theorem thetaEval_transversalPowPoly {M : ℕ} (ℓ : ℕ)
    (i : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} × Characteristic g M) :
    thetaEval g M (transversalPowPoly ℓ i) = (transversalElement M i.1.1).1 * thetaNull M i.2 ^ ℓ := by
  rw [transversalElement, SubmonoidClass.coe_finsetProd]
  simp [transversalPowPoly, thetaEval, map_prod]

private theorem norm_thetaPolyValue_thetaSubst_prod_le {M : ℕ} [DecidableEq (SubstData g M)] {c c' C₀ : ℝ}
    (r : SubstData g M → Fin g → ThetaPoly g M) (Cs : SubstData g M → Fin g → ℝ)
    (B : SubstData g M → SubstData g M → Fin g → ℝ) (hB0 : ∀ s s' j, 0 ≤ B s s' j)
    (hCs : ∀ s j τ, SiegelSet c τ →
      ‖thetaPolyValue (thetaConstant M τ) (thetaSubst s (r s j))‖ ≤ Cs s j * Real.exp (-c' * (τ j j).im / M ^ 2))
    (hB : ∀ s s' j (v : Characteristic g M → ℂ), ‖v‖ ≤ C₀ → ‖thetaPolyValue v (thetaSubst s (r s' j))‖ ≤ B s s' j)
    (hC₀ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → ‖thetaConstant M τ‖ ≤ C₀) (s : SubstData g M)
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelSet c τ) :
    ‖thetaPolyValue (thetaConstant M τ) (thetaSubst s (∏ s', ∏ j, r s' j))‖ ≤
      (∑ s, (∏ j, max (Cs s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * imTrace τ / M ^ 2) := by
  classical
  rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [map_prod, norm_prod]
  have hE : 0 ≤ Real.exp (-c' * imTrace τ / M ^ 2) := (Real.exp_pos _).le
  have hA : ∀ s, 0 ≤ (∏ j, max (Cs s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j := fun s =>
    mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  have h1 : ∏ j, ‖thetaPolyValue (thetaConstant M τ) (thetaSubst s (r s j))‖ ≤
      (∏ j, max (Cs s j) 0) * Real.exp (-c' * imTrace τ / M ^ 2) := by
    have hexp : Real.exp (-c' * imTrace τ / M ^ 2) = ∏ j, Real.exp (-c' * (τ j j).im / M ^ 2) := by
      rw [← Real.exp_sum, imTrace, Finset.mul_sum, Finset.sum_div]
    rw [hexp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
      (hCs s j τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : ∏ s' ∈ Finset.univ.erase s, ∏ j, ‖thetaPolyValue (thetaConstant M τ) (thetaSubst s (r s' j))‖ ≤
      ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.prod_le_prod₀ (fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _) fun s' _ =>
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hB s s' j _ (hC₀ τ hτ)
  have h3 := Finset.single_le_sum (f := fun s => (∏ j, max (Cs s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j)
    (fun s _ => hA s) (Finset.mem_univ s)
  calc _ ≤ ((∏ j, max (Cs s j) 0) * Real.exp (-c' * imTrace τ / M ^ 2)) *
        ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _) hE)
    _ = ((∏ j, max (Cs s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * imTrace τ / M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

private theorem norm_thetaEval_pow_le {M : ℕ} [DecidablePred (IsParityTransversal (g := g) (M := M))]
    (hM : 0 < M) (h2 : 2 ∣ M) {c c' K C₁ A : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (hA0 : 0 ≤ A) (hred : ReducesTo g M c)
    (hlow : ∀ τ, SiegelSet c τ → ∀ s : Characteristic g M, ∃ a, SameParity a s ∧
      C₁ * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖thetaConstant M τ a‖)
    (hhalf : ∀ τ, SiegelSet c τ → ∃ a : Characteristic g M, 1 / 2 ≤ ‖thetaConstant M τ a‖)
    {p : ThetaPoly g M} {D ℓ n₂ : ℕ} (hn₂ : Fintype.card (Characteristic g 2) = n₂)
    (hp : p.IsWeightedHomogeneous (thetaPolyWeight g M) D)
    (hupper : ∀ s τ, SiegelSet c τ →
      ‖thetaPolyValue (thetaConstant M τ) (thetaSubst s p)‖ ≤ A * Real.exp (-c' * imTrace τ / M ^ 2))
    (hkc : (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c') (x : baseOpen g) :
    ‖(thetaEval g M p ^ (n₂ + ℓ)).1 x‖ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D *
      ‖fun i : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} × Characteristic g M =>
        (thetaEval g M (transversalPowPoly ℓ i)).1 x‖ ^ D := by
  have hroot := isPrimitiveRoot_levelRoot hM
  have h8 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hnormζ : ‖levelRoot M‖ = 1 := hroot.norm'_eq_one h8
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨Γ, hΓ⟩ := hred (baseMatrix x.1) x.2
  set τ := baseMatrix x.1 with hτdef
  set τ' := Γ.act τ with hτ'
  set fΓ := Γ.factor τ with hfΓ
  set κ := x.1 none with hκ
  let sΓ : SubstData g M :=
    (Γ.perm, fun a => ⟨Γ.exponent a % (8 * M ^ 2), Nat.mod_lt _ (Nat.pos_of_ne_zero h8)⟩)
  have hθ : thetaConstant M τ =
      fun a => fΓ * (levelRoot M ^ (sΓ.2 a : ℕ) * thetaConstant M τ' (sΓ.1 a)) := by
    funext a
    rw [Γ.thetaConstant_eq τ x.2 a]
    have hpow : levelRoot M ^ Γ.exponent a = levelRoot M ^ (Γ.exponent a % (8 * M ^ 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (Γ.exponent a) (8 * M ^ 2), pow_add, pow_mul, hroot.pow_eq_one,
        one_pow, one_mul]
    show _ = fΓ * (levelRoot M ^ (Γ.exponent a % (8 * M ^ 2)) * thetaConstant M τ' (Γ.perm a))
    rw [hpow]
    ring
  have hnorm : ∀ a, ‖thetaConstant M τ a‖ = ‖fΓ‖ * ‖thetaConstant M τ' (Γ.perm a)‖ := by
    intro a
    simp only [hθ, norm_mul, norm_pow, hnormζ, one_pow, one_mul]
    rfl
  set V := thetaPolyValue (thetaConstant M τ') (thetaSubst sΓ p) with hVdef
  have hPx : (thetaEval g M p).1 x = κ ^ D * (fΓ ^ D * V) := by
    rw [thetaEval_apply, ← hτdef, ← hκ, thetaPolyValue_mul_left hp, hθ, thetaPolyValue_mul_left hp, hVdef,
      thetaPolyValue_thetaSubst]
  have hPkx : (thetaEval g M p ^ (n₂ + ℓ)).1 x = (thetaEval g M p).1 x ^ (n₂ + ℓ) :=
    map_pow (smoothRing.value x) _ _
  have hV : ‖V‖ ≤ A * Real.exp (-c' * imTrace τ' / M ^ 2) := hupper sΓ τ' hΓ
  let lift : Characteristic g 2 → Characteristic g M := fun t =>
    (fun j => ⟨t.1 j, by have := (t.1 j).isLt; omega⟩, fun j => ⟨t.2 j, by have := (t.2 j).isLt; omega⟩)
  choose σ' hσ'par hσ'big using fun t => hlow τ' hΓ (lift t)
  have hσ'PT : IsParityTransversal σ' := fun t j =>
    ⟨(hσ'par t j).1.trans (Nat.mod_eq_of_lt (t.1 j).isLt), (hσ'par t j).2.trans (Nat.mod_eq_of_lt (t.2 j).isLt)⟩
  obtain ⟨e, he⟩ := Γ.exists_isParityTransversal h2
  let σ : Characteristic g 2 → Characteristic g M := fun t => Γ.perm.symm (σ' (e.symm t))
  have hσ : IsParityTransversal σ := by
    rw [he σ]
    convert hσ'PT using 1
    funext t
    simp [σ]
  obtain ⟨a₀, ha₀⟩ := hhalf τ' hΓ
  let i₀ : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} × Characteristic g M :=
    (⟨σ, hσ⟩, Γ.perm.symm a₀)
  have hFx : ‖(thetaEval g M (transversalPowPoly ℓ i₀)).1 x‖ =
      (‖κ‖ * ‖fΓ‖) ^ (n₂ + ℓ) * ((∏ t, ‖thetaConstant M τ' (σ' t)‖) * ‖thetaConstant M τ' a₀‖ ^ ℓ) := by
    rw [thetaEval_apply, ← hτdef, ← hκ, thetaPolyValue_mul_left (isWeightedHomogeneous_transversalPowPoly ℓ i₀),
      thetaPolyValue_transversalPowPoly]
    simp only [norm_mul, norm_pow, norm_prod, hnorm, i₀, σ, Equiv.apply_symm_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hn₂]
    rw [Equiv.prod_comp e.symm (fun t => ‖thetaConstant M τ' (σ' t)‖), pow_add]
    ring
  have hprod : (C₁ * Real.exp (-K * imTrace τ' / M ^ 2)) ^ n₂ ≤ ∏ t, ‖thetaConstant M τ' (σ' t)‖ := by
    calc (C₁ * Real.exp (-K * imTrace τ' / M ^ 2)) ^ n₂
        = ∏ _t : Characteristic g 2, C₁ * Real.exp (-K * imTrace τ' / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, hn₂]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC₁.le (Real.exp_pos _).le) fun t _ => hσ'big t
  have hT : 0 ≤ imTrace τ' := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
  have hexp : Real.exp (-c' * imTrace τ' / M ^ 2) ^ (n₂ + ℓ) ≤ Real.exp (-K * imTrace τ' / M ^ 2) ^ (n₂ * D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hu : 0 ≤ imTrace τ' / M ^ 2 := div_nonneg hT (pow_nonneg (Nat.cast_nonneg _) _)
    have e1 : ((n₂ + ℓ : ℕ) : ℝ) * (-c' * imTrace τ' / M ^ 2) =
        -(((n₂ + ℓ : ℕ) : ℝ) * c') * (imTrace τ' / M ^ 2) := by ring
    have e2 : ((n₂ * D : ℕ) : ℝ) * (-K * imTrace τ' / M ^ 2) = -(D * n₂ * K) * (imTrace τ' / M ^ 2) := by
      push_cast
      ring
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right hkc hu
    linarith
  have hy : 0 ≤ ‖κ‖ * ‖fΓ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hhalf0 : (0 : ℝ) ≤ (1 / 2) ^ ℓ := pow_nonneg (by norm_num) _
  have hLow : (‖κ‖ * ‖fΓ‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * imTrace τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) ≤
      ‖(thetaEval g M (transversalPowPoly ℓ i₀)).1 x‖ := by
    rw [hFx]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hprod (pow_le_pow_left₀ (by norm_num) ha₀ ℓ)
      hhalf0 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hy _)
  have hC : 0 ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D :=
    div_nonneg (pow_nonneg hA0 _) (pow_nonneg (mul_nonneg (pow_nonneg hC₁.le _) hhalf0) _)
  have hlow0 : 0 ≤ (‖κ‖ * ‖fΓ‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * imTrace τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) :=
    mul_nonneg (pow_nonneg hy _) (mul_nonneg (pow_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) _) hhalf0)
  calc ‖(thetaEval g M p ^ (n₂ + ℓ)).1 x‖ = ((‖κ‖ * ‖fΓ‖) ^ D * ‖V‖) ^ (n₂ + ℓ) := by
        rw [hPkx, hPx, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
    _ ≤ ((‖κ‖ * ‖fΓ‖) ^ D * (A * Real.exp (-c' * imTrace τ' / M ^ 2))) ^ (n₂ + ℓ) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy D) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV (pow_nonneg hy D)) _
    _ = (‖κ‖ * ‖fΓ‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-c' * imTrace τ' / M ^ 2) ^ (n₂ + ℓ) := by
        ring
    _ ≤ (‖κ‖ * ‖fΓ‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-K * imTrace τ' / M ^ 2) ^ (n₂ * D) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (pow_nonneg hy _) (pow_nonneg hA0 _))
    _ = A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ((‖κ‖ * ‖fΓ‖) ^ (n₂ + ℓ) *
          ((C₁ * Real.exp (-K * imTrace τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ)) ^ D := by
        field_simp
        ring
    _ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ‖(thetaEval g M (transversalPowPoly ℓ i₀)).1 x‖ ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlow0 hLow D) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (fun i : {σ : Characteristic g 2 → Characteristic g M // IsParityTransversal σ} ×
          Characteristic g M => (thetaEval g M (transversalPowPoly ℓ i)).1 x) i₀) D) hC

private theorem pow_mem_of_monic {R ι : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) (F : ι → R)
    (hF : ∀ i, F i ∈ I) {P : R} {m T : ℕ} (hT : 0 < T) (Q : ℕ → MvPolynomial ι ℚ)
    (hQ : ∀ j, (Q j).IsHomogeneous (j * T))
    (heq : P ^ m + ∑ j ∈ Finset.range m, aeval F (Q (m - j)) * P ^ j = 0) : P ^ m ∈ I := by
  have hQI : ∀ n, 0 < n → aeval F (Q n) ∈ I := fun n hn => by
    have hmem : Q n ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
      rw [mem_ideal_span_X_image]
      intro mm hmm
      by_contra hne
      push Not at hne
      have h0 : mm = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
      have h1 := hQ n (mem_support_iff.mp hmm)
      rw [h0, map_zero] at h1
      exact Nat.mul_ne_zero hn.ne' hT.ne' h1.symm
    have h := Ideal.mem_map_of_mem (aeval F) hmem
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
    refine Ideal.span_le.2 ?_ (by simpa only [aeval_X] using h)
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [eq_neg_of_add_eq_zero_left heq]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_right _ (hQI _ (by simp at hj; omega)))

theorem thetaEval_prod_mem_radical_of_levelGood {g' M : ℕ} {c : ℝ} (hg : 1 ≤ g')
    (hL : LevelGood (g' + 1) c M) (hF : ∀ g'' ≤ g' + 1, ModularFactsAt g'' M) :
    ∀ r : SubstData (g' + 1) M → Fin (g' + 1) → ThetaPoly (g' + 1) M,
      (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d) →
      (∀ s j, degenerateEval M j (thetaSubst s (r s j)) = 0) →
      (⟨thetaEval (g' + 1) M (∏ s, ∏ j, r s j), thetaEval_mem_modularRing M _⟩ : modularRing (g' + 1) M) ∈
        (Ideal.span (Set.range fun σ : {σ : Characteristic (g' + 1) 2 → Characteristic (g' + 1) M //
          IsParityTransversal σ} => transversalElement M σ.1)).radical := by
  classical
  have hc := hL.pos_c
  have hM := hL.pos
  have h4 := hL.four_dvd
  have hA := hL.analyticGood
  obtain ⟨-, -, -, hBI, -⟩ := hF (g' + 1) le_rfl
  obtain ⟨c', hc', hsmall⟩ := exists_norm_thetaPolyValue_le g' hc
  obtain ⟨K, hK, hlarge⟩ := exists_exp_le_norm_thetaConstant_of_sameParity_of_analyticGood (g' + 1) hc
  obtain ⟨C₀, hC₀⟩ := exists_norm_thetaConstant_le (g' + 1) hc
  intro r hhom hdeg
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h8 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  obtain ⟨C₁, hC₁, hlow⟩ := hlarge M hM hL.analyticGood_half h2
  have hhalf := half_le_norm_thetaConstant_of_analyticGood (Nat.le_of_dvd hM h2) hA
  choose d hd using hhom
  have hp : (∏ s, ∏ j, r s j).IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) (∑ s, ∑ j, d s j) :=
    IsWeightedHomogeneous.prod _ _ _ fun s _ => IsWeightedHomogeneous.prod _ _ _ fun j _ => hd s j
  set Pm : modularRing (g' + 1) M := ⟨thetaEval (g' + 1) M (∏ s, ∏ j, r s j), thetaEval_mem_modularRing M _⟩
    with hPm
  rcases Nat.eq_zero_or_pos (∑ s, ∑ j, d s j) with hD0 | hDpos
  ·
    obtain ⟨s₀⟩ : Nonempty (SubstData (g' + 1) M) := ⟨(1, fun _ => ⟨0, Nat.pos_of_ne_zero h8⟩)⟩
    have hd0 : d s₀ 0 = 0 :=
      Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hD0) s₀ (Finset.mem_univ _)) 0 (Finset.mem_univ _)
    have hr0 := hd s₀ 0
    rw [hd0] at hr0
    have h0 : thetaEval (g' + 1) M (r s₀ 0) = 0 := thetaEval_eq_zero_of_degree_zero s₀ 0 hr0 (hdeg s₀ 0)
    have hP0 : Pm = 0 := by
      refine Subtype.ext ?_
      show thetaEval (g' + 1) M (∏ s, ∏ j, r s j) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    rw [hP0]
    exact Ideal.zero_mem _
  generalize hD : ∑ s, ∑ j, d s j = D at hp hDpos
  generalize hn₂ : Fintype.card (Characteristic (g' + 1) 2) = n₂
  have hn₂pos : 0 < n₂ := hn₂ ▸ Fintype.card_pos
  choose Cs hCs using fun (s : SubstData (g' + 1) M) (j : Fin (g' + 1)) =>
    hsmall M hM j _ (d s j) (isWeightedHomogeneous_thetaSubst s (hd s j)) (hdeg s j)
  choose B hB0 hB using fun (s s' : SubstData (g' + 1) M) (j : Fin (g' + 1)) =>
    exists_norm_thetaPolyValue_le_of_norm_le (thetaSubst s (r s' j)) C₀
  have hA0 : 0 ≤ ∑ s, (∏ j, max (Cs s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c' := by
    refine ⟨⌈(D : ℝ) * n₂ * K / c'⌉₊, ?_⟩
    have h := Nat.le_ceil ((D : ℝ) * n₂ * K / c')
    rw [div_le_iff₀ hc'] at h
    have : (0 : ℝ) ≤ n₂ * c' := mul_nonneg (Nat.cast_nonneg _) hc'.le
    push_cast
    nlinarith
  have hbound := norm_thetaEval_pow_le hM h2 hc hC₁ hA0 (hL.reducesTo le_rfl) hlow hhalf hn₂ hp
    (fun s τ hτ => norm_thetaPolyValue_thetaSubst_prod_le r Cs B hB0 hCs hB (hC₀ M) s hτ) hℓ
  have hform : ∀ i : {σ : Characteristic (g' + 1) 2 → Characteristic (g' + 1) M // IsParityTransversal σ} ×
      Characteristic (g' + 1) M, IsFormOfDegree (n₂ + ℓ) (thetaEval (g' + 1) M (transversalPowPoly ℓ i)) := by
    intro i
    rw [← hn₂]
    exact isFormOfDegree_thetaEval (isWeightedHomogeneous_transversalPowPoly ℓ i)
  obtain ⟨m, Q, hQ, heq⟩ := hBI _ (n₂ + ℓ) D (fun i => thetaEval (g' + 1) M (transversalPowPoly ℓ i))
    (thetaEval (g' + 1) M (∏ s, ∏ j, r s j) ^ (n₂ + ℓ)) (fun i => ⟨thetaEval_mem_modularRing M _, hform i⟩)
    (by omega) (pow_mem (thetaEval_mem_modularRing M _) _) ((isFormOfDegree_thetaEval hp).pow' _)
    ⟨_, hbound⟩
  let F' : {σ : Characteristic (g' + 1) 2 → Characteristic (g' + 1) M // IsParityTransversal σ} ×
      Characteristic (g' + 1) M → modularRing (g' + 1) M :=
    fun i => ⟨thetaEval (g' + 1) M (transversalPowPoly ℓ i), thetaEval_mem_modularRing M _⟩
  have hF' : ∀ i, F' i = transversalElement M i.1.1 *
      ⟨thetaNull M i.2, thetaNull_mem_modularRing M i.2⟩ ^ ℓ := fun i =>
    Subtype.ext (by push_cast; exact thetaEval_transversalPowPoly ℓ i)
  have hcoe : ∀ q : MvPolynomial ({σ : Characteristic (g' + 1) 2 → Characteristic (g' + 1) M //
      IsParityTransversal σ} × Characteristic (g' + 1) M) ℚ,
      ((aeval F' q : modularRing (g' + 1) M) : BaseRing (g' + 1)) =
        aeval (fun i => thetaEval (g' + 1) M (transversalPowPoly ℓ i)) q := fun q => by
    change (modularRing (g' + 1) M).val (aeval F' q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have heq' : (Pm ^ (n₂ + ℓ)) ^ m + ∑ j ∈ Finset.range m, aeval F' (Q (m - j)) * (Pm ^ (n₂ + ℓ)) ^ j = 0 := by
    apply Subtype.val_injective
    push_cast [hcoe]
    exact heq
  refine ⟨(n₂ + ℓ) * m, ?_⟩
  rw [pow_mul]
  refine pow_mem_of_monic _ F' (fun i => ?_) hDpos Q hQ heq'
  rw [hF' i]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1, rfl⟩)

theorem exists_thetaEval_prod_mem_radical (hr : ExactReduction) (hf : ModularFacts) (g' : ℕ) (hg : 1 ≤ g') :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
      ∀ r : SubstData (g' + 1) M → Fin (g' + 1) → ThetaPoly (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d) →
        (∀ s j, degenerateEval M j (thetaSubst s (r s j)) = 0) →
        (⟨thetaEval (g' + 1) M (∏ s, ∏ j, r s j), thetaEval_mem_modularRing M _⟩ : modularRing (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : Characteristic (g' + 1) 2 → Characteristic (g' + 1) M //
            IsParityTransversal σ} => transversalElement M σ.1)).radical := by
  classical
  obtain ⟨c, M₀, hL⟩ := exists_levelGood hr (g' + 1)
  choose Mf hMf using hf
  refine ⟨M₀ + ∑ i ∈ Finset.range (g' + 2), Mf i, fun M hM hM₀ h4 => ?_⟩
  refine thetaEval_prod_mem_radical_of_levelGood hg (hL M (by omega) hM h4) fun g'' hg'' => ?_
  have h := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : g'' < g' + 2))
  exact hMf g'' M hM (by omega) h4

end AbcNumberFields.ThetaHeights
