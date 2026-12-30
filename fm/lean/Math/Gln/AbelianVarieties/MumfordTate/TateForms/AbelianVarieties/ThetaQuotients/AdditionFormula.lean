import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.DerivativeSpan

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem differentiable_family_theta (h : Φ.Fam l) {y : Fin n → ℂ} (hy : y ∈ Φ.T) (i : Φ.ι) : Differentiable ℂ (Φ.θ i y) := fun z =>
  ((h.an.2.2 i (y, z) ⟨hy, Set.mem_univ _⟩).comp (f := fun z : Fin g → ℂ => (y, z))
    (analyticAt_const.prod analyticAt_id)).differentiableAt

theorem differentiable_exp_neg_dotProduct_add (v c : Fin g → ℂ) :
    Differentiable ℂ (fun z : Fin g → ℂ => exp (-(v ⬝ᵥ (c + z)))) := by
  intro z
  refine DifferentiableAt.cexp (DifferentiableAt.neg ?_)
  simp only [dotProduct, Pi.add_apply]
  fun_prop

theorem differentiable_twistedTheta (h : Φ.Fam l) {y : Fin n → ℂ} (hy : y ∈ Φ.T) (i : Φ.ι) (x : Fl g) :
    Differentiable ℂ (Φ.Ψ i x y) := fun z =>
  (differentiable_exp_neg_dotProduct_add _ _ z).mul ((differentiable_family_theta h hy i _).comp z ((differentiableAt_const _).add differentiableAt_id))

theorem partialDeriv_mul_at_zero (k : Fin g) {E T : (Fin g → ℂ) → ℂ} (hE : DifferentiableAt ℂ E 0)
    (hT : DifferentiableAt ℂ T 0) : pd k (fun z => E z * T z) 0 = pd k E 0 * T 0 + E 0 * pd k T 0 := by
  unfold pd
  change (fderiv ℂ (E * T) 0) _ = _
  rw [(hE.hasFDerivAt.mul hT.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem exists_wronskian_twistedTheta_at_zero (h : Φ.Fam l) (k : Fin g) (i j : Φ.ι) : ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ x : Fl g,
    pd k (Φ.Ψ i x y) 0 * Φ.Ψ j x y 0 - Φ.Ψ i x y 0 * pd k (Φ.Ψ j x y) 0 =
      ∑ p, (c p).1 y * (Φ.Ψ p.1 x y 0 * Φ.Ψ p.2 x y 0) := by
  obtain ⟨c, hc⟩ := h.wr k i j
  refine ⟨c, fun y hy x => ?_⟩
  let E : (Fin g → ℂ) → ℂ := fun z => exp (-((Φ.η y *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ x + z)))
  have hΨ : ∀ p, Φ.Ψ p x y = fun z => E z * Φ.θ p y (Φ.P y *ᵥ x + z) := fun p => rfl
  have hEd : DifferentiableAt ℂ E 0 := differentiable_exp_neg_dotProduct_add _ _ 0
  have hTd : ∀ p, DifferentiableAt ℂ (fun z => Φ.θ p y (Φ.P y *ᵥ x + z)) 0 := fun p =>
    (differentiable_family_theta h hy p _).comp (0 : Fin g → ℂ) ((differentiableAt_const _).add differentiableAt_id)
  have hpdT : ∀ p, pd k (fun z => Φ.θ p y (Φ.P y *ᵥ x + z)) 0 = pd k (Φ.θ p y) (Φ.P y *ᵥ x) := by
    intro p; simp only [pd, fderiv_comp_add_left, add_zero]
  have key := hc y hy (Φ.P y *ᵥ x)
  rw [hΨ i, hΨ j, partialDeriv_mul_at_zero k hEd (hTd i), partialDeriv_mul_at_zero k hEd (hTd j), hpdT, hpdT]
  simp only [hΨ, add_zero]
  have hs : ∑ p, (c p).1 y * (E 0 * Φ.θ p.1 y (Φ.P y *ᵥ x) * (E 0 * Φ.θ p.2 y (Φ.P y *ᵥ x))) =
      E 0 ^ 2 * ∑ p, (c p).1 y * (Φ.θ p.1 y (Φ.P y *ᵥ x) * Φ.θ p.2 y (Φ.P y *ᵥ x)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [hs, ← key]; ring

theorem exists_twistedTheta_addition_formula (h : Φ.Fam l) (i j : Φ.ι) : ∃ c : Φ.ι × Φ.ι × Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T,
    ∀ (x x' : Fl g) (z w : Fin g → ℂ), Φ.Ψ i (x + x') y (z + w) * Φ.Ψ j (x - x') y (z - w) =
      ∑ p, (c p).1 y * (Φ.Ψ p.1 x y z * Φ.Ψ p.2.1 x y z * (Φ.Ψ p.2.2.1 x' y w * Φ.Ψ p.2.2.2 x' y w)) := by
  obtain ⟨c, hc⟩ := h.add i j
  refine ⟨c, fun y hy x x' z w => ?_⟩
  have key := hc y hy (Φ.P y *ᵥ x + z) (Φ.P y *ᵥ x' + w)
  have e1 : Φ.P y *ᵥ (x + x') + (z + w) = (Φ.P y *ᵥ x + z) + (Φ.P y *ᵥ x' + w) := by
    rw [mulVec_add]; abel
  have e2 : Φ.P y *ᵥ (x - x') + (z - w) = (Φ.P y *ᵥ x + z) - (Φ.P y *ᵥ x' + w) := by
    rw [mulVec_sub]; abel
  have hexp : exp (-((Φ.η y *ᵥ (x + x')) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ (x + x') + (z + w)))) *
      exp (-((Φ.η y *ᵥ (x - x')) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ (x - x') + (z - w)))) =
      exp (-((Φ.η y *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ x + z))) ^ 2 *
      exp (-((Φ.η y *ᵥ x') ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ x' + w))) ^ 2 := by
    rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_add, smul_sub, smul_eq_mul]
    push_cast
    ring
  simp only [Raw.Ψ]
  rw [e1, e2]
  have hs : ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
  rw [hs, hexp, key, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem hasDerivAt_comp_smul_single {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F) (k : Fin g) (σ : ℂ) :
    HasDerivAt (fun t : ℂ => F ((σ * t) • (Pi.single k 1 : Fin g → ℂ))) (σ * pd k F 0) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => (σ * t) • (Pi.single k 1 : Fin g → ℂ)) ((σ * 1) • (Pi.single k 1 : Fin g → ℂ)) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_mul σ).smul_const _
  have h2 := (hF ((σ * 0) • (Pi.single k 1 : Fin g → ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
  simp only [mul_zero, zero_smul, mul_one, map_smul, smul_eq_mul] at h2
  exact h2

theorem exists_twistedTheta_addition_deriv (h : Φ.Fam l) (k : Fin g) : ∃ c : Φ.ι × Φ.ι × Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T,
    ∀ (x x' : Fl g) (σ : ℂ), (1 + σ) * pd k (Φ.Ψ Φ.o (x + x') y) 0 * Φ.Ψ Φ.o (x - x') y 0 +
      Φ.Ψ Φ.o (x + x') y 0 * ((1 - σ) * pd k (Φ.Ψ Φ.o (x - x') y) 0) =
      ∑ p, (c p).1 y * ((pd k (Φ.Ψ p.1 x y) 0 * Φ.Ψ p.2.1 x y 0 + Φ.Ψ p.1 x y 0 * pd k (Φ.Ψ p.2.1 x y) 0) *
        (Φ.Ψ p.2.2.1 x' y 0 * Φ.Ψ p.2.2.2 x' y 0) + Φ.Ψ p.1 x y 0 * Φ.Ψ p.2.1 x y 0 * σ *
        (pd k (Φ.Ψ p.2.2.1 x' y) 0 * Φ.Ψ p.2.2.2 x' y 0 + Φ.Ψ p.2.2.1 x' y 0 * pd k (Φ.Ψ p.2.2.2 x' y) 0)) := by
  obtain ⟨c, hc⟩ := exists_twistedTheta_addition_formula h Φ.o Φ.o
  refine ⟨c, fun y hy x x' σ => ?_⟩
  have D := fun (i : Φ.ι) (u : Fl g) (s : ℂ) => hasDerivAt_comp_smul_single (differentiable_twistedTheta h hy i u) k s
  have hL := (D Φ.o (x + x') (1 + σ)).mul (D Φ.o (x - x') (1 - σ))
  have hR := HasDerivAt.sum (u := Finset.univ) fun p _ =>
    ((((D p.1 x 1).mul (D p.2.1 x 1)).mul ((D p.2.2.1 x' σ).mul (D p.2.2.2 x' σ))).const_mul ((c p).1 y))
  have hpt : ∀ t : ℂ, Φ.Ψ Φ.o (x + x') y (((1 + σ) * t) • (Pi.single k 1 : Fin g → ℂ)) * Φ.Ψ Φ.o (x - x') y (((1 - σ) * t) • (Pi.single k 1 : Fin g → ℂ)) =
      ∑ p, (c p).1 y * (Φ.Ψ p.1 x y ((1 * t) • (Pi.single k 1 : Fin g → ℂ)) * Φ.Ψ p.2.1 x y ((1 * t) • (Pi.single k 1 : Fin g → ℂ)) *
        (Φ.Ψ p.2.2.1 x' y ((σ * t) • (Pi.single k 1 : Fin g → ℂ)) * Φ.Ψ p.2.2.2 x' y ((σ * t) • (Pi.single k 1 : Fin g → ℂ)))) := fun t => by
    rw [← hc y hy x x', ← add_smul, ← sub_smul, ← add_mul, ← sub_mul]
  have := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact hpt t))
  simp only [mul_zero, zero_smul, one_mul, Pi.mul_apply] at this
  rw [this]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem exists_regular_eq_one_half (h : Φ.Fam l) : ∃ u : RegK Φ K, ∀ τ : Φ.T, at' Φ K τ u = 1 / 2 := by
  obtain ⟨m, hm⟩ : 2 ∣ Φ.b := dvd_trans (dvd_mul_right 2 l) h.b_dvd.2.2
  have hb : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.b_dvd.2.1
  have hmem : (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) ∈ RegK Φ K :=
    Subring.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨⟨_, (RegK Φ K).mul_mem hmem (natCast_mem _ m)⟩, fun τ => ?_⟩
  show (Φ.b : ℂ)⁻¹ * (m : ℂ) = 1 / 2
  rw [hm] at hb ⊢
  push_cast at hb ⊢
  have hm0 : (m : ℂ) ≠ 0 := right_ne_zero_of_mul hb
  field_simp

theorem addition_deriv_quotient_identity (c σ a0 b0 a1 a2 b1 b2 d1 d2 e1 e2 : ℂ) (ha : a0 ≠ 0) (hb : b0 ≠ 0) :
    1 / 2 * (c * ((d1 * a2 + a1 * d2) * (b1 * b2) + a1 * a2 * σ * (e1 * b2 + b1 * e2))) / (a0 ^ 2 * b0 ^ 2) =
    1 / 2 * (c * ((d1 / a0 * (a2 / a0) + a1 / a0 * (d2 / a0)) * (b1 / b0 * (b2 / b0)) +
      a1 / a0 * (a2 / a0) * σ * (e1 / b0 * (b2 / b0) + b1 / b0 * (e2 / b0)))) := by
  field_simp

open MvPolynomial in
def DerivativeQuotientPolynomial (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) (k : Fin g) (cw' : Φ.ι → Φ.ι × Φ.ι → RegK Φ K)
    (f : (Φ.ι ⊕ Fin g) → (Φ.ι ⊕ Fin g) ⊕ (Φ.ι ⊕ Fin g)) (p : Φ.ι) :
    MvPolynomial ((Φ.ι ⊕ Fin g) ⊕ (Φ.ι ⊕ Fin g)) (RegK Φ K) :=
  X (f (.inl p)) * X (f (.inr k)) + ∑ q, C (cw' p q) * (X (f (.inl q.1)) * X (f (.inl q.2)))

open MvPolynomial in
theorem exists_addition_polynomial_thetaQuotient (h : Φ.Fam l) (hK : K₀ ≤ K) (ε : ℤˣ) (s : Φ.ι ⊕ Fin g) : ∃ P : MvPolynomial ((Φ.ι ⊕ Fin g) ⊕ (Φ.ι ⊕ Fin g)) (RegK Φ K),
    ∀ (τ : Φ.T) x x', Φ.Ψ Φ.o x τ 0 ≠ 0 → Φ.Ψ Φ.o x' τ 0 ≠ 0 →
      ad Φ ε s x x' τ = P.eval₂ (at' Φ K τ) (Sum.elim (fun s => thetaQuotientCoordinate Φ s x τ) fun s => thetaQuotientCoordinate Φ s x' τ) := by
  classical
  rcases s with i | k
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · obtain ⟨c, hc⟩ := exists_twistedTheta_addition_formula h i Φ.o
      choose c' hc' using fun p => reg_lift (K := K) h hK (c p)
      refine ⟨∑ p, C (c' p) * (X (.inl (.inl p.1)) * X (.inl (.inl p.2.1)) *
        (X (.inr (.inl p.2.2.1)) * X (.inr (.inl p.2.2.2)))), fun τ x x' h0 h0' => ?_⟩
      have key := hc τ τ.2 x x' 0 0
      simp only [add_zero, sub_zero] at key
      simp only [ad, nu, thetaQuotientCoordinate, one_smul, Sum.elim_inl, Sum.elim_inr, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, hc']
      rw [key, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by field_simp <;> ring
    · obtain ⟨c, hc⟩ := exists_twistedTheta_addition_formula h Φ.o i
      choose c' hc' using fun p => reg_lift (K := K) h hK (c p)
      refine ⟨∑ p, C (c' p) * (X (.inl (.inl p.1)) * X (.inl (.inl p.2.1)) *
        (X (.inr (.inl p.2.2.1)) * X (.inr (.inl p.2.2.2)))), fun τ x x' h0 h0' => ?_⟩
      have key := hc τ τ.2 x x' 0 0
      simp only [add_zero, sub_zero] at key
      simp only [ad, nu, thetaQuotientCoordinate, Units.neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg, Sum.elim_inl, Sum.elim_inr,
        eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, hc']
      rw [mul_comm (Φ.Ψ i (x - x') τ 0), key, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by field_simp <;> ring
  · obtain ⟨c, hc⟩ := exists_twistedTheta_addition_deriv h k
    choose cw hcw using fun p => exists_wronskian_twistedTheta_at_zero h k p Φ.o
    choose c' hc' using fun p => reg_lift (K := K) h hK (c p)
    choose cw' hcw' using fun p q => reg_lift (K := K) h hK (cw p q)
    obtain ⟨u, hu⟩ := exists_regular_eq_one_half (K := K) h
    have hW : ∀ (τ : Φ.T) (x : Fl g) f (v : (Φ.ι ⊕ Fin g) ⊕ (Φ.ι ⊕ Fin g) → ℂ) (p : Φ.ι), Φ.Ψ Φ.o x τ 0 ≠ 0 →
        (∀ s, v (f s) = thetaQuotientCoordinate Φ s x τ) → (DerivativeQuotientPolynomial Φ K k cw' f p).eval₂ (at' Φ K τ) v = pd k (Φ.Ψ p x τ) 0 / Φ.Ψ Φ.o x τ 0 := by
      intro τ x f v p h0 hv
      have e := hcw p τ τ.2 x
      simp only [DerivativeQuotientPolynomial, eval₂_add, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C, hv, hcw', thetaQuotientCoordinate, nu, Sum.elim_inl, Sum.elim_inr]
      have hs : ∑ q, (cw p q).1 τ * (Φ.Ψ q.1 x τ 0 / Φ.Ψ Φ.o x τ 0 * (Φ.Ψ q.2 x τ 0 / Φ.Ψ Φ.o x τ 0)) =
          (pd k (Φ.Ψ p x τ) 0 * Φ.Ψ Φ.o x τ 0 - Φ.Ψ p x τ 0 * pd k (Φ.Ψ Φ.o x τ) 0) / Φ.Ψ Φ.o x τ 0 ^ 2 := by
        rw [e, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by field_simp <;> ring
      rw [hs]
      field_simp
      ring
    refine ⟨C u * ∑ p, C (c' p) * ((DerivativeQuotientPolynomial Φ K k cw' Sum.inl p.1 * X (.inl (.inl p.2.1)) + X (.inl (.inl p.1)) * DerivativeQuotientPolynomial Φ K k cw' Sum.inl p.2.1) *
        (X (.inr (.inl p.2.2.1)) * X (.inr (.inl p.2.2.2))) + X (.inl (.inl p.1)) * X (.inl (.inl p.2.1)) *
        C (((ε : ℤ) : RegK Φ K)) * (DerivativeQuotientPolynomial Φ K k cw' Sum.inr p.2.2.1 * X (.inr (.inl p.2.2.2)) + X (.inr (.inl p.2.2.1)) * DerivativeQuotientPolynomial Φ K k cw' Sum.inr p.2.2.2)),
      fun τ x x' h0 h0' => ?_⟩
    have hx : ∀ p, (DerivativeQuotientPolynomial Φ K k cw' Sum.inl p).eval₂ (at' Φ K τ) (Sum.elim (fun s => thetaQuotientCoordinate Φ s x τ) fun s => thetaQuotientCoordinate Φ s x' τ) =
        pd k (Φ.Ψ p x τ) 0 / Φ.Ψ Φ.o x τ 0 := fun p => hW τ x Sum.inl _ p h0 fun _ => rfl
    have hx' : ∀ p, (DerivativeQuotientPolynomial Φ K k cw' Sum.inr p).eval₂ (at' Φ K τ) (Sum.elim (fun s => thetaQuotientCoordinate Φ s x τ) fun s => thetaQuotientCoordinate Φ s x' τ) =
        pd k (Φ.Ψ p x' τ) 0 / Φ.Ψ Φ.o x' τ 0 := fun p => hW τ x' Sum.inr _ p h0' fun _ => rfl
    have core := hc τ τ.2 x x' ((ε : ℤ) : ℂ)
    have hLHS : (1 + ((ε : ℤ) : ℂ)) * pd k (Φ.Ψ Φ.o (x + x') τ) 0 * Φ.Ψ Φ.o (x - x') τ 0 +
        Φ.Ψ Φ.o (x + x') τ 0 * ((1 - ((ε : ℤ) : ℂ)) * pd k (Φ.Ψ Φ.o (x - x') τ) 0) =
        2 * (nu Φ (.inr k) (x + ε • x') τ * Φ.Ψ Φ.o (x - ε • x') τ 0) := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp only [Units.val_one, Int.cast_one, one_smul, nu, Sum.elim_inr]; ring
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Units.neg_smul, one_smul, nu,
          Sum.elim_inr, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [hLHS] at core
    simp only [eval₂_mul, eval₂_add, eval₂_sum, eval₂_C, eval₂_X, hx, hx', hu, hc', Sum.elim_inl,
      Sum.elim_inr]
    simp only [thetaQuotientCoordinate, nu, Sum.elim_inl, Sum.elim_inr, map_intCast]
    unfold ad
    rw [show nu Φ (.inr k) (x + ε • x') τ * Φ.Ψ Φ.o (x - ε • x') τ 0 =
      1 / 2 * (2 * (nu Φ (.inr k) (x + ε • x') τ * Φ.Ψ Φ.o (x - ε • x') τ 0)) by ring, core, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => addition_deriv_quotient_identity _ _ _ _ _ _ _ _ _ _ _ _ h0 h0'

end MumfordTateTateForms.LG
