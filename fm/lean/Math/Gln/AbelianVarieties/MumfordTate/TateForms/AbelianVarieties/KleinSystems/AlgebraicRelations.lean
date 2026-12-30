import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem Klein.exists_rat (Θ : Klein K n g ι Rel) {O : Set (Fin g → ℂ)} (hO : IsOpen O)
    (h : O.Nonempty) : ∃ (N : ℕ) (m : Fin n → ℤ), N ≠ 0 ∧ Θ.P *ᵥ rq N m ∈ O := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨x, hx⟩ := Θ.onto z
  have hc : Continuous fun y : Fin n → ℝ => Θ.P *ᵥ rc y :=
    continuous_const.matrix_mulVec
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have hU : IsOpen ((fun y : Fin n → ℝ => Θ.P *ᵥ rc y) ⁻¹' O) := hO.preimage hc
  have hxU : x ∈ (fun y : Fin n → ℝ => Θ.P *ᵥ rc y) ⁻¹' O := by
    show Θ.P *ᵥ rc x ∈ O
    rw [hx]; exact hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, fun i => ⌊x i * ((N : ℝ) + 1)⌋, N.succ_ne_zero, ?_⟩
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmem : (fun i => ((⌊x i * ((N : ℝ) + 1)⌋ : ℤ) : ℝ) / ((N : ℝ) + 1)) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    have h1 := Int.floor_le (x i * ((N : ℝ) + 1))
    have h2 := Int.lt_floor_add_one (x i * ((N : ℝ) + 1))
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : x i - 1 / ((N : ℝ) + 1) < (⌊x i * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) := by
        rw [lt_div_iff₀ hpos, sub_mul, one_div_mul_cancel hpos.ne']
        linarith
      linarith
    · have : (⌊x i * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) ≤ x i := by
        rw [div_le_iff₀ hpos]; exact h1
      linarith
  have hin := hball hmem
  simp only [Set.mem_preimage] at hin
  convert hin using 2
  funext i
  simp [rq, rc]

theorem Klein.klein_theta_ratio_periodic (Θ : Klein K n g ι Rel) (i : ι) (z : Fin g → ℂ) (l : Fin n → ℤ)
    (hl : ∀ a, 8 ∣ l a) :
    Θ.θ i (z + Θ.P *ᵥ zc l) / Θ.θ Θ.o (z + Θ.P *ᵥ zc l) = Θ.θ i z / Θ.θ Θ.o z := by
  obtain ⟨ε, -, hε1, hε⟩ := Θ.per i l
  obtain ⟨ε', -, hε1', hε'⟩ := Θ.per Θ.o l
  rw [hε, hε', hε1 hl, hε1' hl, one_mul, mul_div_mul_left _ _ (exp_ne_zero _)]

theorem Klein.klein_theta_ratio_torsion_mod (Θ : Klein K n g ι Rel) {N : ℕ} (hN : N ≠ 0) (i : ι)
    (m : Fin n → ℤ) :
    Θ.θ i (Θ.P *ᵥ rq N m) / Θ.θ Θ.o (Θ.P *ᵥ rq N m)
      = Θ.θ i (Θ.P *ᵥ rq N (fun a => m a % (8 * N)))
        / Θ.θ Θ.o (Θ.P *ᵥ rq N (fun a => m a % (8 * N))) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have key : rq N m = rq N (fun a => m a % (8 * N)) + zc (fun a => 8 * (m a / (8 * N))) := by
    funext a
    simp only [rq, zc, Pi.add_apply]
    have h : ((m a : ℤ) : ℂ)
        = ((m a % (8 * N) : ℤ) : ℂ) + 8 * (N : ℂ) * ((m a / (8 * N) : ℤ) : ℂ) := by
      have := congrArg (fun t : ℤ => (t : ℂ)) (Int.emod_add_mul_ediv (m a) (8 * N)).symm
      push_cast at this ⊢
      linear_combination this
    rw [h]
    push_cast
    field_simp
  rw [key, Matrix.mulVec_add]
  exact Θ.klein_theta_ratio_periodic i _ _ (fun a => dvd_mul_right 8 _)

theorem ringEquiv_map_div_of_scaled (σ : ℂ ≃+* ℂ) {e e' a b a' b' : ℂ} (he : e ≠ 0) (he' : e' ≠ 0)
    (ha : σ (e * a) = e' * a') (hb : σ (e * b) = e' * b') : σ (a / b) = a' / b' := by
  rw [← mul_div_mul_left a b he, map_div₀, ha, hb, mul_div_mul_left _ _ he']

theorem Klein.ratio_algebraic [NumberField K] (Θ : Klein K n g ι Rel) {N : ℕ} (hN : N ≠ 0) (m i) :
    IsAlgebraic ℚ (Θ.θ i (Θ.P *ᵥ rq N m) / Θ.θ Θ.o (Θ.P *ᵥ rq N m)) := by
  classical
  set f : (Fin n → ℤ) → ℂ := fun m' => Θ.θ i (Θ.P *ᵥ rq N m') / Θ.θ Θ.o (Θ.P *ᵥ rq N m')
    with hf
  have hpos : (0 : ℤ) < 8 * N := by
    have : 0 < N := Nat.pos_of_ne_zero hN
    omega
  let S : Finset ℂ := (Finset.univ : Finset (Fin n → Fin (8 * N))).image
    (fun r => f (fun a => ((r a : ℕ) : ℤ)))
  have hS : ∀ m', f m' ∈ S := by
    intro m'
    have hr : ∀ a, (0 : ℤ) ≤ m' a % (8 * N) ∧ m' a % (8 * N) < 8 * N := fun a =>
      ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    let r : Fin n → Fin (8 * N) := fun a => ⟨(m' a % (8 * N)).toNat, by
      obtain ⟨h0, h1⟩ := hr a
      generalize m' a % (8 * (N : ℤ)) = t at h0 h1 ⊢
      omega⟩
    have hrr : (fun a => ((r a : ℕ) : ℤ)) = fun a => m' a % (8 * N) := by
      funext a; exact Int.toNat_of_nonneg (hr a).1
    have hfe : f m' = f (fun a => ((r a : ℕ) : ℤ)) := by
      rw [hrr]; exact Θ.klein_theta_ratio_torsion_mod hN i m'
    rw [hfe]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have horb : ∀ γ : ℂ ≃ₐ[K] ℂ, γ (f m) ∈ S := by
    intro γ
    obtain ⟨U, -, hU, -⟩ := Θ.law γ.toRingEquiv (fun z hz => γ.commutes ⟨z, hz⟩) N hN
    have he : γ (f m) = f (U *ᵥ m) :=
      ringEquiv_map_div_of_scaled γ.toRingEquiv (exp_ne_zero _) (exp_ne_zero _) (hU m i) (hU m Θ.o)
    rw [he]; exact hS _
  have hint : IsIntegral K (f m) := (orbit_deg (F := K) S horb).1
  exact (isIntegral_trans (R := ℚ) (A := K) (f m) hint).isAlgebraic

theorem Klein.relation_map (Θ : Klein K n g ι Rel) (σ : ℂ ≃+* ℂ) (hσ : ∀ z ∈ K, σ z = z)
    {J : Type} (t : J → ι) {Q : MvPolynomial J ℂ}
    (h : ∀ z, Θ.θ Θ.o z ≠ 0 → MvPolynomial.eval (fun s => Θ.θ (t s) z / Θ.θ Θ.o z) Q = 0) :
    ∀ z, Θ.θ Θ.o z ≠ 0 → MvPolynomial.eval (fun s => Θ.θ (t s) z / Θ.θ Θ.o z)
      (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  have hσ' : ∀ z ∈ K, σ.symm z = z := fun z hz => by
    conv_lhs => rw [← hσ z hz]
    exact σ.symm_apply_apply z
  have hrat : ∀ (N : ℕ) (m : Fin n → ℤ), N ≠ 0 → Θ.θ Θ.o (Θ.P *ᵥ rq N m) ≠ 0 →
      MvPolynomial.eval (fun s => Θ.θ (t s) (Θ.P *ᵥ rq N m) / Θ.θ Θ.o (Θ.P *ᵥ rq N m))
        (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
    intro N m hN h0
    obtain ⟨U, -, hU, -⟩ := Θ.law σ.symm hσ' N hN
    have h0' : Θ.θ Θ.o (Θ.P *ᵥ rq N (U *ᵥ m)) ≠ 0 := by
      intro hz
      have hUo := hU m Θ.o
      rw [hz, mul_zero, map_eq_zero_iff _ σ.symm.injective] at hUo
      exact mul_ne_zero (exp_ne_zero _) h0 hUo
    have hQ := h _ h0'
    have hfun : (fun s => Θ.θ (t s) (Θ.P *ᵥ rq N (U *ᵥ m)) / Θ.θ Θ.o (Θ.P *ᵥ rq N (U *ᵥ m)))
        = fun s => σ.symm (Θ.θ (t s) (Θ.P *ᵥ rq N m) / Θ.θ Θ.o (Θ.P *ᵥ rq N m)) :=
      funext fun s =>
        (ringEquiv_map_div_of_scaled σ.symm (exp_ne_zero _) (exp_ne_zero _) (hU m (t s)) (hU m Θ.o)).symm
    rw [hfun] at hQ
    rw [MvPolynomial.eval_map]
    have key : (σ : ℂ →+* ℂ) (MvPolynomial.eval₂ (RingHom.id ℂ)
        (fun s => σ.symm (Θ.θ (t s) (Θ.P *ᵥ rq N m) / Θ.θ Θ.o (Θ.P *ᵥ rq N m))) Q)
        = MvPolynomial.eval₂ (σ : ℂ →+* ℂ)
          (fun s => Θ.θ (t s) (Θ.P *ᵥ rq N m) / Θ.θ Θ.o (Θ.P *ᵥ rq N m)) Q := by
      rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      congr 1
      funext s
      simp
    rw [← key]
    have hQ' : MvPolynomial.eval₂ (RingHom.id ℂ)
        (fun s => σ.symm (Θ.θ (t s) (Θ.P *ᵥ rq N m) / Θ.θ Θ.o (Θ.P *ᵥ rq N m))) Q = 0 := hQ
    rw [hQ', map_zero]
  intro z hz
  by_contra hne
  have hcont : ∀ i, Continuous (Θ.θ i) := fun i => continuousOn_univ.mp (Θ.an i).continuousOn
  set F : (Fin g → ℂ) → ℂ := fun z => MvPolynomial.eval (fun s => Θ.θ (t s) z / Θ.θ Θ.o z)
      (MvPolynomial.map (σ : ℂ →+* ℂ) Q) with hF
  have hFc : ContinuousOn F {z | Θ.θ Θ.o z ≠ 0} := by
    have hv : ContinuousOn (fun z => fun s => Θ.θ (t s) z / Θ.θ Θ.o z) {z | Θ.θ Θ.o z ≠ 0} :=
      continuousOn_pi.mpr fun s =>
        (hcont _).continuousOn.div (hcont _).continuousOn fun z hz => hz
    exact (MvPolynomial.continuous_eval _).comp_continuousOn hv
  have hopen0 : IsOpen {z | Θ.θ Θ.o z ≠ 0} := isOpen_ne_fun (hcont _) continuous_const
  have hO : IsOpen ({z | Θ.θ Θ.o z ≠ 0} ∩ F ⁻¹' {0}ᶜ) :=
    hFc.isOpen_inter_preimage hopen0 isOpen_compl_singleton
  obtain ⟨N, m, hN, hm⟩ := Θ.exists_rat hO ⟨z, hz, hne⟩
  exact hm.2 (hrat N m hN hm.1)

end MumfordTateTateForms
