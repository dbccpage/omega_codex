import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.GaloisActionWeilPairing

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

theorem rowMatrix_mulVec_apply (P x : Fin 2 → ℂ) (i : Fin 1) :
    ((Matrix.of fun _ => P : Matrix (Fin 1) (Fin (1 + 1)) ℂ) *ᵥ x) i = x 0 * P 0 + x 1 * P 1 := by
  change ∑ j : Fin 2, P j * x j = _
  rw [Fin.sum_univ_two]; ring
theorem dotProduct_fin_one (u v : Fin 1 → ℂ) : u ⬝ᵥ v = u 0 * v 0 := by simp [dotProduct]
theorem kleinForms_form_apply (x y : Fin 2 → ℂ) : IntMatrixBilinearForm (n := 1 + 1) !![0, -1; 1, 0] x y = x 1 * y 0 - x 0 * y 1 := by
  change IntMatrixBilinearForm (n := 2) _ x y = _
  simp [IntMatrixBilinearForm, Fin.sum_univ_two]; ring

open MvPolynomial in
theorem IsSig.sigma_quotients_algebraically_dependent (h : IsSig t s P η) (u : Option (Fin 1) → Fin 4) : ∃ Q : MvPolynomial (Option (Fin 1)) ℂ, Q ≠ 0 ∧
    ∀ z, s 0 z ≠ 0 → eval (fun a => s (u a) z / s 0 z) Q = 0 := by
  by_cases e : ∃ a, u a = 0
  · obtain ⟨a, e⟩ := e
    exact ⟨X a - 1, fun k => by simpa using congrArg (eval 0) k, fun z hz => by simp [e, hz]⟩
  push Not at e
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (e none)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (e (some 0))
  refine ⟨X none ^ 2 - X (some 0) ^ 2 + C (![0, 1, t] i - ![0, 1, t] j), fun k => ?_, fun z hz => ?_⟩
  · have a := congrArg (eval 0) k
    have b := congrArg (eval (Pi.single none 1)) k
    simp at a b; simp [a] at b
  · simp only [map_add, map_sub, map_pow, eval_X, eval_C, ← hi, ← hj]
    field_simp
    linear_combination h.sq i z - h.sq j z

theorem IsSig.klein (h : IsSig t s P η) (K : IntermediateField ℚ ℂ) (ht : t ∈ K)
    (add : ∀ i j, ∃ c : Fin 4 × Fin 4 × Fin 4 × Fin 4 → K, ∀ z w, s i (z + w) * s j (z - w) =
      ∑ p, (c p : ℂ) * (s p.1 z * s p.2.1 z * (s p.2.2.1 w * s p.2.2.2 w)))
    (riemannTheta₂ : ∀ i j, ∃ (p q : Fin 4) (κ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K), s p 0 ≠ 0 ∧ s q 0 ≠ 0 ∧ ∀ z c a,
      s i (z + c) * s j (z - c) * (s p a * s q a) =
        ∑ r, ∑ r', ∑ u, ∑ u', (κ r r' u u' : ℂ) * (s r z * s r' z * (s u (a + c) * s u' (a - c))))
    (null : ∀ i, ∃ Nu : Fin 4 → K, ∀ z, s i z ^ 4 = ∑ p, (Nu p : ℂ) * s p (z + z)) :
    ∃ Θ : Klein K (1 + 1) 1 (Fin 4) fun _ _ _ => True, Θ.o = 0 ∧ Θ.E = !![0, -1; 1, 0] ∧ Θ.P = Matrix.of (fun _ => P) ∧
      Θ.η = Matrix.of (fun _ => η) ∧ Θ.θ = fun i z => s i (z 0) := by
  have ad : ∀ σ : ℂ →+* ℂ, (∀ z ∈ K, σ z = z) → AddL σ s := fun σ hσ i j =>
    let ⟨c, e⟩ := add i j; ⟨fun p => c p, fun p => hσ _ (c p).2, e⟩
  refine ⟨{
    o := 0
    θ := fun i z => s i (z 0)
    P := Matrix.of fun _ => P
    η := Matrix.of fun _ => η
    E := !![0, -1; 1, 0]
    an := fun i z _ => AnalyticAt.comp (f := fun z : Fin 1 → ℂ => z 0) ((h.an i).analyticAt _)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z)
    onto := fun z => ?_
    unit := ?_
    leg := fun x y => ?_
    per := fun i l => ?_
    riemannTheta₂ := fun i j => let ⟨p, q, κ, a, b, e⟩ := riemannTheta₂ i j; ⟨p, q, κ, a, b, fun z c a => e (z 0) (c 0) (a 0)⟩
    even := Fin.cases ⟨0, -1, fun z => by simpa using h.odd (z 0)⟩ fun i => ⟨i.succ, 1, fun z => by simpa using h.even i (z 0)⟩
    null := fun i => let ⟨N, e⟩ := null i; ⟨N, fun z => e (z 0)⟩
    nz := fun z => h.exists_sigma_ne_zero _
    ne := let ⟨z, e⟩ := h.exists_sigma_zero_ne_zero; ⟨fun _ => z, e⟩
    inj := fun x y c e a => ?_
    imm := fun z v c e => ?_
    dep := fun u => let ⟨Q, a, b⟩ := h.sigma_quotients_algebraically_dependent u; ⟨Q, a, fun z => b _⟩
    law := fun σ hσ N hN => ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨a, b, e⟩ := h.periods_span_real (z 0)
    exact ⟨![a, b], funext fun i => by rw [rowMatrix_mulVec_apply, Subsingleton.elim i 0, e]; rfl⟩
  · exact (isUnit_iff_isUnit_det (n := Fin 2) _).2 (by simp)
  · simp only [dotProduct_fin_one, rowMatrix_mulVec_apply, kleinForms_form_apply]
    linear_combination (x 1 * y 0 - x 0 * y 1) * h.leg
  · obtain ⟨ε, a, b, e⟩ := h.lat i (l 0) (l 1)
    refine ⟨ε, by rcases sq_eq_one_iff.1 a with r | r <;> simp [r],
      fun k => b (Dvd.dvd.trans (by norm_num) (k 0)) (Dvd.dvd.trans (by norm_num) (k 1)), fun z => ?_⟩
    simp only [dotProduct_fin_one, rowMatrix_mulVec_apply, Pi.add_apply, Pi.smul_apply, zc, smul_eq_mul, e]
    congr 3; ring
  · simp only [rowMatrix_mulVec_apply, rc] at e
    obtain ⟨m, n, e1, e2⟩ := h.zeroR (a := x 0 - y 0) (b := x 1 - y 1)
      (by convert h.sub_apply_eq_zero_of_proportional (ad (.id _) fun _ _ => rfl) e using 2; push_cast; ring)
    fin_cases a
    exacts [⟨m, e1⟩, ⟨n, e2⟩]
  · refine funext fun i => ?_
    rw [Subsingleton.elim i 0]
    refine h.eq_zero_of_deriv_mul_eq_mul (z 0) (v 0) c fun i => ?_
    have k : fderiv ℂ (fun z : Fin 1 → ℂ => s i (z 0)) z = _ :=
      ((h.an i (z 0)).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_apply (𝕜 := ℂ) 0 z)).fderiv
    rw [← e i, k]
    simp
  · obtain ⟨U, a, b⟩ := h.exists_galois_matrix_weil_pairing (ad σ hσ) (hσ t ht) N hN
    refine ⟨U, trivial, fun m i => ?_, fun m m' => ?_⟩
    · simp only [dotProduct_fin_one, rowMatrix_mulVec_apply]; exact a m i
    · simp only [kleinForms_form_apply]; exact b m m'

end MumfordTateTateForms.LG
