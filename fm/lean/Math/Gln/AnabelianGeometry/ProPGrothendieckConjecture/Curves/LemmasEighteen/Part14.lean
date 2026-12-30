import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]

theorem norm_derivative_eval_eq_one {P : (Qb p)[X]} (h : ∀ i, ‖P.coeff i‖ ≤ 1) (h1 : ‖P.coeff 1‖ = 1) {w : Qb p} (hw : ‖w‖ < 1) : ‖(derivative P).eval w‖ = 1 := by
  have := ((r2_Gev (B := ⊤) (Q := derivative P) (fun i => ⟨trivial, by
    rw [coeff_derivative]; exact r2_mul (h _) (by exact_mod_cast norm_natCast_le_one (Qb p) (i + 1))⟩) (r2_Gid _)).2 w 0 hw.le (by simp)).2
  simp only [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, mul_one, sub_zero] at this
  have e := norm_add_eq_max_of_norm_ne_norm (x := (derivative P).eval w - P.coeff 1) (y := P.coeff 1) (by linarith)
  rw [sub_add_cancel, h1, max_eq_right (by linarith)] at e
  exact e

theorem r2_exp {T : Subring (Qb p)} (hT : ∀ x ∈ T, ‖x‖ ≤ 1) (iv : ∀ x ∈ T, ‖x‖ = 1 → x⁻¹ ∈ T) {S Ψ : (Qb p)[X]} (hS : ∀ i, S.coeff i ∈ T) (hΨ : ∀ i, Ψ.coeff i ∈ T)
    (S1 : ‖S.coeff 1‖ = 1) (Ψ1 : ‖Ψ.coeff 1‖ = 1) {w w' β : Qb p} (wT : w ∈ T) (hw : ‖w‖ < 1) {b : ℕ} (hb : b ≠ 0) (β0 : β ≠ 0) (β1 : ‖β‖ < 1) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1)
    (pe : ‖(p : Qb p)‖ ≤ ε * ‖β‖) (f : (S ^ p ^ b + C β * Ψ).eval w = 0) (f' : (S ^ p ^ b + C β * Ψ).eval w' = 0) (hx : ‖w' - w‖ ^ (p ^ b - 1) = ‖β‖) :
    ∃ D : Qb p, D ^ (p ^ b - 1) * (derivative S).eval w ^ p ^ b = -β * (derivative Ψ).eval w ∧ ‖(w' - w) / D - 1‖ < 1 ∧
      ∃ A : (Qb p)[X], (∀ i, A.coeff i ∈ T) ∧ ‖w' - w - D - D ^ 2 * A.eval D‖ ≤ ε := by
  have q1 : 1 < p ^ b := Nat.one_lt_pow hb (Fact.out : p.Prime).one_lt
  have m0 : p ^ b - 1 ≠ 0 := by omega
  have dT : ∀ P : (Qb p)[X], (∀ i, P.coeff i ∈ T) → (derivative P).eval w ∈ T := fun P h =>
    eval_mem_subring_of_coeff_mem (fun i => by rw [coeff_derivative]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))) wT
  have sT := dT S hS
  have tT := dT Ψ hΨ
  have s1 := norm_derivative_eval_eq_one (fun i => hT _ (hS i)) S1 hw
  have t1 := norm_derivative_eval_eq_one (fun i => hT _ (hΨ i)) Ψ1 hw
  obtain ⟨Q, hQ, eQ⟩ := r2_tay hS wT
  obtain ⟨U, hU, eU⟩ := r2_tay hΨ wT
  generalize (derivative S).eval w = s at *
  generalize (derivative Ψ).eval w = t at *
  have s0 : s ≠ 0 := by rintro rfl; simp at s1
  have t0 : t ≠ 0 := by rintro rfl; simp at t1
  have key : ∀ D : Qb p, D ^ (p ^ b - 1) * s ^ p ^ b = -β * t → D ≠ 0 ∧ ‖D‖ < 1 ∧ ‖(w' - w) / D‖ = 1 ∧ ∀ B : Subring (Qb p), T ≤ B → D ∈ B → ∃ g ∈ nonexpansiveDiscMapsPreserving B, ∃ h ∈ nonexpansiveDiscMapsPreserving B,
      ‖(w' - w) / D - (((w' - w) / D + D * g ((w' - w) / D)) ^ p ^ b - D * h ((w' - w) / D))‖ ≤ ε := fun D hD => by
    have n := congrArg norm hD
    simp only [norm_mul, norm_pow, s1, t1, norm_neg, one_pow, mul_one] at n
    have D0 : D ≠ 0 := by rintro rfl; simp [m0, β0, t0] at hD
    have D1 : ‖D‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) m0).1 (n ▸ β1)
    have nx : ‖w' - w‖ = ‖D‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) m0).1 (hx.trans n.symm)
    have un : ‖(w' - w) / D‖ = 1 := by rw [norm_div, nx, div_self (norm_ne_zero_iff.2 D0)]
    refine ⟨D0, D1, un, fun B TB DB => ?_⟩
    have G : ∀ (P : (Qb p)[X]) (c : Qb p), (∀ i, P.coeff i ∈ T) → c ∈ T → ‖c‖ = 1 → (fun u => u ^ 2 * P.eval (D * u) * c⁻¹) ∈ nonexpansiveDiscMapsPreserving B := fun P c h1 h2 h3 =>
      mul_mem (mul_mem (pow_mem (r2_Gid B) 2) (r2_Gev (fun i => ⟨TB (h1 i), hT _ (h1 i)⟩) (mul_mem (r2_Gc DB D1.le) (r2_Gid B))))
        (r2_Gc (TB (iv c h2 h3)) (hT _ (iv c h2 h3)))
    refine ⟨_, G Q s hQ sT s1, _, G U t hU tT t1, ?_⟩
    have gn := ((G Q s hQ sT s1).2 _ _ un.le un.le).1
    obtain ⟨u, hu⟩ : ∃ u, u = (w' - w) / D := ⟨_, rfl⟩
    rw [← hu] at un gn ⊢
    obtain rfl : w' = D * u + w := by rw [hu]; field_simp; ring
    have yn : ‖u + D * (u ^ 2 * Q.eval (D * u) * s⁻¹)‖ ≤ 1 := r2_add un.le (r2_mul D1.le gn)
    have ey : S.eval (D * u + w) = S.eval w + s * D * (u + D * (u ^ 2 * Q.eval (D * u) * s⁻¹)) := by rw [eQ]; field_simp; ring
    generalize u + D * (u ^ 2 * Q.eval (D * u) * s⁻¹) = y at *
    have Sn := hT _ (eval_mem_subring_of_coeff_mem hS wT)
    obtain ⟨r, hr, er⟩ := r2_frob Sn (r2_mul (r2_mul s1.le D1.le) yn) b
    simp only [eval_add, eval_mul, eval_pow, eval_C] at f f'
    have dq : D ^ p ^ b = D ^ (p ^ b - 1) * D := by rw [← pow_succ, Nat.sub_add_cancel q1.le]
    rw [ey, er, eU, mul_pow, mul_pow, dq] at f'
    have : u - (y ^ p ^ b - D * (u ^ 2 * U.eval (D * u) * t⁻¹)) = (p / β) * (-S.eval w * s * y * r * t⁻¹) := by
      refine mul_left_cancel₀ D0 ?_
      field_simp
      refine mul_left_cancel₀ D0 ?_
      linear_combination f' - f - D * y ^ p ^ b * hD
    rw [this]
    refine r2_mul ?_ (r2_mul (r2_mul (r2_mul (r2_mul (by simpa using Sn) s1.le) yn) hr) (by simp [t1]))
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 β0)]; exact pe
  obtain ⟨D₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq (-β * t / s ^ p ^ b) (Nat.pos_of_ne_zero m0)
  rw [eq_div_iff (pow_ne_zero _ s0)] at h₀
  obtain ⟨D0, D1, un, k⟩ := key D₀ h₀
  obtain ⟨g, hg, h, hh, l⟩ := k ⊤ le_top trivial
  obtain ⟨ζ, z1, zn, lz⟩ : ∃ ζ : Qb p, ζ ^ (p ^ b - 1) = 1 ∧ ‖ζ‖ = 1 ∧ ‖(w' - w) / D₀ - ζ‖ < 1 := by
    generalize (w' - w) / D₀ = u at *
    refine r2_near un ?_
    have a1 := (r2_mul (a := D₀) le_rfl (hg.2 u u un.le un.le).1).trans_lt D1
    have a2 := (r2_mul (a := D₀) le_rfl (hh.2 u u un.le un.le).1).trans_lt D1
    have a3 := norm_pow_sub_pow_le_norm_sub₄ (r2_add un.le a1.le) un.le (p ^ b)
    rw [add_sub_cancel_left] at a3
    have a4 := norm_sub_lt_of_lt_of_lt₂ (norm_sub_lt_of_lt_of_lt₂ a2 (a3.trans_lt a1)) (l.trans_lt e1)
    have : D₀ * h u - ((u + D₀ * g u) ^ p ^ b - u ^ p ^ b) - (u - ((u + D₀ * g u) ^ p ^ b - D₀ * h u)) = (u ^ (p ^ b - 1) - 1) * u := by
      rw [sub_mul, ← pow_succ, Nat.sub_add_cancel q1.le]; ring
    rwa [this, norm_mul, un, mul_one] at a4
  have z0 : ζ ≠ 0 := by rintro rfl; simp at zn
  have h₁ : (ζ * D₀) ^ (p ^ b - 1) * s ^ p ^ b = -β * t := by rw [mul_pow, z1, one_mul, h₀]
  have u1 : ‖(w' - w) / (ζ * D₀) - 1‖ < 1 := by
    have : (w' - w) / (ζ * D₀) - 1 = ((w' - w) / D₀ - ζ) / ζ := by field_simp
    rwa [this, norm_div, zn, div_one]
  refine ⟨ζ * D₀, h₁, u1, ?_⟩
  generalize ζ * D₀ = D at *
  obtain ⟨D0, D1, un, k⟩ := key D h₁
  let B := (eval₂RingHom T.subtype D).range
  have mB : ∀ x ∈ B, ∃ A : (Qb p)[X], (∀ i, A.coeff i ∈ T) ∧ A.eval D = x := by
    rintro _ ⟨A, rfl⟩
    exact ⟨A.map T.subtype, fun i => by rw [coeff_map]; exact (A.coeff i).2, by rw [eval_map]; rfl⟩
  have DB : D ∈ B := ⟨X, by simp⟩
  obtain ⟨g, hg, h, hh, l⟩ := k B (fun x hx => ⟨C ⟨x, hx⟩, by simp⟩) DB
  obtain ⟨a, ha, la⟩ := r2_iter (B := B) (fun x hx => by
    obtain ⟨A, hA, rfl⟩ := mB x hx
    exact r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (fun i => r2_O.2 (hT _ (hA i))) (r2_O.2 D1.le))) DB D1 hg hh u1 hb e0 e1 l
  obtain ⟨A, hA, rfl⟩ := mB a ha
  refine ⟨A, hA, ?_⟩
  have : w' - w - D - D ^ 2 * A.eval D = ((w' - w) / D - (1 + D * A.eval D)) * D := by field_simp; ring
  rw [this]; exact r2_mul la D1.le

theorem r2_p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem hasValuationEq_mul {a c : Qb p} {r s : ℝ} (h : HasValuationEq a r) (k : HasValuationEq c s) : HasValuationEq (a * c) (r + s) := by
  rw [HasValuationEq] at *; rw [norm_mul, h, k, ← Real.rpow_add (by linarith [r2_p1 (p := p)])]; congr 1; ring
theorem hasValuationEq_pow {a : Qb p} {r : ℝ} (h : HasValuationEq a r) (n : ℕ) : HasValuationEq (a ^ n) (n * r) := by
  rw [HasValuationEq] at *; rw [norm_pow, h, ← Real.rpow_mul_natCast (by positivity)]; congr 1; ring
theorem eq_of_hasValuationEq_of_norm_eq {a c : Qb p} {r s : ℝ} (h : HasValuationEq a r) (k : HasValuationEq c s) (e : ‖a‖ = ‖c‖) : r = s := by
  rw [HasValuationEq] at *; rw [h, k] at e
  have := (Real.rpow_right_inj (by linarith [r2_p1 (p := p)]) (r2_p1 (p := p)).ne').1 e
  linarith
theorem ne_zero_of_hasValuationEq {a : Qb p} {r : ℝ} (h : HasValuationEq a r) : a ≠ 0 := by
  rw [← norm_pos_iff, h]; exact Real.rpow_pos_of_pos (by linarith [r2_p1 (p := p)]) _

theorem r2_df {K : IntermediateField ℚ_[p] (Qb p)} {E : ℕ} (E0 : E ≠ 0) (hK : ∀ a ∈ K, a ≠ 0 → ∃ n : ℤ, HasValuationEq a (n / E)) (F : IntermediateField K (Qb p)) [FiniteDimensional K F]
    (z : F) (hz : HasValuationEq z.1 (1 / (E * Module.finrank K F))) (σ : Qb p ≃ₐ[K] Qb p) (y : F) : ‖σ y - y‖ ≤ ‖y.1‖ * ‖σ z / z - 1‖ := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = Module.finrank K F := ⟨_, rfl⟩
  rw [← hq] at hz
  have q0 : 0 < q := hq ▸ Module.finrank_pos
  have big : ∀ (a : Fin q → K) (i : Fin q), ‖(a i).1 * z.1 ^ i.1‖ ≤ ‖∑ j, (a j).1 * z.1 ^ j.1‖ := fun a i => by
    by_cases h : a i = 0
    · simp [h]
    rw [← Finset.sum_filter_of_ne (p := fun j => a j ≠ 0) (fun j _ n e => n (by simp [e])),
      norm_sum_eq_sup'_of_pairwise_ne ⟨i, by simpa using h⟩ fun j hj k hk n e => n ?_]
    · exact Finset.le_sup' (fun j => ‖(a j).1 * z.1 ^ j.1‖) (by simpa using h)
    obtain ⟨m, hm⟩ := hK _ (a j).2 (by simpa using hj)
    obtain ⟨m', hm'⟩ := hK _ (a k).2 (by simpa using hk)
    have := eq_of_hasValuationEq_of_norm_eq (hasValuationEq_mul hm (hasValuationEq_pow hz j)) (hasValuationEq_mul hm' (hasValuationEq_pow hz k)) e
    have e2 : (m * q + j.1 : ℤ) = m' * q + k.1 := by
      have : (m * q + j.1 : ℝ) = m' * q + k.1 := by
        have : (E : ℝ) ≠ 0 := by positivity
        have : (q : ℝ) ≠ 0 := by positivity
        field_simp at *
        linarith
      exact_mod_cast this
    have e3 := congrArg (· % (q : ℤ)) e2
    simp only [Int.mul_add_emod_self_right] at e3
    rw [Int.emod_eq_of_lt (by positivity) (by simp), Int.emod_eq_of_lt (by positivity) (by simp)] at e3
    exact Fin.ext (by exact_mod_cast e3)
  have z0 := ne_zero_of_hasValuationEq hz
  have co : ∀ a : Fin q → K, (∑ j, a j • z ^ j.1 : F).1 = ∑ j, (a j).1 * z.1 ^ j.1 := fun a => by
    rw [IntermediateField.coe_sum]; rfl
  have li : LinearIndependent K fun i : Fin q => z ^ i.1 := Fintype.linearIndependent_iff.2 fun a h i => by
    have := big a i
    rw [← co, h] at this
    simpa [z0] using norm_le_zero_iff.1 (this.trans_eq norm_zero)
  have : Nonempty (Fin q) := ⟨⟨0, q0⟩⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ((li.span_eq_top_of_card_eq_finrank (by simpa using hq)).ge (Submodule.mem_top (x := y)))
  rw [co, map_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  have : σ ((a i).1 * z.1 ^ i.1) - (a i).1 * z.1 ^ i.1 = (a i).1 * z.1 ^ i.1 * ((σ z / z) ^ i.1 - 1 ^ i.1) := by
    rw [map_mul, map_pow, show σ (a i).1 = (a i).1 from σ.commutes (a i), div_pow]; field_simp; simp
  rw [this, norm_mul]
  exact mul_le_mul (big a i) (norm_pow_sub_pow_le_norm_sub₄ (by rw [norm_div, norm_algEquiv_apply_padicAlgCl, div_self (norm_ne_zero_iff.2 z0)]) (by simp) _) (norm_nonneg _) (norm_nonneg _)
end ProPGrothendieck.CurveTowers.R
