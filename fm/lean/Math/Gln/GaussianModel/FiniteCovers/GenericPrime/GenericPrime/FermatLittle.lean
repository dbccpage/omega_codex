import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.FitExistence

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Cost
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z}

theorem excess_crossing_le {v : L.Place} {a : ℝ} {A B X K K' : L.Sub Unit} (oa : P.IsSubspaceOfW A) (ob : P.IsSubspaceOfW B) (ok : On P.sites K') (le : redAt v a K ≤ redAt v a K') :
    exc (redAt v a A) (redAt v a B) * cork K' ≤ exc A (X ⊔ K) + (rk (X ⊔ K) - rk (redAt v a X ⊔ redAt v a K)) + exc X (B ⊔ K') := by
  have ok' : On P.sitesᶜᶜ K' := by rwa [compl_compl]
  have e : exc (redAt v a A) (redAt v a B) * cork K' = exc (redAt v a A) (redAt v a (B ⊔ K')) := by
    have a₁ := rk_sup_add_inf (redAt v a A ⊔ redAt v a B) (redAt v a K')
    have a₂ := rk_sup_add_inf (redAt v a B) (redAt v a K')
    rw [rk_inf_redAt ((On _).sup (on_redAt oa) (on_redAt ob)) ok'] at a₁
    rw [rk_inf_redAt (on_redAt ob) ok'] at a₂
    rw [redAt_sup_indep ⟨_, ob, ok'⟩, exc, exc, ← sup_assoc, show cork K' = 1 - rk K' by simp [cork]]; linarith
  set φ := redAt v a
  rw [e, add_assoc, ← excess_spec_sup φ]
  refine (excess_triangle₄ _ (φ (X ⊔ K)) _).trans (add_le_add (φ.excess_spec_le ..) ((excess_triangle₄ _ (φ X ⊔ φ K) _).trans (add_le_add le_rfl ((excess_sup_le₂ ..).trans ?_))))
  rw [excess_eq_zero₂.2 (le.trans (φ.mono le_sup_right)), add_zero]; exact φ.excess_spec_le ..

variable [Linear Z] (T : Target P)

set_option maxHeartbeats 800000 in
theorem eventually_fermat : ∀ᶠ K in atTop, ∀ ⦃e δ m b Box N⦄, Small K e δ m → Standard T Box N b m e → ∀ c ∈ Icc e⁻¹ (3 * b), ∀ ξ ∈ Icc e⁻¹ (b / 4),
    letI S := around (ξ - 1 / 4) (31 / 100)
    ∃ f, MeanLE P S (18 * e) f ∧ Over P S fun ω => ∃ A B,
      IsFit P (window c) (exp (log δ⁻¹ + 1)) (fun ω' => Box (primeOf T ω' * primeOf T ω)) (rk (Box 1)) (3 * e) A ∧
      IsFit P (window (c + log ω.1)) (exp (log δ⁻¹ + 1 + log ω.1)) (fun ω' => Box (primeOf T ω')) (rk (Box 1)) (3 * e) B ∧
        exc (red P (exp ξ) ω A) (red P (exp ξ) ω B) ≤ f ω := by
  obtain ⟨u, remote⟩ := eventually_atTop.1 (eventually_remote T)
  filter_upwards [eventually_values T, eventually_ge_atTop (u + 1), eventually_ge_atTop (3200 * T.w : ℝ)] with K values k₁ k₂ e δ m b Box N sm st c hc ξ hξ
  have w := (Nat.ofNat_le_cast (α := ℝ)).2 T.le_w
  have pδ := sm.pos
  have pe := sm.e_pos
  have big := sm.le_inv
  have lg := sm.mul_log_le (C := 4) (by linarith)
  have lg₀ := sm.log_nonneg
  obtain ⟨c₁, c₂⟩ := hc
  obtain ⟨ξ₁, ξ₂⟩ := hξ
  have far := remote (ξ - 1 / 4) (by linarith)
  have hr : (31 / 100 : ℝ) ∈ Icc (1 / 50) (1 / 3) := by norm_num
  obtain ⟨ι, k, f, gates⟩ := st.exists_gates st.fine (by linarith)
  obtain ⟨t, et⟩ : ∃ t, t = log δ⁻¹ + 2 := ⟨_, rfl⟩
  obtain ⟨X, x⟩ := values sm st (c - t) ⟨by linarith, by linarith⟩
  set I := f.1.finite.toFinset
  let α (i) := (cellOf k i).indicator (stripOn T.H δ t δ)
  have o := isOpenProfile_stripOn T.H (ξ := t) (ℓ := δ) pδ.le
  have total : ∑ i ∈ I, mass (α i) = δ * δ / 2 := ((f.1.isPartition _).sum_mass o.profile.integrable).trans (T.mass_stripOn pδ.le)
  obtain ⟨Y, d, sum, costs, y⟩ := x t (by linarith) (by linarith) δ ⟨by linarith, le_rfl⟩ I (f.mono (by linarith) (by linarith [st.le.2])) (by simp [I])
  let loss (ω i) := rk (Y i ⊔ P.K T.w (α i)) - rk (red P (exp ξ) ω (Y i) ⊔ red P (exp ξ) ω (P.K T.w (α i)))
  have nn (ω i) : 0 ≤ loss ω i := (exc_nonneg ..).trans_eq (excess_spec_sup (red P (exp ξ) ω) (Y i) (P.K T.w (α i)))
  let g (ω) := 8 * T.w / (δ * δ) * ∑ i ∈ I, loss ω i
  have mean := MeanLE.cost_meanLE_of_liouville (P := P) (S := around (ξ - 1 / 4) (31 / 100)) (ε := e) (Δ := exp ξ)
    ((costs.const_mul (c := 8 * T.w / (δ * δ)) (by positivity)).le (by
    have a : exp t ≤ δ * exp ξ := by rw [← exp_log pδ, ← exp_add, exp_le_exp]; linarith [log_inv δ]
    calc _ = 16 * T.w * exp t := by field_simp; ring
      _ ≤ 16 * T.w * (δ * exp ξ) := by gcongr
      _ ≤ e * exp ξ * (1 / 100) := by nlinarith [sm.δ_le (i := 1) k₂, exp_pos ξ, mul_pos pe (exp_pos ξ)]
      _ ≤ _ := by gcongr; exact (far.weight _ hr).1)) (exp_pos ξ)
  have mean : MeanLE P (around (ξ - 1 / 4) (31 / 100)) e g := mean
  refine ⟨fun ω => 2 * g ω + 16 * e, mean_mono ((mean.const_mul zero_le_two).add (.const _)) (by linarith) fun _ => le_rfl, fun p mem => ?_⟩
  filter_upwards [far.ae hr p mem, P.M.crossing_all p (far.good hr p mem).good, ae_liesOver P.D p] with v ⟨hθ, eθ⟩ cross lies
  obtain ⟨p₁, p₂⟩ := abs_lt.1 (mem_around.1 mem).2
  have pθ := P.pos_θ (p, v)
  simp only [Plane.M_frob, Plane.M_K] at cross
  generalize P.θ (p, v) = θ at hθ eθ cross pθ
  dsimp only at pθ
  obtain ⟨Y', d', sum', -, y'⟩ := x (t + log p) (by linarith) (by linarith) (δ / 2) ⟨le_rfl, by linarith⟩ I
    ((f.mul_right θ⁻¹).mono (by rw [Z.pos_inv, pθ, abs_neg, abs_of_pos (by linarith)]; linarith) (by linarith [st.le.2]))
    (by simpa [I, Function.comp_def] using ((mul_right_surjective θ⁻¹).range_comp k).symm)
  have up (i) : (cellOf (fun z => k (z * θ⁻¹)) i).indicator (stripOn T.H (δ / 2) (t + log p) δ) = (2⁻¹ : ℝ) • Z.shift θ (α i) := by
    ext z
    have : z ∈ cellOf (fun z => k (z * θ⁻¹)) i ↔ z * θ⁻¹ ∈ cellOf k i := Set.ext_iff.1 ((Homeomorph.mulRight θ⁻¹).preimage_interior {z | k z = i}).symm z
    classical
    simp only [α, Pi.smul_apply, Flow.shift, indicator_apply, this, stripOn_apply, mul_mem_cancel_right (inv_mem hθ), Z.pos_mul, Z.pos_inv, pθ,
      smul_eq_mul, mem_Ioo, lt_add_neg_iff_add_lt, add_neg_lt_iff_lt_add, add_right_comm t δ]
    split_ifs <;> ring
  simp only [up, mass_smul, mass_shift] at y'
  have g₀ : 0 ≤ g (p, v) := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => nn ..)
  have pg : 0 < g (p, v) + e := by linarith
  obtain ⟨i, a, lt⟩ : ∃ i ∈ I, d i + 2 * d' i + T.w * loss (p, v) i / (g (p, v) + e) < mass (α i) := Finset.exists_lt_of_sum_lt <| by
    have : T.w * (∑ i ∈ I, loss (p, v) i) / (g (p, v) + e) ≤ δ * δ / 8 := (div_le_iff₀ pg).2
      (le_of_eq_of_le (b := δ * δ / 8 * g (p, v)) (by simp only [g]; field_simp) (by gcongr; linarith))
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]; linarith [mul_pos pδ pδ]
  obtain ⟨sub, d₀, low⟩ := y i a
  obtain ⟨-, d₀', high⟩ := y' i a
  have l₀ : 0 ≤ T.w * loss (p, v) i / (g (p, v) + e) := div_nonneg (mul_nonneg T.w.cast_nonneg (nn (p, v) i)) pg.le
  obtain ⟨τ, gate, near⟩ := gates θ ⟨hθ, by rw [pθ, abs_le]; constructor <;> linarith⟩ ⟨_, eθ⟩ i
  have near (z) (n : α i z ≠ 0) (y) (hy : y ∈ T.H) (py : |Z.pos y + (c - t)| ≤ 1 / 3) (g : GaussianInt) (eq : T.χ (z * θ) = T.χ y * g) :
      dist (τ • Box g) (N y) ≤ 3 * e ^ 5 := by
    obtain ⟨cell, n⟩ := indicator_apply_ne_zero.1 n
    obtain ⟨hz, pz⟩ := (stripOn_ne_zero.1 n).1
    have := abs_le.1 py
    refine near z ⟨hz, ?_⟩ (eq_of_mem_cellOf cell) y hy ?_ g eq <;> rw [abs_le] <;> constructor <;> linarith [pz.1, pz.2, sm.mem.2, this.1, this.2]
  obtain ⟨A, fa, -, ea⟩ := low (by linarith) (1 / 50) (by norm_num) τ gate (primeOf T (p, v)) fun z n y hy py g eq =>
    near z n y hy py g (by rw [T.mul _ (stripOn_ne_zero.1 (indicator_apply_ne_zero.1 n).2).1.1, eθ, eq])
  obtain ⟨B, fb, eb, -⟩ := high (by linarith) (1 / 50) (by norm_num) τ gate 1 fun z n y hy py g eq =>
    near (z * θ⁻¹) (right_ne_zero_of_mul n) y hy py g (by simpa using eq)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rwa [add_sub_cancel, show t - 1 = log δ⁻¹ + 1 by linarith] at fa
  · rw [show t + log p + (c - t) = c + log p by ring, show t + log p - 1 = log δ⁻¹ + 1 + log p by linarith] at fb
    simpa only [mul_one, window_eq] using fb
  have oα : IsOpenProfile (α i) := o.onOpen (isOpen_cellOf k i)
  have oβ := (oα.shift θ).smul (t := 2⁻¹) (by norm_num)
  have pm : 0 < mass (α i) := by linarith
  have mw : mass (α i) < T.w := (mass_mono oα.profile o.profile (indicator_le_self' fun z _ => o.1 z)).trans_lt (by
    rw [T.mass_stripOn pδ.le]; nlinarith [sm.mem.2])
  have pp : (0 : ℝ) < p := mod_cast p.2.pos
  have cross := cross T.w _ _ oα oβ mw (exp ξ) (exp_pos ξ) fun z n => by
    have n : α i (z * θ⁻¹) ≠ 0 := right_ne_zero_of_mul n.ne'
    obtain ⟨cell, n⟩ := indicator_apply_ne_zero.1 n
    have s := (stripOn_ne_zero.1 n).1
    have e : α i (z * θ⁻¹) = δ := (indicator_of_mem cell _).trans ((stripOn_apply ..).trans (ite_eq_left s))
    have l := s.2.1
    rw [Z.pos_mul, Z.pos_inv, pθ] at l
    have : exp ξ / Z.exp z ≤ δ / 2 := by
      rw [Flow.exp, ← exp_sub, ← le_log_iff_exp_le (by positivity), log_div pδ.ne' two_ne_zero]; linarith [log_inv δ, log_two_lt_d9]
    simp only [Pi.smul_apply, Flow.shift, e, smul_eq_mul]; linarith
  rw [mul_div_assoc] at cross
  have key := excess_crossing_le (X := Y i) (Aut.on_smul gate.2 fa.inW) (Aut.on_smul gate.2 fb.inW) (P.on_K _ _)
    (cross.le lies.regular (mul_pos (mul_pos (exp_pos ξ) (log_div_pos p)) lies.pos))
  have eb := (excess_mono₃ sub le_rfl).trans eb
  have fill : loss (p, v) i ≤ (g (p, v) + e) * (mass (α i) / T.w) := by
    have := (div_le_iff₀ pg).1 (show T.w * loss (p, v) i / (g (p, v) + e) ≤ mass (α i) by linarith)
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; linarith
  rw [(P.fibred oβ (by rw [mass_smul, mass_shift]; linarith)).jetCorank_eq_mass_div₂, mass_smul, mass_shift, mul_div_assoc] at key eb
  rw [(P.fibred oα mw).jetCorank_eq_mass_div₂] at ea
  have same : exc (red P (exp ξ) (p, v) (τ • A)) (red P (exp ξ) (p, v) (τ • B)) = exc (red P (exp ξ) (p, v) A) (red P (exp ξ) (p, v) B) := by
    simp only [red, ← Aut.smul_redAt, exc, ← Aut.loc_smul_sup, Aut.rk_loc_smul]
  rw [← same]
  have key := key.trans (add_le_add (add_le_add ea fill) eb)
  exact le_of_mul_le_mul_right (key.trans_eq (by ring)) (mul_pos (by norm_num) (div_pos pm (by linarith)))

end FiniteCoverTheory.Generic.Prime
