import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.Convergence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.e_orth
open ArtinGalois.Pair ArtinGalois.Aut

theorem hasSum_log {z : ℂ} (h : ‖z‖ < 1) : HasSum (fun k : ℕ => z ^ (k + 1) / (k + 1 : ℂ)) (-Complex.log (1 - z)) := by
  have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log h)
  simpa using this

variable {F : Type} [Field F] [NumberField F]

theorem norm_term (a b : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : ‖term a b z p‖ =
    ‖a p.1 (p.2 + 1)‖ * ‖b p.1 (p.2 + 1)‖ / ((p.2 + 1 : ℝ) * RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + z.re))) := by
  have q0 : (0 : ℝ) < RamanujanSelberg.q p.1 := ArtinGaloisProofs.WeakTransferDataEquality.q_pos p.1
  have a' : ‖((p.2 : ℂ) + 1)‖ = (p.2 : ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    simp
  have b' : (((p.2 : ℂ) + 1) * (1 + z)).re = ((p.2 : ℝ) + 1) * (1 + z.re) := by simp
  simp only [term, norm_div, norm_mul, norm_star]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, a', b']

theorem q_one (v : RamanujanSelberg.Pl F) : (1 : ℝ) < RamanujanSelberg.q v := SymplecticTransfer.one_lt_residueCard₇ v

theorem norm_le (a b : Dat F) (z : ℂ) (x : ℝ) (h : x ≤ z.re) (p : RamanujanSelberg.Pl F × ℕ) :
    ‖term a b z p‖ ≤ ‖term a a x p‖ + ‖term b b x p‖ := by
  rw [norm_term, norm_term, norm_term, ← add_div, Complex.ofReal_re]
  have k0 : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  refine div_le_div₀ (by positivity) ?_ (mul_pos k0 (Real.rpow_pos_of_pos (ArtinGaloisProofs.WeakTransferDataEquality.q_pos p.1) _)) ?_
  · nlinarith [norm_nonneg (a p.1 (p.2 + 1)), norm_nonneg (b p.1 (p.2 + 1)),
      sq_nonneg (‖a p.1 (p.2 + 1)‖ - ‖b p.1 (p.2 + 1)‖)]
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (q_one p.1).le (by nlinarith)) k0.le

theorem summable_term {a b : Dat F} (ha : Conv a) (hb : Conv b) {z : ℂ} (hz : 0 < z.re) :
    Summable fun p => term a b z p :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le a b z z.re le_rfl)
    ((ha _ hz).add (hb _ hz)))

theorem exp_Z {n m : ℕ} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp F (Fin m)} (hn : 0 < n) (hm : 0 < m) (hu : π.Unitary)
    (hu' : π'.Unitary) {S : Finset (RamanujanSelberg.Pl F)} {α : RamanujanSelberg.Pl F → Fin n → ℂ} {β : RamanujanSelberg.Pl F → Fin m → ℂ}
    (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat π' S β) {a b : Dat F} (ha : Conv a) (hb : Conv b)
    (e : ∀ v ∉ S, ∀ k, a v k = ∑ i, α v i ^ k ∧ star (b v k) = ∑ j, β v j ^ k)
    (e0 : ∀ v ∈ S, ∀ k, a v k * star (b v k) = 0) {L : ℂ → ℂ} (hL : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (Z a b z) = L (1 + z) := by
  set W : RamanujanSelberg.Pl F → ℂ := fun v => ∑' k, term a b z (v, k) with hW
  have hs := summable_term ha hb hz
  have h1 : HasSum W (Z a b z) := hs.hasSum.prod_fiberwise fun v => (hs.prod_factor v).hasSum
  have h2 := h1.cexp
  have loc : ∀ v ∉ S, (Complex.exp ∘ W) v = (RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v : ℂ) ^ (-(1 + z))))⁻¹ := by
    intro v hv
    set X : ℂ := (SymplecticTransfer.qv v : ℂ) ^ (-(1 + z)) with hX
    have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
    have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
    have nX : ‖X‖ < (SymplecticTransfer.qv v : ℝ)⁻¹ := by
      rw [hX, Complex.norm_cpow_eq_rpow_re_of_pos q0, ← Real.rpow_neg_one]
      refine Real.rpow_lt_rpow_of_exponent_lt q1 ?_
      simp
      linarith
    have lt : ∀ i j, ‖α v i * β v j * X‖ < 1 := fun i j => by
      have h := (RankinSelbergTheory.Main.js F n π S α hn hu hα).1 v hv i
      have h' := (RankinSelbergTheory.Main.js F m π' S β hm hu' hβ).1 v hv j
      have hp : ‖α v i‖ * ‖β v j‖ ≤ SymplecticTransfer.qv v := by
        nlinarith [sq_nonneg (‖α v i‖ - ‖β v j‖)]
      rw [norm_mul, norm_mul]
      calc ‖α v i‖ * ‖β v j‖ * ‖X‖ ≤ SymplecticTransfer.qv v * ‖X‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ < SymplecticTransfer.qv v * (SymplecticTransfer.qv v : ℝ)⁻¹ := mul_lt_mul_of_pos_left nX q0
        _ = 1 := mul_inv_cancel₀ q0.ne'
    have s : HasSum (fun k => term a b z (v, k)) (∑ i, ∑ j, -Complex.log (1 - α v i * β v j * X)) := by
      have t := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hasSum_log (lt i j)
      refine t.congr_fun fun k => ?_
      have eq : (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((k : ℂ) + 1) * (1 + z)))⁻¹ = X ^ (k + 1) := by
        rw [hX, ← q_eq v, ← Complex.cpow_neg, ← Complex.cpow_nat_mul]
        congr 1
        push_cast
        ring
      have ek : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      simp only [term]
      rw [(e v hv (k + 1)).1, (e v hv (k + 1)).2, div_mul_eq_div_div, div_eq_mul_inv _ (((RamanujanSelberg.q v : ℝ) : ℂ) ^ _), eq,
        Finset.sum_mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow]
      ring
    simp only [Function.comp_apply, hW, s.tsum_eq, RankinSelbergTheory.eul]
    rw [Complex.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have ne : 1 - α v i * β v j * X ≠ 0 := fun h => by
      have := lt i j
      rw [← sub_eq_zero.1 h] at this
      simp at this
    rw [Complex.exp_neg, Complex.exp_log ne]
  have one : ∀ v ∈ S, (Complex.exp ∘ W) v = 1 := fun v hv => by
    have t : ∀ k, term a b z (v, k) = 0 := fun k => by rw [term, e0 v hv (k + 1), zero_div]
    simp [hW, t]
  have h3 : HasProd (fun v : {v // v ∉ S} => (Complex.exp ∘ W) v.1) (Complex.exp (Z a b z)) := by
    refine (Subtype.val_injective.hasProd_iff ?_).2 h2
    intro v hv
    refine one v ?_
    by_contra h
    exact hv ⟨⟨v, h⟩, rfl⟩
  have h4 := hL (1 + z) (by simpa using hz)
  exact h3.unique (h4.congr_fun fun v => loc v.1 v.2)

theorem cont_Z {a b : Dat F} (ha : Conv a) (hb : Conv b) : ContinuousOn (fun x : ℝ => Z a b x) (Set.Ioi 0) := by
  intro x hx
  have h0 : 0 < x / 2 := half_pos hx
  have c : ContinuousOn (fun y : ℝ => Z a b y) (Set.Ici (x / 2)) := by
    refine continuousOn_tsum (fun p => ?_) ((ha _ h0).add (hb _ h0)) fun p y hy => norm_le a b y (x / 2) (by simpa using hy) p
    have q0 : ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ArtinGaloisProofs.WeakTransferDataEquality.q_pos p.1).ne'
    refine Continuous.continuousOn ?_
    simp only [term]
    refine continuous_const.div (continuous_const.mul ?_) fun y => mul_ne_zero (Nat.cast_add_one_ne_zero p.2) ?_
    · exact (by fun_prop : Continuous fun y : ℝ => ((p.2 : ℂ) + 1) * (1 + (y : ℂ))).const_cpow (Or.inl q0)
    · simp [Complex.cpow_eq_zero_iff, q0]
  exact (c.continuousAt (Ici_mem_nhds (half_lt_self hx))).continuousWithinAt

theorem lim_log {Y H : ℝ → ℂ} {c : ℂ} (hY : ContinuousOn Y (Set.Ioi 0)) (hH : Continuous H) (h0 : H 0 ≠ 0)
    (he : ∀ x, 0 < x → Complex.exp (Y x) = H x * Complex.exp (c * (Real.log (1 / x) : ℂ))) :
    Tendsto (fun x : ℝ => Y x / (Real.log (1 / x) : ℂ)) (𝓝[>] 0) (𝓝 c) := by
  have cR : Continuous fun x : ℝ => H x / H 0 := hH.div_const _
  have ev : ∀ᶠ x in 𝓝 (0 : ℝ), H x / H 0 ∈ Complex.slitPlane :=
    cR.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [h0, Complex.one_mem_slitPlane]))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  have sl : ∀ x ∈ Set.Ioo 0 δ, H x / H 0 ∈ Complex.slitPlane := fun x hx =>
    hδ (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  set W : ℝ → ℂ := fun x => Y x - c * (Real.log (1 / x) : ℂ) - Complex.log (H x / H 0) - Complex.log (H 0) with hW
  have cW : ContinuousOn W (Set.Ioo 0 δ) := by
    refine (((hY.mono fun x hx => hx.1).sub (continuousOn_const.mul ?_)).sub (cR.continuousOn.clog sl)).sub continuousOn_const
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ fun x hx => one_div_ne_zero hx.1.ne')
    exact continuousOn_const.div continuousOn_id fun x hx => hx.1.ne'
  have int : ∀ x ∈ Set.Ioo 0 δ, ∃ k : ℤ, W x = k * (2 * Real.pi * I) := fun x hx => by
    refine Complex.exp_eq_one_iff.1 ?_
    have r0 : H x / H 0 ≠ 0 := Complex.slitPlane_ne_zero (sl x hx)
    simp only [hW, Complex.exp_sub, he x hx.1, Complex.exp_log r0, Complex.exp_log h0]
    have hx0 : H x ≠ 0 := fun h => r0 (by simp [h])
    field_simp
  have const : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ, W x = W y := by
    have ci : ContinuousOn (fun x => (W x).im / (2 * Real.pi)) (Set.Ioo 0 δ) :=
      (Complex.continuous_im.comp_continuousOn cW).div_const _
    have val : ∀ x ∈ Set.Ioo 0 δ, ∀ k : ℤ, W x = k * (2 * Real.pi * I) → (W x).im / (2 * Real.pi) = k := fun x _ k h => by
      rw [h]
      simp
    intro x hx y hy
    obtain ⟨k, hk⟩ := int x hx
    obtain ⟨l, hl⟩ := int y hy
    rcases lt_trichotomy k l with h | h | h
    · exfalso
      obtain ⟨w, hw, e⟩ := isPreconnected_Ioo.intermediate_value hx hy ci
        (show ((k : ℝ) + 1 / 2) ∈ Set.Icc _ _ by
          rw [val x hx k hk, val y hy l hl]
          have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
          constructor <;> linarith)
      obtain ⟨j, hj⟩ := int w hw
      simp only [val w hw j hj] at e
      have : (2 * j : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = 2 * k + 1)
      omega
    · rw [hk, hl, h]
    · exfalso
      obtain ⟨w, hw, e⟩ := isPreconnected_Ioo.intermediate_value hy hx ci
        (show ((l : ℝ) + 1 / 2) ∈ Set.Icc _ _ by
          rw [val x hx k hk, val y hy l hl]
          have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
          constructor <;> linarith)
      obtain ⟨j, hj⟩ := int w hw
      simp only [val w hw j hj] at e
      have : (2 * j : ℤ) = 2 * l + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = 2 * l + 1)
      omega
  have x₁ : δ / 2 ∈ Set.Ioo 0 δ := ⟨half_pos δ0, half_lt_self δ0⟩
  have top : Tendsto (fun x : ℝ => Real.log (1 / x)) (𝓝[>] 0) atTop := by
    simpa [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have inv : Tendsto (fun x : ℝ => ((Real.log (1 / x))⁻¹ : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_inv_atTop_zero.comp top
  have inv' : Tendsto (fun x : ℝ => (((Real.log (1 / x))⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((Complex.continuous_ofReal.tendsto 0).comp inv)
  have hr : Tendsto (fun x : ℝ => W (δ / 2) + Complex.log (H x / H 0) + Complex.log (H 0)) (𝓝[>] 0)
      (𝓝 (W (δ / 2) + Complex.log (H 0 / H 0) + Complex.log (H 0))) :=
    ((tendsto_const_nhds.add ((cR.continuousAt.clog (by simp [h0, Complex.one_mem_slitPlane])).tendsto)).add_const _).mono_left
      nhdsWithin_le_nhds
  have main := (hr.mul inv').const_add c
  simp only [mul_zero, add_zero] at main
  refine main.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT δ0, top.eventually_gt_atTop 0] with x hx hl
  have h2 : W (δ / 2) = Y x - c * (Real.log (1 / x) : ℂ) - Complex.log (H x / H 0) - Complex.log (H 0) :=
    const _ x₁ _ hx
  have h3 : (Real.log (1 / x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  rw [h2, Complex.ofReal_inv]
  field_simp
  ring

end ArtinGaloisProofs.e_orth
