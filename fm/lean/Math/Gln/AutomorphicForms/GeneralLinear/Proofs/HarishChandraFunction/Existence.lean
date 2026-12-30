import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.CartanSizeBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ReductionTheory Metric

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

theorem sl_prod (L : LF μ d Kp) (h : SL n K) {x x' : GL (Fin n) K} (hx : x ∈ Kp n) (hx' : x' ∈ Kp n) {t : Fin n → Kˣ} (e : h.1 = x * dg t * x') :
    ∏ i, ‖(t i).val‖ = 1 := by
  have h1 : h.1.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.1 h.2)
  have h2 := congrArg norm h1
  rwa [e, Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, ((L.cpt n).2 x hx).2, ((L.cpt n).2 x' hx').2, BruhatCellMinorBound.det_dg_eq_prod,
    one_mul, mul_one, norm_one, norm_prod] at h2

theorem lp {n : ℕ} (hm : MatApi K (n + 1)) (L : LF μ d Kp) (Ξ : GL (Fin (n + 1)) K → ℝ) (hΞ : Measurable Ξ) (h0 : ∀ g, 0 ≤ Ξ g)
    (hb : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kp (n + 1), ∀ x' ∈ Kp (n + 1), ∀ t, Ξ (x * dg t * x') ≤ C * √(E t) ^ (d * θ))
    (p : ℝ) (hp : 2 < p) : ∃ ε : ℝ, 0 < ε ∧ ∀ m : Measure (SL (n + 1) K), m.IsHaarMeasure → MemLp (fun h => Ξ h.1 * AdaptedFunctions.sz h.1 ^ ε) (ENNReal.ofReal p) m := by
  have p0 : 0 < p := by linarith
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast L.pos
  set ε := (p - 2) / (8 * p) with hε
  have ε0 : 0 < ε := div_pos (by linarith) (by linarith)
  refine ⟨ε, ε0, fun m _ => ?_⟩
  have : BorelSpace (SL (n + 1) K) := ⟨rfl⟩
  obtain ⟨C, C0, hC⟩ := hb ((p + 2) / (2 * p)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  set η := d * (p - 2) / 4 - (p - 2) / 8 with hη
  have η0 : 0 < η := by rw [hη]; nlinarith
  set c1 : ℝ := 1 + 2 * ((n + 1 : ℕ) : ℝ) ^ 4 with hc1
  have c0 : 0 < c1 := by positivity
  have mv : Measurable (Subtype.val : SL (n + 1) K → GL (Fin (n + 1)) K) := continuous_subtype_val.measurable
  rw [memLp_iff]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (f := fun h : SL (n + 1) K => Ξ h.1 * AdaptedFunctions.sz h.1 ^ ε) (by simpa using p0) ENNReal.ofReal_ne_top ((hΞ.mul (sz_cont.measurable.pow_const ε)).comp mv).aestronglyMeasurable, ENNReal.toReal_ofReal p0.le]
  have pt : ∀ (h : SL (n + 1) K), ∀ x ∈ Kp (n + 1), ∀ x' ∈ Kp (n + 1), ∀ t, h.1 = x * dg t * x' →
      ‖Ξ h.1 * AdaptedFunctions.sz h.1 ^ ε‖ₑ ^ p ≤ ENNReal.ofReal ((C * c1 ^ ε) ^ p * E t ^ (η + d)) := by
    intro h x hx x' hx' t e
    have E0 := E_pos t
    have z0 : 0 < AdaptedFunctions.sz h.1 := one_pos.trans_le (sz1 _)
    have n0 : 0 ≤ Ξ h.1 * AdaptedFunctions.sz h.1 ^ ε := mul_nonneg (h0 _) (by positivity)
    rw [Real.enorm_of_nonneg n0, ENNReal.ofReal_rpow_of_nonneg n0 p0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 := hC x hx x' hx' t
    have a2 := Real.rpow_le_rpow (e ▸ z0.le) (sz_cartan_le_div ((L.cpt _).2 x hx).1 ((L.cpt _).2 x' hx').1 t (sl_prod L h hx hx' e)) ε0.le
    rw [← e] at a1 a2
    refine (Real.rpow_le_rpow n0 (mul_le_mul a1 a2 (by positivity) (by positivity)) p0.le).trans (le_of_eq ?_)
    rw [Real.div_rpow c0.le E0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul E0.le, div_eq_mul_inv (c1 ^ ε), ← Real.rpow_neg E0.le, mul_mul_mul_comm,
      ← Real.rpow_add E0, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul E0.le]
    congr 2
    rw [hη, hε]; field_simp; ring
  let S : (Fin (n + 1) → ℤ) → Set (SL (n + 1) K) := fun l => {h | ∃ x ∈ Kp (n + 1), ∃ x' ∈ Kp (n + 1), ∃ t, h.1 = x * dg t * x' ∧
    ∀ i, ‖(t i).val‖ ∈ Set.Ico ((2 : ℝ) ^ l i) (2 ^ (l i + 1))}
  have cov : Set.univ ⊆ ⋃ l, S l := by
    intro h _
    obtain ⟨x, hx, x', hx', t, e⟩ := L.car _ h.1
    choose l hl using fun i => exists_mem_Ico_zpow (BruhatCellMinorBound.npos t i) (one_lt_two (α := ℝ))
    exact Set.mem_iUnion.2 ⟨l, x, hx, x', hx', t, e, hl⟩
  obtain ⟨V, hV, hv⟩ := vol L m _ (isCompact_setOf_entryBound (K := K) (n := n + 1) (((n + 1 : ℕ) : ℝ) * 2 * 1))
  set A := (C * c1 ^ ε) ^ p * (((4 : ℝ) ^ (n + 1)) ^ (n + 1)) ^ (η + d) with hA
  have A0 : 0 ≤ A := by positivity
  set s := η / ((n + 1 : ℕ) : ℝ) with hs
  have s0 : 0 < s := by positivity
  have hS : ∀ l, ∫⁻ h in S l, ‖Ξ h.1 * AdaptedFunctions.sz h.1 ^ ε‖ₑ ^ p ∂m ≤
      ENNReal.ofReal A * V * ∏ j, ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ (l j).natAbs) ^ s) := by
    intro l
    rcases (S l).eq_empty_or_nonempty with h | ⟨h1, x1, hx1, x1', hx1', a, e1, ha⟩
    · simp [h]
    have E0 := E_pos a
    have b1 : ∫⁻ h in S l, ‖Ξ h.1 * AdaptedFunctions.sz h.1 ^ ε‖ₑ ^ p ∂m ≤ ∫⁻ _ in S l, ENNReal.ofReal (A * E a ^ η * E a ^ d) ∂m := by
      refine setLIntegral_mono measurable_const ?_
      rintro h ⟨x, hx, x', hx', t, e, ht⟩
      refine (pt h x hx x' hx' t e).trans (ENNReal.ofReal_le_ofReal ?_)
      have := Real.rpow_le_rpow (E_pos t).le (E_cmp t a fun i => ⟨rat_le (ht i) (ha i), rat_le (ha i) (ht i)⟩) (by positivity : 0 ≤ η + d)
      rw [Real.mul_rpow (by positivity) E0.le, Real.rpow_add E0, Real.rpow_natCast] at this
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
      rw [hA]; ring
    have b2 : S l ⊆ {h | ∃ κ ∈ Kp (n + 1), ∃ u ∈ {x : GL (Fin (n + 1)) K | HasEntriesBoundedBy (((n + 1 : ℕ) : ℝ) * 2 * 1) x}, h.1 = κ * dg a * u} := by
      rintro h ⟨x, hx, x', hx', t, e, ht⟩
      refine ⟨x, hx, dg (a⁻¹ * t) * x', entryBound_mul₅ (entryBound_diagonal _ fun j => ?_) ((L.cpt _).2 x' hx').1, by
        rw [e, ← mul_assoc, mul_assoc x (dg a), ← hm.dg.1, mul_inv_cancel_left]⟩
      have q1 := BruhatCellMinorBound.npos t j
      have q2 := BruhatCellMinorBound.npos a j
      simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, mul_inv, inv_inv]
      exact ⟨(inv_mul_le_iff₀ q2).2 (by linarith [rat_le (ht j) (ha j)]), (mul_inv_le_iff₀ q1).2 (rat_le (ha j) (ht j))⟩
    have b3 : E a ^ η ≤ ∏ j, (2 * (1 / 2 : ℝ) ^ (l j).natAbs) ^ s := by
      have : E a ^ η = ∏ _j : Fin (n + 1), E a ^ s := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul E0.le, hs, div_mul_cancel₀ _ (by positivity)]
      rw [this]
      have q := E_one a (sl_prod L h1 hx1 hx1' e1)
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => Real.rpow_le_rpow E0.le (shell (ha j) (q j).1 (q j).2) s0.le
    rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul A0] at b1
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    calc _ ≤ _ := b1
      _ = ENNReal.ofReal A * (m (S l) * ENNReal.ofReal (E a ^ d)) * ENNReal.ofReal (E a ^ η) := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul_right ((mul_le_mul_left (measure_mono b2) _).trans (hv a)) _) (ENNReal.ofReal_le_ofReal b3)
  rw [← setLIntegral_univ]
  refine lt_of_le_of_lt ((lintegral_mono_set cov).trans ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum hS))) ?_
  rw [ENNReal.tsum_mul_left, tsum_pi fun z => ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ z.natAbs) ^ s)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV.lt_top) (ENNReal.pow_lt_top (geo s s0))

theorem xi (hmat : ReductionTheory.St_mat) (hnu : St_nu) (L : LF μ d Kp) (m : ℕ) : ∃ Ξ : GL (Fin (m + 1)) K → ℝ, HarishChandraFunctionProperties d Ξ := by
  have hm := hmat K (m + 1)
  obtain ⟨ν, hν⟩ := hnu K (m + 1) _ (L.cpt _).1
  obtain ⟨D, hD⟩ := ModulusCharacterTriangular.exists_D hm _ (fun κ hκ => ((L.cpt _).2 κ hκ).1) (L.cpt _).1 (dec L)
  have hb : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kp (m + 1), ∀ x' ∈ Kp (m + 1), ∀ t,
      X d D ν (x * dg t * x') ≤ ENNReal.ofReal (C * √(E t) ^ (d * θ)) := fun θ a b => by
    obtain ⟨C, C0, h⟩ := X_tor hmat hnu L hD hν θ a b
    exact ⟨C, C0, fun x hx x' hx' t => by rw [X_right hm L hD _ _ hx', X_left hD hν _ _ hx]; exact h t⟩
  have hX : ∀ g, X d D ν g ≠ ⊤ := fun g => by
    obtain ⟨x, hx, x', hx', t, rfl⟩ := L.car _ g
    obtain ⟨C, -, h⟩ := hb 0 le_rfl one_pos
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h x hx x' hx' t)
  have hb' : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kp (m + 1), ∀ x' ∈ Kp (m + 1), ∀ t,
      (X d D ν (x * dg t * x')).toReal ≤ C * √(E t) ^ (d * θ) := fun θ a b => by
    obtain ⟨C, C0, h⟩ := hb θ a b
    exact ⟨C, C0, fun x hx x' hx' t => ENNReal.toReal_le_of_le_ofReal (by positivity) (h x hx x' hx' t)⟩
  refine ⟨fun g => (X d D ν g).toReal, fun _ => ENNReal.toReal_nonneg, fun ν' σ Y W Ω a b c e f => maj hm L hD hν hX ν' σ Y W Ω a b c e f,
    lp hm L _ (X_meas hD hν).ennreal_toReal (fun _ => ENNReal.toReal_nonneg) hb', fun θ a b => ?_⟩
  obtain ⟨C, C0, h⟩ := hb' θ a b
  refine ⟨C, fun t π => ?_⟩
  have := h 1 (one_mem _) 1 (one_mem _) t
  rw [one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) (sqrt_le_modulusHalf_comp_perm t π) (by positivity)) C0)

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
