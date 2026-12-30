import Gln.AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.XiMajorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_xiQ
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ReductionTheory Metric GeneralLinearForms.Proofs₂.HarishChandraFunction_xi GeneralLinearForms.BoundedCoefficients

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

theorem lpG {n : ℕ} (hm : MatApi K (n + 1)) (L : LF μ d Kp) (F : GL (Fin (n + 1)) K → ℝ) (hF : Measurable F) (h0 : ∀ g, 0 ≤ F g) (C r p : ℝ) (C0 : 0 ≤ C) (p0 : 0 < p)
    (hr : d < r * p) (hC : ∀ (h : SL (n + 1) K), ∀ x ∈ Kp (n + 1), ∀ x' ∈ Kp (n + 1), ∀ t, h.1 = x * dg t * x' → F h.1 ≤ C * E t ^ r)
    (m : Measure (SL (n + 1) K)) [m.IsHaarMeasure] : MemLp (fun h => F h.1) (ENNReal.ofReal p) m := by
  have : BorelSpace (SL (n + 1) K) := ⟨rfl⟩
  set η := r * p - d with hη
  have η0 : 0 < η := sub_pos.2 hr
  have mv : Measurable (Subtype.val : SL (n + 1) K → GL (Fin (n + 1)) K) := continuous_subtype_val.measurable
  rw [memLp_iff]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using p0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal p0.le]
  on_goal 2 => exact (hF.comp mv).aestronglyMeasurable
  have pt : ∀ (h : SL (n + 1) K), ∀ x ∈ Kp (n + 1), ∀ x' ∈ Kp (n + 1), ∀ t, h.1 = x * dg t * x' →
      ‖F h.1‖ₑ ^ p ≤ ENNReal.ofReal (C ^ p * E t ^ (η + d)) := by
    intro h x hx x' hx' t e
    have E0 := E_pos t
    rw [Real.enorm_of_nonneg (h0 _), ENNReal.ofReal_rpow_of_nonneg (h0 _) p0.le]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (h0 _) (hC h x hx x' hx' t e) p0.le).trans (le_of_eq ?_))
    rw [Real.mul_rpow C0 (by positivity), ← Real.rpow_mul E0.le, hη, sub_add_cancel]
  let S : (Fin (n + 1) → ℤ) → Set (SL (n + 1) K) := fun l => {h | ∃ x ∈ Kp (n + 1), ∃ x' ∈ Kp (n + 1), ∃ t, h.1 = x * dg t * x' ∧
    ∀ i, ‖(t i).val‖ ∈ Set.Ico ((2 : ℝ) ^ l i) (2 ^ (l i + 1))}
  have cov : Set.univ ⊆ ⋃ l, S l := by
    intro h _
    obtain ⟨x, hx, x', hx', t, e⟩ := L.car _ h.1
    choose l hl using fun i => exists_mem_Ico_zpow (BruhatCellMinorBound.npos t i) (one_lt_two (α := ℝ))
    exact Set.mem_iUnion.2 ⟨l, x, hx, x', hx', t, e, hl⟩
  obtain ⟨V, hV, hv⟩ := vol L m _ (isCompact_setOf_entryBound (K := K) (n := n + 1) (((n + 1 : ℕ) : ℝ) * 2 * 1))
  set A := C ^ p * (((4 : ℝ) ^ (n + 1)) ^ (n + 1)) ^ (η + d) with hA
  have A0 : 0 ≤ A := by positivity
  set s := η / ((n + 1 : ℕ) : ℝ) with hs
  have s0 : 0 < s := by positivity
  have hS : ∀ l, ∫⁻ h in S l, ‖F h.1‖ₑ ^ p ∂m ≤
      ENNReal.ofReal A * V * ∏ j, ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ (l j).natAbs) ^ s) := by
    intro l
    rcases (S l).eq_empty_or_nonempty with h | ⟨h1, x1, hx1, x1', hx1', a, e1, ha⟩
    · simp [h]
    have E0 := E_pos a
    have b1 : ∫⁻ h in S l, ‖F h.1‖ₑ ^ p ∂m ≤ ∫⁻ _ in S l, ENNReal.ofReal (A * E a ^ η * E a ^ d) ∂m := by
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

theorem lpQ {n : ℕ} (hm : MatApi K (n + 1)) (L : LF μ d Kp) (Ξ : GL (Fin (n + 1)) K → ℝ) (hΞ : Measurable Ξ) (h0 : ∀ g, 0 ≤ Ξ g)
    (hb : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kp (n + 1), ∀ x' ∈ Kp (n + 1), ∀ t, Ξ (x * dg t * x') ≤ C * √(E t) ^ (d * θ))
    (p σ : ℝ) (s0 : 0 ≤ σ) (s1 : σ < 1 / 2) (hp : 2 < p * (1 - 2 * σ)) (m : Measure (SL (n + 1) K)) [m.IsHaarMeasure] :
    MemLp (fun h => Ξ h.1 * nd h.1 ^ (d * σ)) (ENNReal.ofReal p) m := by
  have p0 : 0 < p := by by_contra hc; nlinarith [not_lt.1 hc]
  have d1 : (0 : ℝ) < d := by exact_mod_cast L.pos
  set θ := (1 + 2 * σ + 2 / p) / 2 with hθ
  have q : 2 / p < 1 - 2 * σ := (div_lt_iff₀' p0).2 hp
  obtain ⟨C, C0, hC⟩ := hb θ (by positivity) (by rw [hθ]; linarith)
  set c1 : ℝ := (((n + 1 : ℕ) : ℝ) ^ 4) ^ (n + 1) with hc1
  have c0 : 0 < c1 := by positivity
  refine lpG hm L (fun g => Ξ g * nd g ^ (d * σ)) (hΞ.mul (continuous_nd.measurable.pow_const _)) (fun g => mul_nonneg (h0 g) (Real.rpow_nonneg (nd_nonneg₂ g) _))
    (C * c1 ^ (d * σ)) (d * (θ / 2 - σ)) p (by positivity) p0 ?_ (fun h x hx x' hx' t e => ?_) m
  · have : (θ / 2 - σ) * p = (p * (1 - 2 * σ) + 2) / 4 := by rw [hθ]; field_simp; ring
    rw [mul_assoc, this]; nlinarith
  · have E0 := E_pos t
    have h1 : ‖h.1.val.det‖ = 1 := by rw [show h.1.val.det = 1 from congrArg Units.val (MonoidHom.mem_ker.1 h.2), norm_one]
    have a2 := Real.rpow_le_rpow (nd_nonneg₂ _) (nd_mul_dg_mul_le_div ((L.cpt _).2 x hx).1 ((L.cpt _).2 x' hx').1 t (sl_prod L h hx hx' e) (e ▸ h1)) (by positivity : 0 ≤ d * σ)
    rw [e]
    refine (mul_le_mul (hC x hx x' hx' t) a2 (Real.rpow_nonneg (nd_nonneg₂ _) _) (by positivity)).trans (le_of_eq ?_)
    rw [Real.div_rpow c0.le E0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul E0.le, div_eq_mul_inv (c1 ^ _), ← Real.rpow_neg E0.le, mul_mul_mul_comm,
      ← Real.rpow_add E0]
    congr 2; ring

theorem xiQ (hmat : ReductionTheory.St_mat) (hnu : St_nu) (L : LF μ d Kp) (m : ℕ) : ∃ Ξ : GL (Fin (m + 1)) K → ℝ, MajorantWithLpBound d Ξ := by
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
  refine ⟨fun g => (X d D ν g).toReal, ⟨fun _ => ENNReal.toReal_nonneg, fun ν' σ Y W Ω a b c e f => maj hm L hD hν hX ν' σ Y W Ω a b c e f,
    lp hm L _ (X_meas hD hν).ennreal_toReal (fun _ => ENNReal.toReal_nonneg) hb', fun θ a b => ?_⟩,
    fun ν' σ Y W Ω a b c e f => exists_lintegral_compact_enorm_le_majorant hm L hD hν hX ν' σ Y W Ω a b c e f, fun p σ a b c μ' _ =>
    lpQ hm L _ (X_meas hD hν).ennreal_toReal (fun _ => ENNReal.toReal_nonneg) hb' p σ a b c μ'⟩
  obtain ⟨C, C0, h⟩ := hb' θ a b
  refine ⟨C, fun t π => ?_⟩
  have := h 1 (one_mem _) 1 (one_mem _) t
  rw [one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) (sqrt_le_modulusHalf_comp_perm t π) (by positivity)) C0)

theorem main : ReductionTheory.St_mat → GodementJacquet.St_nu → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lc2 → GodementJacquet.St_lin → ConverseTheoremPreliminaries.LocalCartanDecomposition → BoundedCoefficients.ExistsFinitePlaceXiFunction := by
  intro hmat hnu h1 h2 h3 h4 h5 k _ _ v m
  obtain ⟨_, ⟨μ, hμ⟩, -⟩ := h1 k v
  have L := h2 k v μ hμ
  have L2 := h3.2 k v
  refine xiQ (μ := μ) (Kp := KO v) hmat hnu ⟨hμ, one_pos, L.null, by simpa using L.scal, L2.nt, fun n => ?_,
    fun n => ⟨(L.cpt n).1, fun κ hκ => ⟨((L.cpt n).2 κ hκ).1, ((L.cpt n).2 κ hκ).2.1⟩⟩, L.iw, h5 k v, L2.perm, L2.up⟩ m
  obtain ⟨a, -, b, c⟩ := (h4 _ μ _ _ L).2 n n
  exact ⟨a, by simpa using b, by simpa using c⟩

end GeneralLinearForms.Proofs₂.BoundedCoefficients_xiQ
