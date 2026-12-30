import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem pow_dvd_sub_one_iff_toZModPow_eq_one (N : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ N ∣ x - 1 ↔ PadicInt.toZModPow N x = 1 := by
  rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := p) N), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem pow_dvd_units_zpow_sub_one (N : ℕ) (u : ℤ_[p]ˣ) (h : (p : ℤ_[p]) ^ N ∣ (u : ℤ_[p]) - 1) (m : ℤ) :
    (p : ℤ_[p]) ^ N ∣ ((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  rw [pow_dvd_sub_one_iff_toZModPow_eq_one] at h ⊢
  have hu : Units.map (PadicInt.toZModPow (p := p) N).toMonoidHom u = 1 :=
    Units.ext (by simpa using h)
  have e : Units.map (PadicInt.toZModPow (p := p) N).toMonoidHom (u ^ m) = 1 := by
    rw [map_zpow, hu, one_zpow]
  have := congrArg Units.val e
  rw [Units.coe_map, Units.val_one] at this
  exact this

theorem map_inertiaCyclotomicChar_zpow (σ : padicInertiaSubgroup p) (m : ℤ) :
    (rankOneBaseCp p).ι (((inertiaCyclotomicChar p σ ^ m : ℤ_[p]ˣ) : ℤ_[p])) = cyclotomicCharCp p σ ^ m := by
  have := Units.val_zpow_eq_zpow_val (Units.map (rankOneBaseCp p).ι.toMonoidHom (inertiaCyclotomicChar p σ)) m
  rw [← map_zpow] at this
  show _ = (rankOneBaseCp p).ι _ ^ m
  rw [Units.coe_map, Units.coe_map] at this
  exact this

theorem chiC_ne0 (σ : padicInertiaSubgroup p) : cyclotomicCharCp p σ ≠ 0 := by
  show (rankOneBaseCp p).ι _ ≠ 0
  exact (Units.map (rankOneBaseCp p).ι.toMonoidHom (inertiaCyclotomicChar p σ)).ne_zero

theorem cyclotomicCharCp_ne_one (σ : padicInertiaSubgroup p) (h : inertiaCyclotomicChar p σ ≠ 1) : cyclotomicCharCp p σ ≠ 1 := by
  intro hc
  apply h
  rw [cyclotomicCharCp, ← map_one (algebraMap ℚ_[p] ℂ_[p])] at hc
  have h1 := (algebraMap ℚ_[p] ℂ_[p]).injective hc
  have h2 : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := Subtype.ext (by simpa using h1)
  exact Units.val_eq_one.1 h2

theorem tendsto_zero_cofinite_of_finite_index {K : Type} [Finite K] (v : K → ℂ_[p]) : tendstoZeroCofinite p v := by
  unfold tendstoZeroCofinite
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

theorem chiC_cont : Continuous (cyclotomicCharCp p) :=
  (rankOneBaseCp p).ι_cont.comp (inertiaCyclotomicChar_cont (p := p))

theorem chiC_one : cyclotomicCharCp p 1 = 1 := by
  simp [cyclotomicCharCp]

theorem tendsto_vectorSupNorm_zero_iff {I : Type} [Fintype I] {α : Type} {l : Filter α} (F : α → I → ℂ_[p]) :
    Tendsto (fun a => vectorSupNorm p (F a)) l (𝓝 0) ↔ ∀ i, Tendsto (fun a => F a i) l (𝓝 0) := by
  constructor
  · intro h i
    refine squeeze_zero_norm (fun a => ?_) h
    exact le_ciSup (f := fun i => ‖F a i‖) (Set.finite_range _).bddAbove i
  · intro h
    refine squeeze_zero (fun a => Real.iSup_nonneg fun i => norm_nonneg _)
      (fun a => Real.iSup_le (fun i => Finset.single_le_sum (f := fun i => ‖F a i‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i))
        (Finset.sum_nonneg fun j _ => norm_nonneg _)) ?_
    have := tendsto_finsetSum (Finset.univ : Finset I) fun i _ => (h i).norm
    simpa using this

theorem hasSenDerivAt_cyclotomic_twist {I : Type} [Fintype I] (H : Subgroup (baseGaloisGroup p))
    (V W : baseGaloisGroup p → I → I → ℂ_[p]) (m : ℤ)
    (hW : ∀ σ i j, W σ i j = cyclotomicCharCp p σ ^ m * V σ i j) (v w : I → ℂ_[p])
    (h : hasSenDerivAt p H V v w) :
    hasSenDerivAt p H W v (fun i => w i + (m : ℂ_[p]) * v i) := by
  obtain ⟨-, Hv, hHvo, hHvH, hfix, hT⟩ := h
  have hrho : ∀ σ x, semilinearMatrixAction p W σ x = fun i => cyclotomicCharCp p σ ^ m * semilinearMatrixAction p V σ x i := by
    intro σ x
    funext i
    simp only [semilinearMatrixAction, hW, mul_assoc]
    exact tsum_mul_left
  refine ⟨tendsto_zero_cofinite_of_finite_index p _, Hv, hHvo, hHvH, fun σ hσ h1 => ?_, ?_⟩
  · have hc : cyclotomicCharCp p σ = 1 := by simp [cyclotomicCharCp, h1]
    rw [hrho]
    funext i
    rw [hc, one_zpow, one_mul, hfix σ hσ h1]
  · set l := 𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1}] (1 : baseGaloisGroup p) with hl
    have hD := (tendsto_vectorSupNorm_zero_iff p _).1 hT
    refine (tendsto_vectorSupNorm_zero_iff p _).2 fun i => ?_
    have hx : Tendsto (cyclotomicCharCp p) l (𝓝 1) := by
      have := ((chiC_cont p).tendsto 1).mono_left (show l ≤ 𝓝 1 from nhdsWithin_le_nhds)
      rwa [chiC_one] at this
    have hx' : Tendsto (cyclotomicCharCp p) l (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hx, eventually_nhdsWithin_of_forall fun σ hσ =>
        cyclotomicCharCp_ne_one p σ hσ.2⟩
    have he : Tendsto (fun σ => cyclotomicCharCp p σ ^ m) l (𝓝 1) := by
      have := hx.zpow₀ m (Or.inl one_ne_zero)
      rwa [one_zpow] at this
    have hs : Tendsto (fun σ => slope (fun x : ℂ_[p] => x ^ m) 1 (cyclotomicCharCp p σ)) l
        (𝓝 (m : ℂ_[p])) := by
      have hd := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_zpow m (1 : ℂ_[p]) (Or.inl one_ne_zero))
      rw [one_zpow, mul_one] at hd
      exact hd.comp hx'
    have key : ∀ σ, (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p W σ v i - v i) -
        (w i + (m : ℂ_[p]) * v i) =
        cyclotomicCharCp p σ ^ m * ((cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i) - w i) +
          (cyclotomicCharCp p σ ^ m - 1) * w i +
          (slope (fun x : ℂ_[p] => x ^ m) 1 (cyclotomicCharCp p σ) - m) * v i := by
      intro σ
      rw [hrho, slope_def_field, one_zpow]
      simp only [div_eq_mul_inv]
      ring
    refine Tendsto.congr (fun σ => (key σ).symm) ?_
    have := ((he.mul (hD i)).add ((he.sub_const 1).mul (tendsto_const_nhds (x := w i)))).add
      ((hs.sub_const (m : ℂ_[p])).mul (tendsto_const_nhds (x := v i)))
    simpa using this

theorem infiniteMatrixMulVec_subIntScalarMatrix {I : Type} [Fintype I] [DecidableEq I] (Θ : I → I → ℂ_[p]) (k : ℤ)
    (v : I → ℂ_[p]) (i : I) :
    infiniteMatrixMulVec p (subIntScalarMatrix p Θ k) v i = infiniteMatrixMulVec p Θ v i - (k : ℂ_[p]) * v i := by
  simp only [infiniteMatrixMulVec, subIntScalarMatrix, tsum_fintype, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem derivOfCyclotomicTwist_holds : derivOfCyclotomicTwist p := by
  intro I _ _ Hr H1 U Θ k hH1o hle hU hΘ
  have hW : ∀ σ i j, repMatrixComplexPadic p (cyclotomicTwistRep p U k) σ i j =
      cyclotomicCharCp p σ ^ (-k) * repMatrixComplexPadic p U σ i j := by
    intro σ i j
    show (rankOneBaseCp p).ι (((inertiaCyclotomicChar p σ ^ (-k) : ℤ_[p]ˣ) : ℤ_[p]) • U σ i j) = _
    rw [smul_eq_mul, map_mul, map_inertiaCyclotomicChar_zpow]
    rfl
  have hV : ∀ σ i j, repMatrixComplexPadic p U σ i j =
      cyclotomicCharCp p σ ^ k * repMatrixComplexPadic p (cyclotomicTwistRep p U k) σ i j := by
    intro σ i j
    rw [hW, ← mul_assoc, ← zpow_add₀ (chiC_ne0 p σ), add_neg_cancel, zpow_zero, one_mul]
  refine ⟨⟨fun σ hσ τ hτ => ?_, fun N => ?_⟩, fun v w' hv hd => ?_, fun v hv ε hε => ?_⟩
  · simp only [cyclotomicTwistRep]
    rw [map_mul, mul_zpow, Units.val_mul, hU.1 σ hσ τ hτ, smul_mul_smul_comm]
  · have hχ : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p),
        (p : ℤ_[p]) ^ N ∣ ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
      have hb : Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(N : ℤ))) ∈ 𝓝 (1 : ℤ_[p]) :=
        Metric.closedBall_mem_nhds _
          (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
      have ht := (inertiaCyclotomicChar_cont (p := p)).tendsto 1
      simp only [map_one, Units.val_one] at ht
      filter_upwards [ht hb] with σ hσ
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hσ
      exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ N).1 hσ)
    filter_upwards [hU.2 N, hχ] with σ hσ hσ' hmem i j
    have hc := pow_dvd_units_zpow_sub_one p N _ hσ' (-k)
    have e : (((inertiaCyclotomicChar p σ ^ (-k) : ℤ_[p]ˣ) : ℤ_[p]) • U σ) i j -
        (1 : Matrix I I ℤ_[p]) i j =
        ((inertiaCyclotomicChar p σ ^ (-k) : ℤ_[p]ˣ) : ℤ_[p]) * (U σ i j - (1 : Matrix I I ℤ_[p]) i j) +
          (((inertiaCyclotomicChar p σ ^ (-k) : ℤ_[p]ˣ) : ℤ_[p]) - 1) * (1 : Matrix I I ℤ_[p]) i j := by
      rw [Matrix.smul_apply, smul_eq_mul]
      ring
    show (p : ℤ_[p]) ^ N ∣ (((inertiaCyclotomicChar p σ ^ (-k) : ℤ_[p]ˣ) : ℤ_[p]) • U σ) i j -
        (1 : Matrix I I ℤ_[p]) i j
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (hσ hmem i j) _) (dvd_mul_of_dvd_left hc _)
  · have h2 := hasSenDerivAt_cyclotomic_twist p H1 _ _ k hV v w' hd
    have h3 := hΘ.1 v _ hv h2
    funext i
    have h4 := congrFun h3 i
    rw [infiniteMatrixMulVec_subIntScalarMatrix]
    linear_combination h4
  · obtain ⟨n, a, u, hu, hlt⟩ := hΘ.2 v hv ε hε
    refine ⟨n, a, u, fun l => ⟨(hu l).1, ?_⟩, hlt⟩
    obtain ⟨w, hw⟩ := (hu l).2
    exact ⟨_, hasSenDerivAt_cyclotomic_twist p H1 _ _ (-k) hW _ _ hw⟩

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
