import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.TestFunctionInvariance
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.AlgebraicValues
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.CriticalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Criticality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzTestFunctionInvariance
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

abbrev co (w : FinitePlaceType K) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) : w.adicCompletion K := ArtinSoluble.Z.K.Ad.ev w (y 0 0)

theorem glOne_det_val_eq_entry (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : (Matrix.GeneralLinearGroup.det x).val = x.val 0 0 := by
  simp

theorem ev_idem (R : Set (FinitePlaceType K)) (w : FinitePlaceType K) :
    ArtinSoluble.Z.K.Ad.ev w (ArtinSoluble.Z.K.idem R) = if w ∈ R then 1 else 0 := rfl

theorem co_mul (w : FinitePlaceType K) (y z : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) : co w (y * z) = co w y * co w z := by
  simp [co, Matrix.mul_apply]

theorem co_inv (w : FinitePlaceType K) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : co w x⁻¹.val = (co w x.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← co_mul, Units.inv_mul]
  simp [co]

theorem co_mix (R : Set (FinitePlaceType K)) (w : FinitePlaceType K) (u l : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) :
    co w (ArtinSoluble.X.Katz.mix R u l) = if w ∈ R then co w u else co w l := by
  by_cases h : w ∈ R <;> simp [co, ArtinSoluble.X.Katz.mix, ev_idem, h]

theorem matrix_ext₂ {y z : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)} (h : ∀ w, co w y = co w z) : y = z := by
  refine Matrix.ext fun i j => ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact ArtinSoluble.Z.K.Ad.ev_ext h

theorem v_unit {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) {x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} (hx : x ∈ U) (w : FinitePlaceType K) :
    Valued.v (co w x.val) = 1 := by
  obtain ⟨k, hk⟩ := hU.2 x hx w
  have le : ∀ z : GL (Fin 1) (w.adicCompletionIntegers K), Valued.v ((z.val 0 0 : w.adicCompletion K)) ≤ 1 :=
    fun z => (z.val 0 0).2
  have e : co w x.val = (k.val 0 0 : w.adicCompletion K) :=
    (congrArg (fun g : GL (Fin 1) (w.adicCompletion K) => g.val 0 0) hk).symm
  have e' : co w x⁻¹.val = ((k⁻¹).val 0 0 : w.adicCompletion K) := by
    have hk' : Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype k⁻¹ = ArtinGalois.Z.cpt w x⁻¹ := by
      rw [map_inv, map_inv]; exact congrArg (·⁻¹) hk
    exact (congrArg (fun g : GL (Fin 1) (w.adicCompletion K) => g.val 0 0) hk').symm
  have m : Valued.v (co w x.val) * Valued.v (co w x⁻¹.val) = 1 := by
    rw [← map_mul, ← co_mul, Units.mul_inv]; simp [co]
  refine le_antisymm (e ▸ le k) ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := m.symm
    _ ≤ _ := mul_le_of_le_one_right' (e' ▸ le k⁻¹)

theorem reads_iff (S T : Set (FinitePlaceType K)) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) :
    ArtinSoluble.X.Katz.Reads S T x y ↔ ∀ w ∈ S, co w y = if w ∈ T then (co w x.val)⁻¹ else co w x.val := by
  constructor
  · intro h w hw
    have := congrArg (co w) h
    rw [← co_inv, ← co_mix]
    simpa [co, ev_idem, hw, -Matrix.coe_units_inv] using this
  · intro h
    refine matrix_ext₂ fun w => ?_
    by_cases hw : w ∈ S
    · have := h w hw
      rw [← co_inv, ← co_mix] at this
      simpa [co, ev_idem, hw, -Matrix.coe_units_inv] using this
    · simp [co, ev_idem, hw]

theorem box_iff (S T : Set (FinitePlaceType K)) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)
    (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) :
    InBox S T U a y ↔ ∃ x : U, (∀ w ∉ S, Valued.v (co w y * (co w a.val)⁻¹) ≤ 1) ∧
      ∀ w ∈ S, co w y = if w ∈ T then (co w x.1.val)⁻¹ else co w x.1.val := by
  have one : ∀ w ∈ S, co w a.val = 1 := fun w hw => by
    have := congrArg (fun g : GL (Fin 1) (w.adicCompletion K) => g.val 0 0) (ha w hw)
    exact this.trans (by simp)
  refine exists_congr fun x => and_congr ?_ ?_
  · refine forall₂_congr fun w hw => ⟨fun h => ?_, fun h i j => ?_⟩
    · have := Valued.toNormedField.norm_le_one_iff.1 (h 0 0)
      rw [← co_inv, ← co_mul]; exact this
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      rw [← co_inv, ← co_mul] at h
      exact Valued.toNormedField.norm_le_one_iff.2 h
  · rw [reads_iff]
    refine forall₂_congr fun w hw => ?_
    rw [co_mul, co_inv, one w hw, inv_one, mul_one]

variable {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} [Algebra E K] {S : Set (FinitePlaceType K)}

theorem induces_mem (hS : IsLevel ι E ιE K S) (σ : K →+* ℂ) (w : FinitePlaceType K) (hw : ArtinSoluble.Z.K.Induces ι σ w) : w ∈ S :=
  if h : σ ∈ Φ E ιE K then hS.P_sub ⟨σ, h, hw⟩ else hS.ConjugatePlaces_subset ⟨σ, h, hw⟩

theorem continuous_smoothPart_of_cont (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (hχ : Cont χ) :
    Continuous fun y : (FiniteAdeles₆ K)ˣ => sm ι χ k y := by
  refine Continuous.mul ?_ (continuous_finset_prod _ fun σ _ => ?_)
  · exact Continuous.comp (g := fun g : Gal K S => (χ g : ℂ_[p])) hχ (ArtinAllFieldsLemmas.KatzArtinCriticality.continuous_cls S)
  · obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
    obtain ⟨e, c, -, -, he⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec hw
    have cc : Continuous fun y : (FiniteAdeles₆ K)ˣ => ArtinSoluble.Z.K.padicEmb ι σ y.val := by
      simp only [he]
      exact c.comp ((RestrictedProduct.continuous_eval w).comp Units.continuous_val)
    exact cc.zpow₀ _ fun y => .inl (ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.emb_ne_zero σ y)

theorem norm_nat_ge {q : ℕ} (hq : q.Prime) : ‖(p : ℂ_[p])‖ ≤ ‖(q : ℂ_[p])‖ := by
  by_cases h : p ∣ q
  · exact le_of_eq (congrArg (fun n : ℕ => ‖(n : ℂ_[p])‖) ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h))
  · rw [le_antisymm (IsUltrametricDist.norm_natCast_le_one _ q) (not_lt.1 (mt ArtinSoluble.Z.K.Ad.norm_nat.1 h))]
    exact IsUltrametricDist.norm_natCast_le_one _ p

theorem eq_one_of_root {z : ℂ_[p]} (hz : ‖z - 1‖ < ‖(p : ℂ_[p])‖) {m : ℕ} (hm : 0 < m) (h : z ^ m = 1) : z = 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · simpa using h
    obtain ⟨q, hq, r, rfl⟩ := Nat.exists_prime_and_dvd hm1
    have hr : 0 < r := Nat.pos_of_mul_pos_left hm
    have lt1 : ‖z - 1‖ < 1 := hz.trans_le (IsUltrametricDist.norm_natCast_le_one _ p)
    refine ih r (lt_mul_left hr hq.one_lt) hr ?_
    have hb : ‖z ^ r - 1‖ ≤ ‖z - 1‖ := by
      have s := ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.nat_sum_bound lt1 r
      rw [← geom_sum_mul, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have := IsUltrametricDist.norm_add_le_max ((∑ i ∈ Finset.range r, z ^ i) - (r : ℂ_[p])) (r : ℂ_[p])
      rw [sub_add_cancel] at this
      exact this.trans (max_le (s.trans lt1.le) (IsUltrametricDist.norm_natCast_le_one _ r))
    by_contra ne
    have s := ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.nat_sum_bound (hb.trans_lt lt1) q
    have z0 : ∑ i ∈ Finset.range q, (z ^ r) ^ i = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 ne)
      rw [geom_sum_mul, ← pow_mul, mul_comm, h, sub_self]
    rw [z0, zero_sub, norm_neg] at s
    exact absurd ((norm_nat_ge hq).trans (s.trans hb)) (not_le.2 hz)

theorem exists_level (hS : IsLevel ι E ιE K S) {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U)
    {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ} (hχ : Cont χ) (hk : IsAlg ι χ k) :
    ∃ M : ℕ, M ≠ 0 ∧ (∀ w ∈ S, w.valuation K (M : K) < 1) ∧ ∀ z : (FiniteAdeles₆ K)ˣ,
      (∀ w, Valued.v (z.val w) = 1 ∧ Valued.v (z.val w - 1) ≤ w.valuation K (M : K)) →
        sm ι χ k z = 1 ∧ ∃ g ∈ U, g.val 0 0 = z.val := by
  let gl : (FiniteAdeles₆ K)ˣ →* ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 := Units.map (Matrix.scalar (Fin 1) : FiniteAdeles₆ K →+* ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)).toMonoidHom
  have cgl : Continuous gl := Continuous.units_map (Matrix.scalar (Fin 1) : FiniteAdeles₆ K →+* ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)).toMonoidHom
    (show Continuous fun x : FiniteAdeles₆ K => Matrix.diagonal fun _ : Fin 1 => x from (continuous_pi fun _ => continuous_id).matrix_diagonal)
  have hp : (0 : ℝ) < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have n₁ : gl ⁻¹' (U : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) ∈ 𝓝 (1 : (FiniteAdeles₆ K)ˣ) :=
    (hU.1.preimage cgl).mem_nhds (by simp [U.one_mem])
  have n₂ : {y : (FiniteAdeles₆ K)ˣ | ‖sm ι χ k y - 1‖ < ‖(p : ℂ_[p])‖} ∈ 𝓝 (1 : (FiniteAdeles₆ K)ˣ) :=
    (isOpen_lt ((continuous_smoothPart_of_cont χ k hχ).sub continuous_const).norm continuous_const).mem_nhds
      (by simpa [ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_one] using hp)
  have hO := inter_mem n₁ n₂
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hO
  obtain ⟨t, ht, htO⟩ := hO
  rw [map_one] at ht
  obtain ⟨s₁, hs₁, s₂, hs₂, hst⟩ := mem_nhds_prod_iff.1 ht
  obtain ⟨m₁, h₁, b₁⟩ := ArtinAllFieldsLemmas.KatzCriticalCharacter.exists_box hs₁
  obtain ⟨m₂, h₂, b₂⟩ := ArtinAllFieldsLemmas.KatzCriticalCharacter.exists_box ((MulOpposite.continuous_op.tendsto (1 : FiniteAdeles₆ K)) hs₂)
  let L := ∏ w ∈ hS.finite.toFinset, Ideal.absNorm w.asIdeal
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have le1 : ∀ (w : FinitePlaceType K) (n : ℕ), w.valuation K (n : K) ≤ 1 := fun w n => by
    simpa using w.valuation_le_one (K := K) (n : 𝓞 K)
  refine ⟨m₁ * m₂ * L, mul_ne_zero (mul_ne_zero h₁ h₂) hL, fun w hw => ?_, fun z hz => ?_⟩
  · rw [Nat.cast_mul, map_mul]
    refine (mul_le_of_le_one_left' (le1 w _)).trans_lt ?_
    have : (L : 𝓞 K) ∈ w.asIdeal := by
      rw [show (L : 𝓞 K) = ∏ v ∈ hS.finite.toFinset, (Ideal.absNorm v.asIdeal : 𝓞 K) from Nat.cast_prod _ _,
        ← Finset.mul_prod_erase _ _ (hS.finite.mem_toFinset.2 hw)]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    simpa using (w.valuation_lt_one_iff_mem (K := K) (L : 𝓞 K)).2 this
  · have inv : ∀ w, Valued.v ((↑z⁻¹ : FiniteAdeles₆ K) w - 1) ≤ w.valuation K ((m₁ * m₂ * L : ℕ) : K) := fun w => by
      have h0 : z.val w ≠ 0 := fun h => by simpa [h] using (hz w).1
      rw [ArtinAllFieldsLemmas.KatzCriticalCharacter.val_inv,
        show (z.val w)⁻¹ - 1 = -((z.val w - 1) * (z.val w)⁻¹) by field_simp; ring,
        Valuation.map_neg, map_mul, map_inv₀, (hz w).1, inv_one, mul_one]
      exact (hz w).2
    have hzO := htO (a := z) (hst ⟨b₁ _ fun w => (hz w).2.trans ?_, b₂ _ fun w => (inv w).trans ?_⟩)
    · refine ⟨?_, gl z, hzO.1, by simp [gl]⟩
      obtain ⟨m, hm, e⟩ := ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.exists_pow_unit χ k hχ hk hS.finite (induces_mem hS) z fun w => (hz w).1
      exact eq_one_of_root hzO.2 hm e
    · rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' (le1 w m₂) (le1 w L))
    · rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_right' (le1 w L)).trans (mul_le_of_le_one_left' (le1 w m₁))

theorem smoothPart_congr_of_valued_eq (hS : IsLevel ι E ιE K S) (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) {y y' : (FiniteAdeles₆ K)ˣ}
    (h1 : ∀ w ∈ S, y.val w = y'.val w) (hu : ∀ w, Valued.v (y.val w) = Valued.v (y'.val w)) :
    sm ι χ k y = sm ι χ k y' := by
  have ne : ∀ w, y'.val w ≠ 0 := fun w => ((y'.isUnit).map (ArtinSoluble.Z.K.Ad.ev w)).ne_zero
  have d : ∀ w, (y * y'⁻¹).val w = y.val w * (y'.val w)⁻¹ := fun w => by
    rw [ArtinAllFieldsLemmas.KatzArtinCriticality.mul_apply, ArtinAllFieldsLemmas.KatzCriticalCharacter.val_inv]
  rw [← inv_mul_cancel_right y y', ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_mul,
    ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_eq_one_of_unit_away χ k (induces_mem hS) _ (fun w hw => ?_) (fun w => ?_), one_mul]
  · rw [d, h1 w hw, mul_inv_cancel₀ (ne w)]
  · rw [d, map_mul, map_inv₀, hu, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 (ne w))]

theorem testFunction_eq_mul_of_mul_components (hstd : Std ι E ιE) (hS : IsLevel ι E ιE K S) {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) {a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1}
    (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ} (hχ : Cont χ)
    (hc : IsCrit ι E ιE χ k) (T : Set (FinitePlaceType K)) {y y' : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)} (hy : InBox S T U a y)
    {g : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} (hg : g ∈ U)
    (h1 : ∀ w ∉ S, Valued.v (co w y' * (co w a.val)⁻¹) ≤ 1)
    (h2 : ∀ w ∈ S, co w y' = if w ∈ T then co w y * (co w g.val)⁻¹ else co w y * co w g.val)
    {c : ℂ} (hcg : (sm ι χ k (Matrix.GeneralLinearGroup.det g))⁻¹ = ι c) :
    InBox S T U a y' ∧ hA ι S T U a χ k y' = c * hA ι S T U a χ k y := by
  have hx := (box_iff S T U a ha y).1 hy
  have hy' : InBox S T U a y' := by
    obtain ⟨x, -, hx⟩ := hx
    refine (box_iff S T U a ha y').2 ⟨⟨x.1 * g, U.mul_mem x.2 hg⟩, h1, fun w hw => ?_⟩
    rw [h2 w hw, hx w hw, show co w (x.1 * g).val = co w x.1.val * co w g.val from co_mul ..]
    split_ifs
    · rw [mul_inv]
    · rfl
  refine ⟨hy', ?_⟩
  have one : ∀ w ∈ S, co w a.val = 1 := fun w hw =>
    (congrArg (fun g : GL (Fin 1) (w.adicCompletion K) => g.val 0 0) (ha w hw)).trans (by simp)
  have rd : ∀ z (h : InBox S T U a z), ∀ w ∈ S, co w z = if w ∈ T then (co w h.choose.1.val)⁻¹ else co w h.choose.1.val := by
    intro z h w hw
    have := (reads_iff S T _ _).1 h.choose_spec.2 w hw
    rwa [co_mul, co_inv, one w hw, inv_one, mul_one] at this
  have eq : sm ι χ k (Matrix.GeneralLinearGroup.det hy'.choose.1) =
      sm ι χ k (Matrix.GeneralLinearGroup.det (hy.choose.1 * g)) := by
    refine smoothPart_congr_of_valued_eq hS χ k (fun w hw => ?_) fun w => ?_
    · rw [glOne_det_val_eq_entry, glOne_det_val_eq_entry]
      change co w hy'.choose.1.val = co w (hy.choose.1 * g).val
      have e := (rd y' hy' w hw).symm.trans (h2 w hw)
      rw [rd y hy w hw] at e
      rw [show co w (hy.choose.1 * g).val = co w hy.choose.1.val * co w g.val from co_mul ..]
      split_ifs at e
      · rwa [← mul_inv, inv_inj] at e
      · exact e
    · rw [glOne_det_val_eq_entry, glOne_det_val_eq_entry]
      change Valued.v (co w hy'.choose.1.val) = Valued.v (co w (hy.choose.1 * g).val)
      rw [v_unit hU hy'.choose.2, v_unit hU (U.mul_mem hy.choose.2 hg)]
  obtain ⟨r, hr⟩ := ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headAlgValues_holds p ι E ιE hstd K S hS χ k hχ hc (Matrix.GeneralLinearGroup.det (a * hy.choose.1))
  have inv_eq : ∀ z : ℂ, ArtinAllFieldsProofs.Z.inv ι (ι z) = z := fun z =>
    ι.injective (Classical.epsilon_spec (p := fun x : ℂ => ι x = ι z) ⟨z, rfl⟩)
  rw [hA, dif_pos hy', hA, dif_pos hy, map_mul, ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_mul, eq, map_mul,
    ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_mul, ← mul_assoc, ← ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_mul, ← map_mul, ← hr, mul_inv, hcg,
    ← map_inv₀, ← map_mul, inv_eq, inv_eq, mul_comm]

end ArtinAllFieldsLemmas.KatzTestFunctionInvariance
