import Gln.Functoriality.SmallRank.LFunctions.Unfolding.AbstractUnfolding
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.AdelicCover
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.UnipotentHaarMeasure
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AbstractUnfolding AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem exists_row (hn : 1 ≤ n) {y : Fin n → F} (hy : y ≠ 0) : ∃ a : GL (Fin n) F, eA n F ᵥ* a.val = y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have h1 : ((1 : Matrix _ _ F).updateRow i y).det = y i := by
    have := det_updateRow_sum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i y
    rw [det_one, smul_eq_mul, mul_one] at this
    rw [← this]; congr 2; ext j; simp [Matrix.one_apply, Finset.sum_apply]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero
    (((1 : Matrix _ _ F).updateRow i y).submatrix (Equiv.swap (Fin.last m) i) id) ?_, ?_⟩
  · rw [det_permute, h1]
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hi
  · rw [eA_succ_eq_single_last, single_one_vecMul]; ext j; simp
theorem row_ne (hn : 1 ≤ n) (a : GL (Fin n) F) : eA n F ᵥ* a.val ≠ 0 := fun h => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := congrArg (· ᵥ* (a⁻¹).val) h
  simp only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul, eA_succ_eq_single_last] at this
  simpa using congrFun this (Fin.last m)
theorem reps_aux {Rp : Set (Sp n F)} (h : IsRepsP Rp) {κ : Type} (a : κ → GL (Fin n) F)
    (U : GL (Fin n) F → Prop) {wt} (hU : ∀ x : Sp n F, x ∈ unipotentRadicalSp wt F ↔ ∃ u b, U u ∧ x = mS u * nS b)
    (ha : ∀ g, ∃! j, U (g * (a j)⁻¹)) :
    RepsOf (ΓG S0 n) (adelicUnipotentRadicalSp S0 wt) fun p : Rp × κ => ιG S0 (mS (a p.2)) * ιG S0 p.1.1 := by
  refine ⟨fun p => mem_ΓG.2 ⟨_, ιG_mul _ _⟩, fun g hg => ?_⟩
  obtain ⟨γ, rfl⟩ := mem_ΓG.1 hg
  obtain ⟨r, ⟨h1, g, b, e⟩, hu⟩ := h γ
  obtain ⟨j, hj, hj'⟩ := ha g
  simp only [← ιG_inv, ← ιG_mul, rationalEmbedding_mem_adelicUnipotentRadicalSp, hU]
  refine ⟨(⟨r, h1⟩, j), ⟨_, symCongruence (a j).val b, hj, ?_⟩, ?_⟩
  · rw [e, ← siegelLevi_conj_siegelUnipotent, siegelLevi_mul, siegelLevi_inv]; group
  · rintro ⟨r', j'⟩ ⟨u, b', hu', e'⟩
    have e2 : γ = mS (u * a j') * nS (symCongruence (a j')⁻¹.val b') * r'.1 := by
      rw [siegelLevi_mul, mul_assoc (mS u), ← siegelUnipotent_mul_siegelLevi, ← mul_assoc, ← e']; group
    obtain rfl : r'.1 = r := hu _ ⟨r'.2, _, _, e2⟩
    obtain rfl := (siegelLevi_mul_siegelUnipotent_inj (mul_right_cancel (e.symm.trans e2))).1
    exact Prod.ext rfl (hj' j' (by simpa using hu'))
theorem representatives_siegelRadical {Rp : Set (Sp n F)} (h : IsRepsP Rp) : RepsOf (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n))
    fun p : Rp × GL (Fin n) F => ιG S0 (mS p.2) * ιG S0 p.1.1 :=
  reps_aux h id (· = 1) (fun x => by simp [mem_siegelRadical_iff]) fun g =>
    ⟨g, mul_inv_cancel g, fun j hj => (mul_inv_eq_one.1 hj).symm⟩
def IsUnipotentCosetRepresentatives (R : Set (GL (Fin n) F)) : Prop := ∀ γ, ∃! r, r ∈ R ∧ UniT (γ * r⁻¹)
theorem exists_unipotentCosetRepresentatives : ∃ R : Set (GL (Fin n) F), IsUnipotentCosetRepresentatives R := by
  obtain ⟨R, h⟩ := exists_reps_left (unitriangularSubgroup (Fin n) F)
  refine ⟨R, fun γ => (existsUnique_congr fun r => and_congr_right fun _ => ?_).1 (h γ)⟩
  exact ⟨fun ⟨x, hx, e⟩ => by simpa [e, mem_unitriangularSubgroup] using hx, fun hx => ⟨_, hx, by simp⟩⟩
theorem representatives_borelRadical {Rp : Set (Sp n F)} (h : IsRepsP Rp) {R : Set (GL (Fin n) F)} (hR : IsUnipotentCosetRepresentatives R) :
    RepsOf (ΓG S0 n) (adelicUnipotentRadicalSp S0 (wtB n)) fun p : Rp × R => ιG S0 (mS p.2.1) * ιG S0 p.1.1 :=
  reps_aux h Subtype.val UniT (fun _ => mem_borelRadical_iff_levi_mul_unipotent) fun g =>
    let ⟨r, h1, h2⟩ := hR g; ⟨⟨r, h1.1⟩, h1.2, fun j hj => Subtype.ext (h2 _ ⟨j.2, hj⟩)⟩
theorem tsum_reps {Rp : Set (Sp n F)} (h : IsRepsP Rp) {f : GA F S0 n → ℝ≥0∞}
    (hf : ∀ a b g, f (ιG S0 (mS a * nS b) * g) = f g) (γ : Sp n F) (g) :
    ∑' r : Rp, f (ιG S0 r.1 * g) ≤ ∑' r : Rp, f (ιG S0 r.1 * (ιG S0 γ * g)) := by
  choose σ hσ hu using fun r : Rp => h (r.1 * γ⁻¹)
  have inj : Function.Injective fun r : Rp => (⟨σ r, (hσ r).1⟩ : Rp) := fun r r' e => by
    obtain ⟨a, b, e1⟩ := (hσ r).2
    obtain ⟨a', b', e2⟩ := (hσ r').2
    have e3 : σ r = σ r' := congrArg Subtype.val e
    obtain ⟨x, -, hx⟩ := h r.1
    refine Subtype.ext ((hx _ ⟨r.2, 1, 0, by simp⟩).trans (hx _ ⟨r'.2, a * a'⁻¹,
      symCongruence a'.val (b + -b'), ?_⟩).symm)
    rw [← siegelLevi_conj_siegelUnipotent, siegelLevi_mul, siegelLevi_inv, siegelUnipotent_add₂, siegelUnipotent_neg₂, eq_mul_of_mul_inv_eq e1, eq_mul_of_mul_inv_eq e2, e3]
    group
  refine le_trans (le_of_eq (tsum_congr fun r => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective inj _)
  obtain ⟨a, b, e⟩ := (hσ r).2
  rw [← hf a b (ιG S0 (σ r) * _), ← mul_assoc, ← ιG_mul, ← e, ← mul_assoc, ← ιG_mul]; simp
theorem godement_enorm_bound (I : GodementModerateGrowth (F := F) S0 n) {Rp : Set (Sp n F)} (h : IsRepsP Rp) {x : ℝ}
    (hx : (n : ℝ) + 1 < x) (h0 : ∀ g : GA F S0 n, 0 ≤ AdelicIwasawaHeight g) : ∃ B r : ℝ, ∀ g : GA F S0 n,
    ∑' γ : Rp, ENNReal.ofReal (AdelicIwasawaHeight (ιG S0 γ.1 * g) ^ x) ≤ ENNReal.ofReal (B * (1 + htA g) ^ r) := by
  obtain ⟨B, r, H⟩ := I Rp h x hx
  refine ⟨B, r, fun g => ENNReal.summable.tsum_le_of_sum_le fun s => ?_⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (h0 _) _]
  exact ENNReal.ofReal_le_ofReal (H g s)
theorem zero_bd [NeZero n] (I : GodementModerateGrowth (F := F) S0 n) {Rp : Set (Sp n F)} (h : IsRepsP Rp) {x : ℝ}
    (hx : (n : ℝ) + 1 < x) (h0 : ∀ g : GA F S0 n, 0 ≤ AdelicIwasawaHeight g)
    (hH : ∀ a b (g : GA F S0 n), AdelicIwasawaHeight (ιG S0 (mS a * nS b) * g) = AdelicIwasawaHeight g) {T φ : GA F S0 n → ℂ} {A : ℝ}
    (hT : ∀ g, ‖T g‖ ≤ A * AdelicIwasawaHeight g ^ x)
    (hφ : ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B) :
    (∀ g, Summable fun γ : Rp => T (ιG S0 γ.1 * g)) ∧
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ g, ∑' γ : Rp, ‖T (ιG S0 γ.1 * g) * φ g‖ₑ ≤ K := by
  obtain ⟨B, r, H⟩ := godement_enorm_bound I h hx h0
  obtain ⟨B', H'⟩ := hφ ⌈r⌉₊
  have hT' : ∀ g, ‖T g‖ₑ ≤ ENNReal.ofReal A * ENNReal.ofReal (AdelicIwasawaHeight g ^ x) := fun g => by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul' (Real.rpow_nonneg (h0 _) _)]
    exact ENNReal.ofReal_le_ofReal (hT g)
  refine ⟨fun g => summable_of_enorm (fun γ => hT' _) ?_, ENNReal.ofReal A * ENNReal.ofReal (|B| * B'),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun g => ?_⟩
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H g))
  obtain ⟨γ, hγ⟩ := H' g
  simp only [enorm_mul]
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (ENNReal.tsum_le_tsum fun γ => hT' _) _).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine (mul_le_mul_left ((tsum_reps h (f := fun g => ENNReal.ofReal (AdelicIwasawaHeight g ^ x))
    (fun a b g => by simp only [hH]) γ g).trans (H _)) _).trans ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ 1 + htA (ιG S0 γ * g) := le_add_of_nonneg_right (htA_pos _).le
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil r)
  rw [Real.rpow_natCast] at h2
  calc _ ≤ |B| * (1 + htA (ιG S0 γ * g)) ^ ⌈r⌉₊ * ‖φ g‖ := by
        gcongr; exact le_abs_self B
    _ ≤ _ := by rw [mul_assoc, mul_comm _ ‖φ g‖]; gcongr
theorem mem_semilocalUnipotent_iff_mem_radical {g : SAdicSymplecticGroup F S0 n} : g ∈ SemilocalUnipotent S0 n ↔ ((g, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n) := by
  have : SemilocalUnipotent S0 n = (adelicUnipotentRadicalSp S0 (wtB n)).comap (MonoidHom.inl (SAdicSymplecticGroup F S0 n) (FiniteAdelicSymplecticGroup F S0 n)) :=
    le_antisymm ((Subgroup.closure_le _).2 fun _ h => Subgroup.mem_comap.2 h)
      fun _ h => Subgroup.subset_closure (Subgroup.mem_comap.1 h)
  rw [this]; exact Subgroup.mem_comap
theorem isClosed_coe_semilocalUnipotent : IsClosed (SemilocalUnipotent S0 n : Set (SAdicSymplecticGroup F S0 n)) := by
  convert (isClosed_adelicRadicalSp (S0 := S0) (wtB n)).preimage (Continuous.prodMk_left (1 : FiniteAdelicSymplecticGroup F S0 n)) using 1
  exact Set.ext fun g => mem_semilocalUnipotent_iff_mem_radical
instance locallyCompactSpace_semilocalUnipotent : LocallyCompactSpace (SemilocalUnipotent (F := F) S0 n) := locallyCompactSpace_closed_subgroup isClosed_coe_semilocalUnipotent
def nrE : (SemilocalUnipotent S0 n × unipotentRadicalSp (wtB n) (Af F S0)) ≃ₜ* adelicUnipotentRadicalSp (F := F) S0 (wtB n) where
  toFun p := ⟨(p.1.1, p.2.1), mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨(mem_adelicRadicalSp_iff_unipotentRadicalSp.1 (mem_semilocalUnipotent_iff_mem_radical.1 p.1.2)).1,
    (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 (mem_semilocalUnipotent_iff_mem_radical.1 p.1.2)).2.1, p.2.2⟩⟩
  invFun x := (⟨x.1.1, mem_semilocalUnipotent_iff_mem_radical.2 (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨(mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).1, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).2.1, one_mem _⟩)⟩,
    ⟨x.1.2, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 x.2).2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem right_fst {A B : Type} [Group A] [Group B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableMul A] [MeasurableMul (A × B)] (α : Measure A) (β : Measure B) [SFinite α] [SFinite β]
    (h : (α.prod β).IsMulRightInvariant) {K : Set B} (h0 : β K ≠ 0) (h1 : β K ≠ ∞) :
    α.IsMulRightInvariant := ⟨fun a => by
  ext s hs
  have := measure_preimage_mul_right (α.prod β) (a, 1) (s ×ˢ K)
  rw [show (fun h : A × B => h * (a, 1)) ⁻¹' s ×ˢ K = ((· * a) ⁻¹' s) ×ˢ K by ext; simp,
    Measure.prod_prod, Measure.prod_prod] at this
  rw [Measure.map_apply (measurable_mul_const a) hs]
  exact (ENNReal.mul_left_inj h0 h1).1 this⟩
theorem βR_spec {m : SymplecticMeasureData F S0 n} (I : InBruhat) (J : InMeas m) : Continuous (βR (F := F) S0 n) ∧
    ∀ x, ∫⁻ a : SemilocalUnipotent (F := F) S0 n, βR S0 n (a.1 * x) ∂haarAny _ = 1 := by
  refine Classical.epsilon_spec (I _ _ isClosed_coe_semilocalUnipotent (haarAny _) inferInstance ?_)
  let μ := (haarAny (SemilocalUnipotent (F := F) S0 n)).prod (haarAny (unipotentRadicalSp (wtB n) (Af F S0)))
  have : μ.IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have h1 := J.2.1 _ _ ((nrE (F := F) (S0 := S0)).isHaarMeasure_map μ)
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : unipotentRadicalSp (wtB n) (Af F S0))
  refine right_fst _ (haarAny (unipotentRadicalSp (wtB n) (Af F S0))) ⟨fun g => ?_⟩
    (Measure.measure_pos_of_mem_nhds _ hK1).ne' hK.measure_lt_top.ne
  have hm : MeasurableEmbedding (nrE (F := F) (S0 := S0) (n := n)) := nrE.toHomeomorph.measurableEmbedding
  refine hm.map_injective ?_
  rw [← h1.1 (nrE g), Measure.map_map hm.measurable (measurable_mul_const g),
    Measure.map_map (measurable_mul_const _) hm.measurable]
  rfl
theorem β_int {m : SymplecticMeasureData F S0 n} (I : InBruhat) (J : InMeas m) (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 (wtB n)))
    [ν.IsHaarMeasure] : ∃ c : ℝ, 0 < c ∧ ∀ β : FiniteAdelicSymplecticGroup F S0 n → ℝ, IsBruhatFunction₃ β → ∀ g : GA F S0 n,
    ∫ x, ((βR S0 n (x.1 * g).1 : ℝ) : ℂ) * (β (x.1 * g).2 : ℂ) ∂ν = c := by
  let μ := (haarAny (SemilocalUnipotent (F := F) S0 n)).prod (haarAny (unipotentRadicalSp (wtB n) (Af F S0)))
  have : μ.IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have := (nrE (F := F) (S0 := S0)).isHaarMeasure_map μ
  obtain ⟨c, hc, e⟩ := haar_eq_smul ν (μ.map nrE)
  refine ⟨c, NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc), fun β hβ g => ?_⟩
  have hm : MeasurableEmbedding (nrE (F := F) (S0 := S0) (n := n)) := nrE.toHomeomorph.measurableEmbedding
  obtain ⟨h1, h2⟩ := βR_spec I J
  rw [e, integral_smul_nnreal_measure, hm.integral_map, NNReal.smul_def, Complex.real_smul]
  refine (congrArg _ (integral_prod_mul (fun a : SemilocalUnipotent S0 n => ((βR S0 n (a.1 * g.1) : ℝ) : ℂ))
    fun x : unipotentRadicalSp (wtB n) (Af F S0) => (β (x.1 * g.2) : ℂ))).trans ?_
  rw [hβ.int, integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => NNReal.coe_nonneg _)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  simp [h2]
end SymplecticTransfer.E6
