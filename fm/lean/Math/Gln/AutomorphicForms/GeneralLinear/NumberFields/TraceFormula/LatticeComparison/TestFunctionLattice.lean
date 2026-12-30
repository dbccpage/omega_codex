import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.TestFunctionKernelBound

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {S : Finset (Pl k)} {j : GL (Fin n) k × Multiplicative ℤ →* G k n}

theorem IsLatticeEmbedding.dom (hj : IsLatticeEmbedding j) (hn : 0 < n) (N : IwahoriNormaliserMapRules n S) : ∃ D, Exact j D ∧ mu0 k n = Measure.haar.restrict D := by
  obtain ⟨-, -, -, D, mD, eD, uD⟩ := reduction_theory_quotient_measure k n n
  obtain ⟨cl, al, rl⟩ := (reduction_theory_aux_two k n).lnd
  have q : ∀ γ : GL (Fin n) k, IsUnipotentFromRow n γ := fun γ a _ h => absurd a.2 (by omega)
  have mI : MeasurableSet {g : G k n | lnd g ∈ Set.Ico (0 : ℝ) 1} := cl.measurable measurableSet_Ico
  refine ⟨{g | lnd g ∈ Set.Ico (0 : ℝ) 1} ∩ D, ⟨mI.inter mD, fun g => ?_⟩, ?_⟩
  · obtain ⟨a, ha, ua⟩ := existsUnique_add_zsmul_mem_Ico one_pos (lnd g) 0
    obtain ⟨γ, hγ, uγ⟩ := uD (realScalarOfLogDet k n a * g)
    refine ⟨(γ.1, .ofAdd a), ?_, fun ⟨δ, b⟩ h => ?_⟩
    · simpa [hj γ.1, al, rl, N.zz.1, mul_assoc, add_comm] using And.intro ha hγ
    · simp only [hj δ] at h
      obtain rfl := ua b.toAdd (by simpa [al, rl, N.zz.1, add_comm] using h.1)
      rw [← uγ ⟨δ, q δ⟩ (by simpa [mul_assoc] using h.2)]; rfl
  have z := (((slice_measure_integration k n hn).2 1 measurable_const fun _ _ _ => rfl).1 fun _ _ => rfl).1 (Set.indicator {1} 1)
    (measurable_const.indicator (measurableSet_singleton _))
  rw [lintegral_indicator_one (measurableSet_singleton _), Real.volume_singleton, zero_mul] at z
  replace z := (lintegral_eq_zero_iff (measurable_const.mul ((measurable_const.indicator (measurableSet_singleton _)).comp cl.measurable))).1 z
  rw [← Measure.restrict_restrict mI, ← eD]
  refine Measure.restrict_congr_set (z.mono fun g hg => propext (and_congr_right' ⟨fun h => h.lt_of_ne ?_, le_of_lt⟩))
  simpa [Pi.single_apply] using hg

theorem IsLatticeEmbedding.disc (hj : IsLatticeEmbedding j) (N : IwahoriNormaliserMapRules n S) : Disc j := fun K hK => by
  obtain ⟨cl, al, rl⟩ := (reduction_theory_aux_two k n).lnd
  have cz := N.zz.2.2.1
  let t : G k n := dg fun _ => zr k 0
  obtain ⟨_, _, h⟩ := s_converseTheoremPreliminaries_St_cnt k n _ (hK.image (f := fun y => t⁻¹ * (y * (realScalarOfLogDet k n (lnd y))⁻¹) * t)
    ((continuous_const.mul (continuous_id.mul (cz.comp cl).inv)).mul continuous_const))
  obtain ⟨s, -, hs⟩ := h 0 0 le_rfl (by simp)
  have l : ∀ γ a, lnd (j (γ, a)) = a.toAdd := fun γ a => by rw [hj, al, rl, N.zz.1, zero_add]
  refine (s.finite_toSet.prod (((Int.isClosedEmbedding_coe_real.isCompact_preimage (hK.image cl)).finite_of_discrete).preimage
    Multiplicative.toAdd.injective.injOn)).subset fun ⟨γ, a⟩ h => ⟨hs γ ⟨_, h, ?_⟩, _, h, l γ a⟩
  simp only [l]; rw [hj, mul_inv_cancel_right]; rfl

theorem IsLatticeEmbedding.zi (hj : IsLatticeEmbedding j) (hn : 0 < n) (N : IwahoriNormaliserMapRules n S) {h H : G k n → ℂ} (c : Continuous h) (s : HasCompactSupport h) (s' : HasCompactSupport H)
    (e : ∀ y, H y = ∫ t in Set.Icc (0 : ℝ) 1, h (y * realScalarOfLogDet k n t) * 1) (x) : IsPositiveScalarInvariant (ker j H x) := by
  obtain ⟨cl, al, rl⟩ := (reduction_theory_aux_two k n).lnd
  obtain ⟨lz, az, cz, mz⟩ := N.zz
  have := N.locallyCompactBorelGroups.1
  have key : ∀ r y, ker j H x (realScalarOfLogDet k n r * y) = conj (∑' γ, ∫ t, h (x⁻¹ * rat γ * y * realScalarOfLogDet k n t)) := fun r y => by
    obtain ⟨T, hT⟩ := (hj.disc N _ (((isCompact_singleton (x := x)).mul s').mul (isCompact_singleton (x := (realScalarOfLogDet k n r * y)⁻¹)))).exists_finset
    rw [ker, ← Complex.conj_tsum, (summable_of_ne_finset_zero (s := T) fun γ hγ => image_eq_zero_of_notMem_tsupport fun h =>
      hγ ((hT γ).2 ⟨_, ⟨x, rfl, _, h, rfl⟩, _, rfl, by simp [mul_assoc]⟩)).tsum_prod]
    refine congrArg _ (tsum_congr fun γ => ?_)
    generalize hw : x⁻¹ * rat γ * y = w
    have i : Integrable fun t => h (w * realScalarOfLogDet k n t) := Continuous.integrable_of_hasCompactSupport (c.comp (continuous_const.mul cz))
      (.intro (s.isCompact.image (f := fun y => lnd y - lnd w) (cl.sub continuous_const)) fun t ht => image_eq_zero_of_notMem_tsupport fun h =>
        ht ⟨_, h, by simp [al, lz]⟩)
    rw [← (i.hasSum_intervalIntegral r).tsum_eq]
    refine tsum_congr fun a : ℤ => ?_
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun t => h (w * realScalarOfLogDet k n t)) (r + a)
    rw [add_zero] at this
    rw [← this, e, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have : realScalarOfLogDet k n a * (realScalarOfLogDet k n r * y) = y * realScalarOfLogDet k n (r + a) := by rw [← mul_assoc, ← az, add_comm]; exact mz _ y
    have e : x⁻¹ * (rat γ * realScalarOfLogDet k n a) * (realScalarOfLogDet k n r * y) = w * realScalarOfLogDet k n (r + a) := by rw [← hw, mul_assoc, mul_assoc, this]; simp only [mul_assoc]
    exact (mul_one _).trans (congrArg h (by rw [az _ t, ← mul_assoc w, ← e]; exact congrArg (x⁻¹ * · * _ * _) (hj γ a)))
  intro r y
  have z0 : realScalarOfLogDet k n 0 = 1 := by simpa using az 0 0
  have := key 0 y
  rw [z0, one_mul] at this
  rw [this, ← key (n * r), realScalarOfLogDet, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')]

theorem compact_at (C : ∀ v : Pl k, Set (AdicGeneralLinear v n)) (T : Finset (Pl k)) (hC : ∀ v ∈ T, IsCompact (C v)) :
    ∃ K, IsCompact K ∧ ∀ y : G k n, glInfiniteComponent y = 1 → IsTrivialOff T y → (∀ v ∈ T, gv v y ∈ C v) → y ∈ K := by
  have A := adelicAnalysis_aux_three_holds k n
  induction T using Finset.induction with
  | empty => exact ⟨{1}, isCompact_singleton, fun y h1 h2 _ => A.ext _ _ (by simp [h1]) fun v => by simp [h2 v (by simp)]⟩
  | insert u T hu ih =>
    obtain ⟨K, hK, h⟩ := ih fun v hv => hC v (by simp [hv])
    refine ⟨_, hK.mul ((hC u (by simp)).image (GeneralLinearForms.Proofs₂.SphericalFunctionSplitting.cj (adelic_analysis_basis_statement k) u)), fun y h1 h2 h3 =>
      ⟨y * (finitePlaceEmbedding u (gv u y))⁻¹, h _ (by simp [h1, (A.jF u _).1]) (fun v hv => ?_) fun v hv => ?_, _, ⟨_, h3 u (by simp), rfl⟩, by simp⟩⟩
    · by_cases e : v = u
      · subst e; simp [(A.jF v _).2.1]
      · simp [(A.jF u _).2.2 v e, h2 v (by simpa [e] using hv)]
    · simpa [(A.jF u _).2.2 v fun e => hu (e ▸ hv)] using h3 v (by simp [hv])

theorem type_at (C : ∀ v : Pl k, Set (AdicGeneralLinear v n)) (c : ∀ v : Pl k, AdicGeneralLinear v n → ℂ) (φ : G k n → ℂ) (T : Finset (Pl k))
    (h : ∀ v ∈ T, ∀ x ∈ C v, ∀ g, φ (g * finitePlaceEmbedding v x) = c v x * φ g) :
    ∀ y : G k n, glInfiniteComponent y = 1 → IsTrivialOff T y → (∀ v ∈ T, gv v y ∈ C v) → ∀ g, φ (g * y) = (∏ v ∈ T, c v (gv v y)) * φ g := by
  have A := adelicAnalysis_aux_three_holds k n
  induction T using Finset.induction with
  | empty => exact fun y h1 h2 _ g => by simp [A.ext y 1 (by simp [h1]) fun v => by simp [h2 v (by simp)]]
  | insert u T hu ih =>
    intro y h1 h2 h3 g
    have e : ∀ v ∈ T, gv v (y * (finitePlaceEmbedding u (gv u y))⁻¹) = gv v y := fun v hv => by simp [(A.jF u _).2.2 v fun e => hu (e ▸ hv)]
    rw [Finset.prod_insert hu, mul_assoc, ← Finset.prod_congr rfl fun v hv => congrArg (c v) (e v hv), ← ih (fun v hv => h v (by simp [hv])) _
      (by simp [h1, (A.jF u _).1]) (fun v hv => ?_) fun v hv => e v hv ▸ h3 v (by simp [hv]), ← h u (by simp) _ (h3 u (by simp))]
    · rw [mul_assoc, inv_mul_cancel_right]
    by_cases e : v = u
    · subst e; simp [(A.jF v _).2.1]
    · simp [(A.jF u _).2.2 v e, h2 v (by simpa [e] using hv)]

end GeneralLinearForms.JacquetLanglandsSteinberg
