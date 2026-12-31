import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.AdelicCover
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
section loc
variable {n : ℕ}
theorem real_iwasawa_decomposition (g : Sp n ℝ) : ∃ a b, ∃ k ∈ Kre n, g = mS a * nS b * k := by
  obtain ⟨x, T, k, hk, e⟩ := HeightCountXiIntegral.iwasawa_decomposition_sp_real g
  obtain ⟨u, b, -, h⟩ := mem_borelRadical_iff_unipotent_mul_levi.1 x.2
  refine ⟨u * dg fun i => Units.mk0 (Real.exp (T i)) (Real.exp_ne_zero _), symCongruence ((u * dg fun i => Units.mk0 (Real.exp (T i)) (Real.exp_ne_zero _))⁻¹).val b, k, hk, ?_⟩
  rw [← siegelUnipotent_mul_siegelLevi, e, h, siegelLevi_mul, dgR]; simp only [mul_assoc]
def RealIwasawaHeight (g : Sp n ℝ) : ℝ := (√((g.val * g.valᵀ).toBlocks₂₂.det))⁻¹
theorem gram_eq (a : GL (Fin n) ℝ) (b : Sym n ℝ) {k : Sp n ℝ} (hk : k ∈ Kre n) :
    ((mS a * nS b * k).val * (mS a * nS b * k).valᵀ).toBlocks₂₂.det = (|a.val.det|⁻¹) ^ 2 := by
  have : (mS a * nS b * k).val = (mS a * nS b).val * k.val := rfl
  rw [this, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.val, mem_Kre.1 hk, Matrix.one_mul, siegelLevi_mul_siegelUnipotent_val,
    fromBlocks_transpose, fromBlocks_multiply, toBlocks_fromBlocks₂₂]
  simp
  ring
theorem realHeight_iwasawa_eq_abs_det (a : GL (Fin n) ℝ) (b : Sym n ℝ) {k : Sp n ℝ} (hk : k ∈ Kre n) :
    RealIwasawaHeight (mS a * nS b * k) = |a.val.det| := by
  rw [RealIwasawaHeight, gram_eq a b hk, Real.sqrt_sq (by positivity), inv_inv]
theorem continuous_realHeight : Continuous (RealIwasawaHeight : Sp n ℝ → ℝ) := by
  refine Continuous.inv₀ (Continuous.sqrt (Continuous.matrix_det ?_)) fun g => ?_
  · exact continuous_matrix fun i j => ((continuous_subtype_val.matrix_mul
      continuous_subtype_val.matrix_transpose).matrix_elem _ _)
  · obtain ⟨a, b, k, hk, rfl⟩ := real_iwasawa_decomposition g
    have := a.det_ne_zero
    rw [gram_eq a b hk, Real.sqrt_sq (by positivity)]; positivity
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem integralGLSubgroup_of_P {a : GL (Fin n) (Fv F v)} {b} (h : mS a * nS b ∈ Kv n v) : a ∈ IntegralGLSubgroup v (Fin n) := by
  have h := mem_integralSp_iff.1 h
  rw [siegelLevi_mul_siegelUnipotent_val] at h
  exact mem_integralGLSubgroup.2 ⟨fun i j => h (.inl i) (.inl j), fun i j => h (.inr j) (.inr i)⟩
theorem localHeight_iwasawa_eq_norm_det (a : GL (Fin n) (Fv F v)) (b) {k} (hk : k ∈ Kv n v) : LocalIwasawaHeight (mS a * nS b * k) = ‖a.val.det‖ := by
  obtain ⟨a', b', k', hk', e, h⟩ := Classical.epsilon_spec (p := fun r => ∃ a' b', ∃ k' ∈ Kv n v,
    mS a * nS b * k = mS a' * nS b' * k' ∧ r = ‖a'.val.det‖) ⟨_, a, b, k, hk, rfl, rfl⟩
  refine h.trans ?_
  have : mS (a'⁻¹ * a) * nS (symCongruence ((a'⁻¹ * a)⁻¹).val (-b') + b) = k' * k⁻¹ := by
    rw [siegelUnipotent_add₂, ← mul_assoc, ← siegelUnipotent_mul_siegelLevi, siegelUnipotent_neg₂, siegelLevi_mul, siegelLevi_inv, eq_mul_inv_iff_mul_eq]
    calc _ = (mS a' * nS b')⁻¹ * (mS a * nS b * k) := by group
      _ = _ := by rw [e]; group
  have h2 := norm_det_integralGLSubgroup (integralGLSubgroup_of_P (this ▸ mul_mem hk' (inv_mem hk)))
  have h3 : a = a' * (a'⁻¹ * a) := by group
  rw [h3, Units.val_mul, det_mul, norm_mul, h2, mul_one]
theorem localHeight_eq_one_of_mem_Kv {k} (hk : k ∈ Kv n v) : LocalIwasawaHeight k = 1 := by simpa using localHeight_iwasawa_eq_norm_det 1 0 hk
theorem localHeight_mul_of_mem_Kv (g) {k} (hk : k ∈ Kv n v) : LocalIwasawaHeight (g * k) = LocalIwasawaHeight g := by
  obtain ⟨a, b, k', hk', rfl⟩ := iwasawa_Siegel g
  rw [mul_assoc _ k', localHeight_iwasawa_eq_norm_det a b (mul_mem hk' hk), localHeight_iwasawa_eq_norm_det a b hk']
theorem localHeight_pos₂ (g : Sp n (Fv F v)) : 0 < LocalIwasawaHeight g := by
  obtain ⟨a, b, k', hk', rfl⟩ := iwasawa_Siegel g
  rw [localHeight_iwasawa_eq_norm_det a b hk']; exact norm_pos_iff.2 a.det_ne_zero
theorem localHeight_siegelParabolic_mul (a : GL (Fin n) (Fv F v)) (b g) : LocalIwasawaHeight (mS a * nS b * g) = ‖a.val.det‖ * LocalIwasawaHeight g := by
  obtain ⟨a', b', k', hk', rfl⟩ := iwasawa_Siegel g
  have : mS a * nS b * (mS a' * nS b' * k') = mS (a * a') * nS (symCongruence (a'⁻¹).val b + b') * k' := by
    rw [siegelLevi_mul, siegelUnipotent_add₂, mul_assoc (mS a), mul_assoc (mS a), ← mul_assoc (mS a'), ← siegelUnipotent_mul_siegelLevi]; group
  rw [this, localHeight_iwasawa_eq_norm_det _ _ hk', localHeight_iwasawa_eq_norm_det _ _ hk', Units.val_mul, det_mul, norm_mul]
theorem isLocallyConstant_localHeight : IsLocallyConstant (LocalIwasawaHeight : Sp n (Fv F v) → ℝ) :=
  FSmooth.isLocallyConstant (smooth_iff_exists_open_subgroup.2 ⟨Kv n v, isOpen_Kv, fun _ hk => funext fun g => localHeight_mul_of_mem_Kv g hk⟩)
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem one_mem_KA : (1 : GA F S0 n) ∈ AdelicMaximalCompactSp S0 n := ⟨fun _ => one_mem _, fun _ => one_mem _, one_mem _⟩
theorem mul_mem_KA {k k' : GA F S0 n} (h : k ∈ AdelicMaximalCompactSp S0 n) (h' : k' ∈ AdelicMaximalCompactSp S0 n) : k * k' ∈ AdelicMaximalCompactSp S0 n :=
  ⟨fun w => mul_mem (h.1 w) (h'.1 w), fun w => mul_mem (h.2.1 w) (h'.2.1 w), mul_mem h.2.2 h'.2.2⟩
theorem inv_mem_KA {k : GA F S0 n} (h : k ∈ AdelicMaximalCompactSp S0 n) : k⁻¹ ∈ AdelicMaximalCompactSp S0 n :=
  ⟨fun w => inv_mem (h.1 w), fun w => inv_mem (h.2.1 w), inv_mem h.2.2⟩
theorem finite_adelic_iwasawa_decomposition (g : FiniteAdelicSymplecticGroup F S0 n) : ∃ a, ∃ u ∈ unipotentRadicalSp (maximalParabolicWeight n n) (Af F S0), ∃ k ∈ Kf S0 n, g = mS a * u * k := by
  have : ∀ v : Pf F S0, ∃ a b, ∃ k ∈ Kv n v.1, spMap (finiteAdeleEval v) g = mS a * nS b * k ∧
      (spMap (finiteAdeleEval v) g ∈ Kv n v.1 → a = 1 ∧ b = 0) := fun v => by
    by_cases h : spMap (finiteAdeleEval v) g ∈ Kv n v.1
    · exact ⟨1, 0, _, h, by simp, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨a, b, k, hk, e⟩ := iwasawa_Siegel (spMap (finiteAdeleEval v) g)
      exact ⟨a, b, k, hk, e, fun h' => absurd h' h⟩
  choose a b k hk e h using this
  obtain ⟨A, hA⟩ := exists_finiteAdelicGL_map_eq a ((eventually_spMap_evf_mem_Kv g).mono fun v hv => by rw [(h v hv).1]; exact one_mem _)
  obtain ⟨u, hu⟩ := exists_finiteAdelicSp_map_eq (fun v => nS (b v)) ((eventually_spMap_evf_mem_Kv g).mono fun v hv => by
    rw [(h v hv).2]; simp)
  refine ⟨A, u, mem_unipotentRadicalSp.2 (radical_iff_forall_finiteAdeleEval.2 fun v => mem_unipotentRadicalSp.1 (show spMap (finiteAdeleEval v) u ∈ _ from
    mem_siegelRadical_iff.2 ⟨_, hu v⟩)), (mS A * u)⁻¹ * g, mem_Kf.2 fun v => ?_, by group⟩
  rw [spMap_mul, spMap_inv, spMap_mul, spMap_siegelLevi, hA, hu, e, inv_mul_cancel_left]; exact hk v
theorem adelic_iwasawa_siegel (g : GA F S0 n) : ∃ a, ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∃ k ∈ AdelicMaximalCompactSp S0 n, g = mA a * u * k := by
  choose a b k hk e using fun w => real_iwasawa_decomposition (g.1.1 w)
  choose a' b' k' hk' e' using fun v : S0 => iwasawa_Siegel (g.1.2 v)
  obtain ⟨A, u, hu, K, hK, E⟩ := finite_adelic_iwasawa_decomposition g.2
  obtain ⟨A', h1, h2⟩ := exists_semilocalGL_of_components a a'
  refine ⟨(A', A), ((fun w => nS (b w), fun v => nS (b' v)), u), mem_adelicRadicalSp_iff_unipotentRadicalSp.2
    ⟨fun w => mem_siegelRadical_iff.2 ⟨_, rfl⟩, fun w => mem_siegelRadical_iff.2 ⟨_, rfl⟩, hu⟩, ((k, k'), K), ⟨hk, hk', hK⟩,
    Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) E⟩
  · rw [e, ← h1]; rfl
  · rw [e', ← h2]; rfl
theorem abDet_eq (a : AdelicGL F S0 (Fin n)) : abDet a = (∏ w, |(GeneralLinearGroup.map (evR w) a.1).val.det|) *
    (∏ v, ‖(GeneralLinearGroup.map (evS v) a.1).val.det‖) *
    ∏ᶠ v, ‖(GeneralLinearGroup.map (finiteAdeleEval v) a.2).val.det‖ := by
  unfold abDet semilocalAbs finiteAdelicAbs
  congr 2
  · exact Finset.prod_congr rfl fun w _ => congrArg _ (RingHom.map_det (evR w) _)
  · exact Finset.prod_congr rfl fun w _ => congrArg _ (RingHom.map_det (evS w) _)
  · exact funext fun w => congrArg _ (RingHom.map_det (finiteAdeleEval w) _)
theorem HP_eq (a) {u k : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (hk : k ∈ AdelicMaximalCompactSp S0 n) :
    (∏ w, RealIwasawaHeight ((mA a * u * k).1.1 w)) * (∏ v, LocalIwasawaHeight ((mA a * u * k).1.2 v)) *
      ∏ᶠ v, LocalIwasawaHeight (spMap (finiteAdeleEval v) (mA a * u * k).2) = abDet a := by
  obtain ⟨h1, h2, b, h3⟩ := exists_siegelUnipotent_components_of_mem_radical hu
  rw [abDet_eq]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨b, h⟩ := h1 w
    rw [← realHeight_iwasawa_eq_abs_det _ b (hk.1 w), ← h]; rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨b, h⟩ := h2 w
    rw [← localHeight_iwasawa_eq_norm_det _ b (hk.2.1 w), ← h]; rfl
  · funext w
    rw [← localHeight_iwasawa_eq_norm_det _ (symMap (finiteAdeleEval w) b) (mem_Kf.1 hk.2.2 w), ← spMap_siegelUnipotent, ← h3, ← spMap_siegelLevi, ← spMap_mul,
      ← spMap_mul]; rfl
theorem adelicHeight_eq_prod_local (g : GA F S0 n) :
    AdelicIwasawaHeight g = (∏ w, RealIwasawaHeight (g.1.1 w)) * (∏ v, LocalIwasawaHeight (g.1.2 v)) * ∏ᶠ v, LocalIwasawaHeight (spMap (finiteAdeleEval v) g.2) := by
  obtain ⟨a, u, hu, k, hk, e⟩ := adelic_iwasawa_siegel g
  obtain ⟨a, u, hu, k, hk, e, h⟩ := Classical.epsilon_spec (p := fun r => ∃ a, ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n),
    ∃ k ∈ AdelicMaximalCompactSp S0 n, g = mA a * u * k ∧ r = abDet a) ⟨_, a, u, hu, k, hk, e, rfl⟩
  refine h.trans ?_
  rw [e, HP_eq a hu hk]
theorem adelicIwasawaHeight_eq_absDet (a) {u k : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (hk : k ∈ AdelicMaximalCompactSp S0 n) :
    AdelicIwasawaHeight (mA a * u * k) = abDet a := by rw [adelicHeight_eq_prod_local, HP_eq a hu hk]
theorem adelicHeight_pos (g : GA F S0 n) : 0 < AdelicIwasawaHeight g := by
  obtain ⟨a, u, hu, k, hk, rfl⟩ := adelic_iwasawa_siegel g
  rw [adelicIwasawaHeight_eq_absDet a hu hk]; exact abDet_pos a
theorem adelicHeight_siegelParabolic_mul (a) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (g) : AdelicIwasawaHeight (mA a * u * g) = abDet a * AdelicIwasawaHeight g := by
  obtain ⟨a', u', hu', k, hk, rfl⟩ := adelic_iwasawa_siegel g
  have : mA a * u * (mA a' * u' * k) = mA (a * a') * (mA a'⁻¹ * u * (mA a'⁻¹)⁻¹ * u') * k := by
    rw [adelicSiegelLevi_mul, adelicSiegelLevi_inv]; group
  rw [this, adelicIwasawaHeight_eq_absDet _ (mul_mem (mA_conj_mem_siegelRadical _ hu) hu') hk, adelicIwasawaHeight_eq_absDet _ hu' hk, abDet_mul]
theorem adelicHeight_mul_of_mem_KA (g : GA F S0 n) {k} (hk : k ∈ AdelicMaximalCompactSp S0 n) : AdelicIwasawaHeight (g * k) = AdelicIwasawaHeight g := by
  obtain ⟨a', u', hu', k', hk', rfl⟩ := adelic_iwasawa_siegel g
  rw [mul_assoc _ k', adelicIwasawaHeight_eq_absDet _ hu' (mul_mem_KA hk' hk), adelicIwasawaHeight_eq_absDet _ hu' hk']
theorem adelicHeight_eq_semilocal_mul_finprod (g : GA F S0 n) : AdelicIwasawaHeight g = AdelicIwasawaHeight (g.1, 1) * ∏ᶠ v, LocalIwasawaHeight (spMap (finiteAdeleEval v) g.2) := by
  rw [adelicHeight_eq_prod_local, adelicHeight_eq_prod_local (g.1, 1)]; simp [localHeight_eq_one_of_mem_Kv (one_mem _)]
theorem eventually_localHeight_eq_one (g : FiniteAdelicSymplecticGroup F S0 n) : ∀ᶠ v in cofinite, LocalIwasawaHeight (spMap (finiteAdeleEval v) g) = 1 :=
  (eventually_spMap_evf_mem_Kv g).mono fun _ h => localHeight_eq_one_of_mem_Kv h
theorem Hf_locConst : IsLocallyConstant fun g : FiniteAdelicSymplecticGroup F S0 n => ∏ᶠ v, LocalIwasawaHeight (spMap (finiteAdeleEval v) g) :=
  FSmooth.isLocallyConstant (smooth_iff_exists_open_subgroup.2 ⟨Kf S0 n, Kf_open, fun _ hk => funext fun g =>
    finprod_congr fun v => by rw [spMap_mul, localHeight_mul_of_mem_Kv _ (mem_Kf.1 hk v)]⟩)
theorem continuous_adelicHeight : Continuous (AdelicIwasawaHeight : GA F S0 n → ℝ) := by
  rw [funext adelicHeight_eq_prod_local]
  refine (Continuous.mul (continuous_finsetProd _ fun w _ => continuous_realHeight.comp (by fun_prop))
    (continuous_finsetProd _ fun w _ => isLocallyConstant_localHeight.continuous.comp (by fun_prop))).mul
    (Hf_locConst.continuous.comp continuous_snd)
end SymplecticTransfer.AdelicThetaCover
