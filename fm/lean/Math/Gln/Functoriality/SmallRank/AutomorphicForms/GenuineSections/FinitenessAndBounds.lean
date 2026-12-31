import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def exL : (NormOneAdelicGL F S0 n → ℂ) →ₗ[ℂ] (AdelicGL F S0 (Fin n) → ℂ) := LinearMap.funLeft ℂ ℂ pj
def Aρ (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) : Submodule ℂ (AdelicGL F S0 (Fin n) → ℂ) := ρ.map exL
theorem mem_Aρ {Φ} : Φ ∈ Aρ ρ ↔ ∃ φ ∈ ρ, ex φ = Φ := Iff.rfl
theorem cuspidalSpace_right_invariant (hn : 1 ≤ n) (hρ : l.Cusp ρ) : IsRightInvariantSpace (Aρ ρ) := by
  rintro a _ ⟨φ, h, rfl⟩
  exact ⟨_, hρ.1.2.1 (pj a) φ h, (E6.rightTranslate_extend hn φ a).symm⟩
theorem Aρ_cont (hn : 1 ≤ n) (hρ : l.Cusp ρ) {Φ} (h : Φ ∈ Aρ ρ) : Continuous Φ := by
  obtain ⟨φ, h, rfl⟩ := h; exact E6.ex_cont hn hρ h
theorem leviWhittaker_rightTranslate (Φ : AdelicGL F S0 (Fin n) → ℂ) (b a) : WL ψ l (rt b Φ) a = WL ψ l Φ (a * b) := by
  simp only [WL, rt, mul_assoc]
theorem leviWhittaker_smul (c : ℂ) (Φ : AdelicGL F S0 (Fin n) → ℂ) (a) : WL ψ l (c • Φ) a = c * WL ψ l Φ a := by
  simp only [WL, ← integral_const_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
theorem ψL_eq (u : AdelicGL F S0 (Fin n)) : ψL ψ u = ψ.rr (supA u.1.val) * ψ.af (supA u.2.val) := rfl
theorem ψL_norm (u : AdelicGL F S0 (Fin n)) : ‖ψL ψ u‖ = 1 := by
  rw [ψL_eq, norm_mul, ψ.norm_semilocalChar₂, ψ.norm_finiteAdelicChar, one_mul]
theorem ψL_cont (ψ : GlobalAddCharacter F S0) : Continuous (ψL ψ : AdelicGL F S0 (Fin n) → ℂ) :=
  (ψ.continuous_semilocalChar.comp (continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_fst))).mul
    (ψ.continuous_finiteAdelicChar.comp (continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_snd)))
theorem ψL_ne (u : AdelicGL F S0 (Fin n)) : ψL ψ u ≠ 0 := norm_ne_zero_iff.1 (by rw [ψL_norm]; simp)
theorem continuous_whittaker_integrand {Φ : AdelicGL F S0 (Fin n) → ℂ} (h : Continuous Φ) (a) :
    Continuous fun u : LeviUnipotentRadical F S0 n => Φ (u.1 * a) * (ψL ψ u.1)⁻¹ :=
  (h.comp (continuous_subtype_val.mul continuous_const)).mul
    (((ψL_cont ψ).comp continuous_subtype_val).inv₀ fun _ => ψL_ne _)
theorem whittaker_add₂ {Φ Φ' : AdelicGL F S0 (Fin n) → ℂ} (h : Continuous Φ) (h' : Continuous Φ') (a) :
    WL ψ l (Φ + Φ') a = WL ψ l Φ a + WL ψ l Φ' a := by
  simp only [WL, Pi.add_apply, add_mul]
  exact integral_add (l.q.integrableOn (continuous_whittaker_integrand h a)) (l.q.integrableOn (continuous_whittaker_integrand h' a))
theorem whittaker_finset_sum {ι : Type} (s : Finset ι) {Φ : ι → AdelicGL F S0 (Fin n) → ℂ} (h : ∀ i, Continuous (Φ i)) (a) :
    WL ψ l (∑ i ∈ s, Φ i) a = ∑ i ∈ s, WL ψ l (Φ i) a := by
  simp only [WL, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => l.q.integrableOn (continuous_whittaker_integrand (h i) a)
theorem eq_of_whittaker_eq (hn : 1 ≤ n) (I : InFourier ψ l) (hρ : l.Cusp ρ) {Φ Φ'} (h : Φ ∈ Aρ ρ) (h' : Φ' ∈ Aρ ρ)
    (e : ∀ a, WL ψ l Φ a = WL ψ l Φ' a) : Φ = Φ' := by
  have c := Aρ_cont hn hρ h
  have c' := Aρ_cont hn hρ h'
  obtain ⟨φ, hφ, e'⟩ := (Aρ ρ).add_mem h ((Aρ ρ).smul_mem (-1) h')
  have := (I ρ hρ φ hφ).1 (funext fun a => by
    rw [show ex φ = _ from e', whittaker_add₂ c (c'.const_smul _), leviWhittaker_smul, e]; simp)
  rw [this, map_zero, neg_one_smul, eq_comm, ← sub_eq_add_neg, sub_eq_zero] at e'
  exact e'
abbrev CoverMaximalCompact (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) : Set (AdelicMetaplecticGroup C M) := {k | prH C M k ∈ AdelicMaximalCompactSp S0 n}
abbrev CompactTranslateSpan (f : AdelicMetaplecticGroup C M → ℂ) := Submodule.span ℂ ((fun k => rt k f) '' CoverMaximalCompact C M)
theorem sec_iff : Sec C M ρ false f ↔ GenFn C M f ∧ FiniteDimensional ℂ (CompactTranslateSpan f) ∧ IsSiegelUnipotentInvariant f ∧ ∀ x, Psi f x ∈ Aρ ρ := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
    exists_congr fun φ => and_congr_right fun _ => ⟨fun h => funext fun a => ?_, fun h a => ?_⟩
  · rw [Psi, h]
    exact (inv_mul_cancel_left₀ (mul_ne_zero (γH_ne _) (ad_ne _ _)) _).symm
  · rw [apply_leviLift_mul f, ← h]; rfl
theorem prH_mR_eq_mA (a : GL (Fin n) (RR F S0)) : prH C M (mR C a, 1) = mA (a, 1) :=
  Prod.ext (Prod.ext (funext fun w => (C.re w).proj_auxMap_eq _) (funext fun w => (C.fin w).proj_auxMap_eq _)) siegelLevi_one₂.symm
theorem γR_ne (a) : γR C a ≠ 0 := norm_ne_zero_iff.1 (by rw [γR_norm]; simp)
theorem γF_ne (a) : γF M a ≠ 0 := norm_ne_zero_iff.1 (by rw [γF_norm]; simp)
theorem Psi_semilocalLeviLift_mul (h : Gen f) (hN : IsSiegelUnipotentInvariant f) (a x) :
    Psi f ((mR C a, 1) * x) = (γR C a * ad (rh n) (a, 1)) • rt (a, 1) (Psi f x) :=
  Psi_P h hN (one_mem _) (by rw [prH_mR_eq_mA, mul_one]) (by
    rw [Θ, ← mul_one (mR C a), ΘR_m, ad_split]; simp [finiteAdelicAbs_one, mul_inv_cancel_left₀ (γR_ne a)]) x
theorem mA_mem_KA_of_mem_maxCompact {κ : GL (Fin n) (RR F S0)} (h : κ ∈ MaxCompactSemilocalGL S0 n) : mA (κ, 1) ∈ AdelicMaximalCompactSp S0 n := by
  refine ⟨fun w => mem_Kre.2 ?_, fun v => siegelLevi_mem_Kv_iff.2 (h.2 v), by simp [mA]⟩
  set a := GeneralLinearGroup.map (evR w) κ
  have h1 : a.val * a.valᵀ = 1 := h.1 w
  have h2 : (a⁻¹).val = a.valᵀ := Units.inv_eq_of_mul_eq_one_right h1
  show (mS a).val * (mS a).valᵀ = 1
  rw [siegelLevi_val, h2, fromBlocks_transpose, fromBlocks_multiply]; simp [h1]
theorem Psi_kFinite_of_mem_KH (h : Sec C M ρ false f) {x : AdelicMetaplecticGroup C M} (hx : ((x.1, 1) : AdelicMetaplecticGroup C M) ∈ CoverMaximalCompact C M) : IsSmoothKFiniteGL (Psi f x) := by
  obtain ⟨h1, h2, h3, -⟩ := sec_iff.1 h
  refine ⟨Psi_finSmooth h1 h3 x, Submodule.finiteDimensional_of_le (S₂ := (CompactTranslateSpan f).map (PsiLinearMap₂ (1, x.2)))
    (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨κ, hκ, rfl⟩
  have c := mul_ne_zero (γR_ne (C := C) κ) (ad_ne (rh n) (κ, 1))
  refine (Submodule.smul_mem_iff _ c).1 ⟨rt ((mR C κ, 1) * (x.1, 1)) f, Submodule.subset_span ⟨_, ?_, rfl⟩, ?_⟩
  · show prH C M _ ∈ AdelicMaximalCompactSp S0 n
    rw [metaplecticProjection_mul, prH_mR_eq_mA]; exact mul_mem_KA (mA_mem_KA_of_mem_maxCompact hκ) hx
  · rw [← Psi_semilocalLeviLift_mul (GenFn.gen h1) h3]
    exact (Psi_rightTranslate f _ _).trans (congrArg _ (Prod.ext (by simp) (by simp)))
theorem fst_one_mem_KH {k : AdelicMetaplecticGroup C M} (h : k ∈ CoverMaximalCompact C M) : ((k.1, 1) : AdelicMetaplecticGroup C M) ∈ CoverMaximalCompact C M := ⟨h.1, h.2.1, one_mem _⟩
theorem kFinite_Psi_of_mem_maximalCompact (h : Sec C M ρ false f) {k : AdelicMetaplecticGroup C M} (hk : prH C M k ∈ AdelicMaximalCompactSp S0 n) : IsSmoothKFiniteGL (Psi f k) :=
  Psi_kFinite_of_mem_KH h (fst_one_mem_KH hk)
theorem translate_expansion_bounded (h : GenFn C M f) [FiniteDimensional ℂ (CompactTranslateSpan f)] {S : Set (AdelicMetaplecticGroup C M)} (hS : S ⊆ CoverMaximalCompact C M) :
    ∃ (m : ℕ) (t : Fin m → S) (c : Fin m → AdelicMetaplecticGroup C M →₀ ℂ) (B : ℝ), 0 ≤ B ∧ ∀ k ∈ S,
      rt k f = ∑ j, ((c j).sum fun x a => a * f (x * k)) • rt (t j).1 f ∧
      ∀ j, ‖(c j).sum fun x a => a * f (x * k)‖ ≤ B := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : S => rt k.1 f)) :=
    Submodule.finiteDimensional_of_le (S₂ := CompactTranslateSpan f) (Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩; exact ⟨_, hS k.2, rfl⟩))
  obtain ⟨m, t, c, hc⟩ := exists_lagrange_dual_expansion fun k : S => rt k.1 f
  choose B h0 hB using fun x : AdelicMetaplecticGroup C M => GenFn.bdd h (isCompact_adelicMaximalCompact.image (continuous_const_mul (prH C M x)))
  have p : ∀ j, 0 ≤ ∑ x ∈ (c j).support, ‖c j x‖ * B x := fun j =>
    Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (h0 x)
  refine ⟨m, t, c, ∑ j, ∑ x ∈ (c j).support, ‖c j x‖ * B x, Finset.sum_nonneg fun j _ => p j,
    fun k hk => ⟨hc _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩), fun j => ?_⟩⟩
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => p j) (Finset.mem_univ j))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x _ ⟨_, hS hk, (metaplecticProjection_mul _ _).symm⟩) (norm_nonneg _)
theorem Psi_exp {m} {t : Fin m → AdelicMetaplecticGroup C M} {c : Fin m → ℂ} {k} (e : rt k f = ∑ j, c j • rt (t j) f) (x) :
    Psi f (x * k) = ∑ j, c j • Psi f (x * t j) := by
  rw [← Psi_rightTranslate]
  refine (congrArg (PsiLinearMap₂ x) e).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← Psi_rightTranslate]; rfl
theorem ad_norm (r) (a : AdelicGL F S0 (Fin n)) : ‖ad r a‖ = abDet a ^ r := by
  rw [ad, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abDet_pos a).le _)]
theorem sec_bd (I : InBddL l) (hρ : l.Cusp ρ) (h : Sec C M ρ false f) :
    ∃ B, ∀ x, ‖f x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ rh n := by
  obtain ⟨h1, h2, h3, h4⟩ := sec_iff.1 h
  obtain ⟨m, t, c, B, h0, hc⟩ := translate_expansion_bounded h1 (S := CoverMaximalCompact C M) le_rfl
  have : ∀ j, ∃ b, ∀ a, ‖Psi f (t j).1 a‖ ≤ b := fun j => by
    obtain ⟨φ, hφ, e⟩ := mem_Aρ.1 (h4 (t j).1)
    have k := kFinite_Psi_of_mem_maximalCompact h (t j).2
    rw [← e] at k ⊢
    obtain ⟨η, a, b⟩ := (I (haarAny _) inferInstance ρ hρ φ hφ).2 k
    exact b ▸ (I (haarAny _) inferInstance ρ hρ φ hφ).1 k.1 η a
  choose b hb using this
  refine ⟨∑ j, B * b j, fun x => ?_⟩
  obtain ⟨a, u, hu, k', hk, e⟩ := adelic_iwasawa_siegel (prH C M x)
  have hk' : prH C M (liftH C M k') ∈ AdelicMaximalCompactSp S0 n := by rwa [metaplecticProjection_lift]
  rw [(GenFn.gen h1).norm_eq (y := mH C M a * (nH C M u * liftH C M k')) (by
    rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift hu, metaplecticProjection_lift, e, mul_assoc]), apply_leviLift_mul f, Psi_unipotentLift_mul (GenFn.gen h1) h3 hu,
    e, adelicIwasawaHeight_eq_absDet a hu hk, norm_mul, norm_mul, γH_norm, ad_norm, one_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abDet_pos a).le _)
  have := Psi_exp (hc _ hk').1 1
  simp only [one_mul] at this
  rw [this, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul ((hc _ hk').2 j) (hb j a) (norm_nonneg _) h0
theorem genuine_sectionWhittakerValue (h : Gen f) : Gen (Wh C M l f) := fun z x hz => by
  rw [sectionWhittakerValue_eq_leviWhittaker, sectionWhittakerValue_eq_leviWhittaker, Psi_gen h z x hz, leviWhittaker_smul]; rfl
theorem exists_sectionOccursIn_false (hn : 1 ≤ n) (hρ : l.Cusp ρ) {du FR} (h : SectionOccursIn ψ M C l ρ du FR) :
    ∃ ρ', l.Cusp ρ' ∧ SectionOccursIn ψ M C l ρ' false FR := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨ρ', a, b⟩ := E6.sec_false hn hρ hf
  exact ⟨ρ', a, f, b, e⟩
theorem sectionOccursIn_norm_le_leviWhittaker (hn : 1 ≤ n) (hρ : l.Cusp ρ) {du FR} (h : SectionOccursIn ψ M C l ρ du FR) : ∃ ρ', l.Cusp ρ' ∧
    ∃ (k : ℕ) (φ : Fin k → NormOneAdelicGL F S0 n → ℂ) (B : ℝ), (∀ j, φ j ∈ ρ' ∧ IsSmoothKFiniteGL (ex (φ j))) ∧
    ∀ (a : GL (Fin n) (RR F S0)) u κ y, u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) → κ ∈ AdelicMaximalCompactSp S0 n → C.pr y = (mA (a, 1) * u * κ).1 →
      ‖FR y‖ ≤ B * abDet ((a, 1) : AdelicGL F S0 (Fin n)) ^ (((n : ℝ) + 1) / 2) * ∑ j, ‖WL ψ l (ex (φ j)) (a, 1)‖ := by
  obtain ⟨ρ', hρ', f, hs, x0, rfl⟩ := exists_sectionOccursIn_false hn hρ h
  obtain ⟨h1, h2, h3, h4⟩ := sec_iff.1 hs
  obtain ⟨m, t, c, B, h0, hc⟩ := translate_expansion_bounded h1 (S := {k | k ∈ CoverMaximalCompact C M ∧ k.2 = 1}) fun _ h => h.1
  choose φ hφ e using fun j => mem_Aρ.1 (h4 ((1, x0) * (t j).1))
  refine ⟨ρ', hρ', m, φ, B, fun j => ⟨hφ j, e j ▸ Psi_kFinite_of_mem_KH hs (by simpa using fst_one_mem_KH (t j).2.1)⟩,
    fun a u κ y hu hκ hy => ?_⟩
  have hu' : ((u.1, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) :=
    mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨(mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu).1, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu).2.1, one_mem _⟩
  have hk : ((C.lift κ.1, 1) : AdelicMetaplecticGroup C M) ∈ {k | k ∈ CoverMaximalCompact C M ∧ k.2 = 1} := by
    refine ⟨?_, rfl⟩
    show (C.pr _, 1) ∈ AdelicMaximalCompactSp S0 n
    rw [semilocalCover_proj_lift]; exact ⟨hκ.1, hκ.2.1, one_mem _⟩
  have g := GenFn.gen h1
  rw [(genuine_sectionWhittakerValue g).norm_eq (y := (mR C a, 1) * (nH C M (u.1, 1) * ((1, x0) * (C.lift κ.1, 1)))) (by
    rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_mul, prH_mR_eq_mA, metaplecticProjection_unipotentLift hu']
    exact Prod.ext (by simp [prH, hy, semilocalCover_proj_lift, semilocalCover_proj_one, mul_assoc]) (by simp [prH, mA])),
    sectionWhittakerValue_eq_leviWhittaker, Psi_semilocalLeviLift_mul g h3, Psi_unipotentLift_mul g h3 hu', leviWhittaker_smul, leviWhittaker_rightTranslate, Psi_exp (hc _ hk).1,
    whittaker_finset_sum _ fun j => (Aρ_cont hn hρ' (h4 _)).const_smul _, norm_mul, norm_mul, γR_norm, ad_norm, one_mul,
    one_mul, mul_comm B, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    (Real.rpow_nonneg (abDet_pos _).le _)
  rw [leviWhittaker_smul, norm_mul, e]
  exact mul_le_mul_of_nonneg_right ((hc _ hk).2 j) (norm_nonneg _)
theorem continuous_weil_mul_of_sectionOccursIn (hn : 1 ≤ n) (hρ : l.Cusp ρ) {du FR} (h : SectionOccursIn ψ M C l ρ du FR) (ΦR r) :
    Continuous fun g : SAdicSymplecticGroup F S0 n => ωR C ΦR (C.lift g) r * FR (C.lift g) := by
  obtain ⟨ρ', hρ', f, hs, x0, rfl⟩ := exists_sectionOccursIn_false hn hρ h
  obtain ⟨h1, h2, h3, h4⟩ := sec_iff.1 hs
  obtain ⟨K, hK, hE⟩ := l.q.2.2.2
  have := l.q.prob
  have hω := (continuous_mul_lift_of_semilocalGenuine (isSemilocalGenuine_weil ΦR r) (isSemilocalGenuine_weil ΦR r)).norm.sqrt
  simp only [norm_mul, Real.sqrt_mul_self (norm_nonneg _)] at hω
  simp only [sectionWhittakerValue_eq_leviWhittaker, WL, ← integral_const_mul]
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨N, hN, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨B, h0, hB⟩ := GenFn.bdd h1 ((hK.prod hN).image (f := fun p => mA p.1.1 * (p.2, x0.1.1))
    ((continuous_adelicSiegelLevi.comp (continuous_subtype_val.comp continuous_fst)).mul (continuous_snd.prodMk continuous_const)))
  obtain ⟨B', hB'⟩ := hN.exists_bound_of_continuousOn hω.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => B' * B) (.of_forall fun g =>
    (continuous_const.mul (continuous_whittaker_integrand (Aρ_cont hn hρ' (h4 _)) 1)).aestronglyMeasurable) ?_ (integrable_const _)
    (.of_forall fun u => ?_)
  · filter_upwards [hg] with g hg
    filter_upwards [ae_restrict_mem₀ l.q.2.1.nullMeasurableSet] with u hu
    rw [norm_mul, norm_mul, norm_inv, ψL_norm, Psi, norm_mul, norm_inv, norm_mul, γH_norm, ad_norm, mul_one,
      mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ u.2)]
    simp only [Real.one_rpow, mul_one, inv_one, one_mul]
    refine mul_le_mul (by simpa using hB' g hg) (hB _ ⟨(u, g), ⟨hE hu, hg⟩, ?_⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hB' g hg))
    rw [metaplecticProjection_mul, metaplecticProjection_leviLift]; simp [prH, semilocalCover_proj_lift]
  · have := (continuous_mul_lift_of_semilocalGenuine (isSemilocalGenuine_weil ΦR r) (GenFn.isSemilocalGenuine_restrict h1 (mH C M (u.1 * 1) * (1, x0)))).mul
      (continuous_const (y := (γH C M (u.1 * 1) * ad (rh n) (u.1 * 1))⁻¹ * (ψL ψ u.1)⁻¹))
    refine (this.congr fun g => ?_).continuousAt
    simp only [Psi, mul_assoc, Prod.mk_mul_mk, one_mul, mul_one, Pi.mul_apply]; ring
end SymplecticTransfer.E4
