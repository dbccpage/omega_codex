import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClassesLemmas
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
variable {X : Ce ka K} {D : WeightData ka K Om k} {Φ Ψ φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}

def IsDegreeInFirstPeriod (b : ℕ) (c : Cls N' k) : Prop := IsAdelicFamily (Quot.out c) ∧ B2.dg (Quot.out c) ∈ Set.Ico (0 : ℤ) b

theorem exists_degreeClass_projection (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) : ∃ π : ExtendedMatrixFamily X k → Cls N' k, ∀ g, IsAdelicFamily g → IsDegreeInFirstPeriod D.b (π g) ∧
    (∀ φ, IsPeriodicCuspForm D N' φ → φ (Quot.out (π g)) = φ g) ∧ (B2.dg g ∈ Set.Ico (0 : ℤ) D.b → π g = Quot.mk _ g) ∧
    (∀ γ c, IsInPrincipalCongruenceLevel N' c → π (cst γ * g * c) = π g) ∧ π (az X D 1 * g) = π g := by
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  have b0 : (0 : ℤ) < D.b := Nat.cast_pos.2 (period_pos₂ hX hk hD)
  have z := ad_az_and_isDeg_az h hX hD
  have d : ∀ γ (g c : ExtendedMatrixFamily X k), IsAdelicFamily g → IsInPrincipalCongruenceLevel N' c → B2.dg (cst γ * g * c) = B2.dg g := fun γ g c a hc => by
    rw [show B2.dg (cst γ * g * c) = B2.dg (cst γ * g) by simp only [B2.dg, B2.isDeg_mul_of_mem_Kx _ fun V => (hc V).1], (deg_mul_of_isDeg hB a (affineSimpleCoord_cst hB γ).2).2, add_zero]
  refine ⟨fun g => Quot.mk _ (az X D (-(B2.dg g / D.b)) * g), fun g hg => ?_⟩
  obtain ⟨γ, c, hc, e⟩ := Cls_mk_eq_mk_iff_exists_doubleCoset.1 (Quot.out_eq (Quot.mk _ (az X D (-(B2.dg g / D.b)) * g) : Cls N' k)).symm
  have a := ad_mul (z (-(B2.dg g / D.b))).1 hg
  have a' := ad_mul (affineSimpleCoord_cst hB γ).1 a
  refine ⟨?_, fun φ hφ => ?_, fun p => ?_, fun γ c hc => ?_, ?_⟩
  · unfold IsDegreeInFirstPeriod
    rw [e, d _ _ _ a hc, (deg_mul_of_isDeg hB hg (z _).2).2, show B2.dg g + D.b * -(B2.dg g / D.b) = B2.dg g % D.b by rw [Int.emod_def]; ring]
    exact ⟨ad_mul a' (isAdelicFamily_of_mem_level hc), Int.emod_nonneg _ b0.ne', Int.emod_lt_of_pos _ b0⟩
  · rw [e, hφ.1.2.2.1 _ _ a' hc, hφ.1.2.1 _ a, az_eq_az_one_zpow, apply_zpow_mul_of_periodic hφ.2.2]
  · simp only [Int.ediv_eq_zero_of_lt p.1 p.2]
    rw [az_eq_az_one_zpow, neg_zero, zpow_zero, one_mul]
  · refine (Cls_mk_eq_mk_iff_exists_doubleCoset.2 ⟨γ, c, hc, ?_⟩).symm
    rw [d _ _ _ hg hc, ← mul_assoc (cst γ), Subgroup.mem_center_iff.1 (az_mem_center _) (cst γ)]
    simp only [mul_assoc]
  · simp only [(deg_mul_of_isDeg hB hg (z 1).2).2, Int.add_mul_ediv_left _ _ b0.ne']
    rw [az_eq_az_one_zpow (-(_ + 1)), az_eq_az_one_zpow (-_), ← mul_assoc, ← _root_.zpow_add_one]
    congr 3; ring

theorem sum_range_Tr_eq_trc_cuspFormSpan [CharZero Om] [IsAlgClosed Om] (fs : CuspFormsFiniteSupport) (tr : KernelOperatorTraceFormula) (h : E0) (hF : SupportedCharpolySet) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') (b : IsBiinvariant₂ N' Ψ) (f : HasFiniteSupportInDegree N' 0 Ψ)
    (H : ∀ φ, Inv N' φ → IsCuspFormWithoutCentralCharacter N' (Rop X N' Ψ φ)) : ∑ d ∈ Finset.range D.b, Tr X N' d Ψ = trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' Ψ) := by
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := Om) hX.2.2.1
  have hN := (pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP).1
  obtain ⟨π, hπ⟩ := exists_degreeClass_projection (N' := N') h hX hk hD
  have fin := (Set.finite_Ico (0 : ℤ) D.b).biUnion fun d _ => fs _ _ Om gen K0 om ψ k F N' d
  set Y := CuspFormSpan X D N' fun _ => True
  let res : Y →ₗ[Om] Cls N' k → Om := ⟨⟨fun φ c => if IsDegreeInFirstPeriod D.b c then φ.1 (Quot.out c) else 0, fun a b => funext fun c => by
    by_cases e : IsDegreeInFirstPeriod D.b c <;> simp [e]⟩, fun a b => funext fun c => by by_cases e : IsDegreeInFirstPeriod D.b c <;> simp [e]⟩
  let sp : (Cls N' k → Om) → ExtendedMatrixFamily X k → Om := fun u g => if IsAdelicFamily g then u (π g) else 0
  have s1 : ∀ φ : Y, sp (res φ) = φ.1 := fun φ => funext fun g => by
    have G := isPeriodicCuspForm_of_mem_cuspFormSpan hN φ.2
    by_cases e : IsAdelicFamily g
    · exact (if_pos e).trans ((if_pos (hπ g e).1).trans ((hπ g e).2.1 _ G))
    · exact (if_neg e).trans (G.2.1 g e).symm
  have inj : Injective res := fun a b e => Subtype.ext (by rw [← s1, e, s1])
  have s2 : ∀ u, Rop X N' Ψ (sp u) ∈ Y := fun u => by
    refine mem_cuspFormSpan_of_isPeriodicCuspForm ⟨H _ fun g hg => ⟨fun γ => ?_, fun c hc => ?_⟩, Rop_eq_zero_of_not_adelic_and_az_periodic h hX hk (fun g e => if_neg e) fun g => ?_⟩ trivial
    · have := (hπ g hg).2.2.2.1 γ 1 (mem_jn_iff_kn.1 (one_mem _))
      rw [mul_one] at this
      simp only [sp, hg, ad_mul (affineSimpleCoord_cst hB γ).1 hg, this]
    · have := (hπ g hg).2.2.2.1 1 c hc
      rw [show (cst 1 : ExtendedMatrixFamily X k) = 1 from rfl, one_mul] at this
      simp only [sp, hg, ad_mul hg (isAdelicFamily_of_mem_level hc), this]
    · exact if_ctx_congr (ad_mul_iff' (ad_az_and_isDeg_az h hX hD 1).1) (fun e => congrArg u (hπ g e).2.2.2.2) fun _ => rfl
  let κ : Cls N' k → Cls N' k → Om := fun x y => res ⟨_, s2 (Pi.single y 1)⟩ x
  have s3 : ∀ x, (support (κ x)).Finite ∧ ∀ u, ∑ᶠ y, κ x y * u y = res ⟨_, s2 u⟩ x := fun x => by
    by_cases e : IsDegreeInFirstPeriod D.b x
    · have s : ∀ u, res ⟨_, s2 u⟩ x = ∑ c ∈ (finite_levelCoset_support_of_hasFiniteSupportInDegree f).toFinset, Ψ c.out * u (π ((tf X)^[X.n - 1] (Quot.out x * c.out))) := fun u => by
        refine (if_pos e).trans ?_
        simp only [Rop_eq_sum_levelCoset_support f, Finset.sum_apply]
        exact Finset.sum_congr rfl fun c hc => congrArg _ (if_pos ((tf_iterate_mul_ad_degree h hX hk _ _ 1).2.1.2 (ad_mul e.1 ((finite_levelCoset_support_of_hasFiniteSupportInDegree f).mem_toFinset.1 hc).1)))
      simp only [κ, s, Finset.sum_mul]
      refine ⟨((finite_levelCoset_support_of_hasFiniteSupportInDegree f).image fun c => π ((tf X)^[X.n - 1] (Quot.out x * c.out))).subset fun y hy => ?_, fun u => ?_⟩
      · obtain ⟨c, p, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        exact ⟨c, (finite_levelCoset_support_of_hasFiniteSupportInDegree f).mem_toFinset.1 p, by_contra fun z => q (by rw [Pi.single_eq_of_ne z, mul_zero])⟩
      · rw [finsum_sum_comm _ _ fun c _ => (Set.finite_singleton (π ((tf X)^[X.n - 1] (Quot.out x * c.out)))).subset fun y hy => by_contra fun z => hy (by
          simp only [Pi.single_eq_of_ne' z, mul_zero, zero_mul])]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [finsum_eq_single _ (π ((tf X)^[X.n - 1] (Quot.out x * c.out))) fun y z => by simp only [Pi.single_eq_of_ne' z, mul_zero, zero_mul], Pi.single_eq_same, mul_one]
    · have s : ∀ φ, res φ x = 0 := fun φ => if_neg e
      simp [κ, s]
  let T : Y →ₗ[Om] Y := (KernelOperatorEnd f).restrict fun φ a => mem_cuspFormSpan_of_isPeriodicCuspForm (isPeriodicCuspForm_operator h hX hk hP b f (isPeriodicCuspForm_of_mem_cuspFormSpan hN a)) trivial
  let e := LinearEquiv.ofInjective res inj
  obtain ⟨t1, t2⟩ := tr _ Om κ (LinearMap.range res) fin.toFinset (e.conj T) (fun x => (s3 x).1) (by
    rintro _ ⟨φ, rfl⟩ x hx
    by_contra z
    obtain ⟨p, q⟩ := ite_ne_right_iff.1 z
    exact hx (fin.mem_toFinset.2 (Set.mem_biUnion p.2 ⟨p.1, isDeg_dg_of_ad hB p.1, φ.1, (isPeriodicCuspForm_of_mem_cuspFormSpan hN φ.2).1, q⟩)))
    (fun u => ⟨_, funext fun x => ((s3 x).2 u).symm⟩) fun φ x => by
      obtain ⟨φ, rfl⟩ := e.surjective φ
      rw [(s3 x).2, LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      exact congrArg (res · x) (Subtype.ext (congrArg (Rop X N' Ψ) (s1 φ).symm))
  rw [trace_eq_linearMap_trace_of_agree (fun φ a => (isPeriodicCuspForm_of_mem_cuspFormSpan hN a).2.1) T fun _ _ _ => rfl, ← LinearMap.trace_conj' T e, ← t2]
  have s4 : ∀ d ∈ Finset.range D.b, Tr X N' d Ψ = ∑ x ∈ fin.toFinset, if (B2.dg (Quot.out x)).toNat = d then κ x x else 0 := fun d hd => by
    rw [← finsum_eq_sum_of_support_subset _ fun x hx => by_contra fun z => (ite_ne_right_iff.1 hx).2 (t1 x z)]
    refine finsum_congr fun x => finsum_eq_if.trans ?_
    have hd := Finset.mem_range.1 hd
    by_cases a : IsAdelicFamily (Quot.out x) ∧ IsDeg (Quot.out x) d
    · have p := deg_eq_of_isDeg hB a.2
      have q : IsDegreeInFirstPeriod D.b x := ⟨a.1, by rw [p]; exact ⟨by omega, by omega⟩⟩
      have := finite_rational_stabilizer₂ h hF hX hk (N' := N') a.1
      have : Nonempty {γ // IsInPrincipalCongruenceLevel N' ((Quot.out x)⁻¹ * cst γ * Quot.out x)} := ⟨1, fun V => by simpa [cst] using cong_one _ _⟩
      simp only [finsum_mem_univ]
      rw [if_pos a, if_pos (by omega), finsum_twisted_conj_eq_card_mul_Rop h hF hX hk hP b f a.1 (φ := sp (Pi.single x 1)) fun u hu e => ?_, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
      · exact (if_pos q).symm
      · simp only [sp, hu, if_true, (hπ u hu).2.2.1 (e ▸ q.2), Pi.single_apply]
        exact if_congr (eq_comm.trans (Quot.out_eq x).congr_left.symm) rfl rfl
    · rw [if_neg a]
      split_ifs with p
      · refine (if_neg fun q => a ⟨q.1, ?_⟩).symm
        rw [← p, Int.toNat_of_nonneg q.2.1]; exact isDeg_dg_of_ad hB q.1
      · rfl
  rw [Finset.sum_congr rfl s4, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with p
  · rfl
  · refine (if_neg fun q => p (Finset.mem_range.2 ?_)).symm
    have := q.2.1; have := q.2.2; omega

theorem kr_biinvariant_and_finite_support [CharZero Om] [IsAlgClosed Om] (kb : BaseChangeAuxiliaryClaim) (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') {r l} (hl : IsLegListOffPlaces X D r l) (hΦ : IsShiftedBaseKernel X D r Φ) :
    IsBiinvariant₂ N' (kr l Φ) ∧ HasFiniteSupportInDegree N' 0 (kr l Φ) := by
  have := kb ka K X Om k hX hk ‹_› D N' hD hP r l Φ hΦ fun a ha => ⟨(hl.2 a ha).1, ((pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP).2 _).2 (hl.2 a ha).2⟩
  rw [hl.1, sub_self] at this
  exact ⟨this.1, this.2.1⟩

theorem spectralDegreeClasses_of_premises : BaseChangeAuxiliaryClaim → CuspFormsFiniteSupport → OrbitSumFubini → KernelOperatorTraceFormula → E0 → SupportedCharpolySet → TwoPlaceOperatorRelation → S0 := by
  intro kb fs _ tr h hF _ ka K _ _ _ X Om _ _ k hX hk _ D N' hD hP I _ la r l Φ hl hΦ Ψ
  have hN := (pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP).1
  have s := fun i => kr_biinvariant_and_finite_support kb h hX hk hD hP (hl i) hΦ
  have e : ∀ u, Ψ u = ∑ i, la i * kr (l i) Φ u := fun u => by simp [Ψ]
  have b : IsBiinvariant₂ N' Ψ := fun u c hu hc => by simp only [e, fun i => (s i).1 u c hu hc, and_self]
  have f : HasFiniteSupportInDegree N' 0 Ψ := by
    choose R hR using fun i => (s i).2
    refine ⟨Finset.univ.biUnion R, fun u hu z => ?_⟩
    obtain ⟨i, p, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e u ▸ z)
    obtain ⟨a, t, c, d⟩ := hR i u hu (right_ne_zero_of_mul q)
    exact ⟨a, t, Finset.mem_biUnion.2 ⟨i, p, c⟩, d⟩
  refine ⟨?_, fun H => ⟨fun g hg z => ?_, sum_range_Tr_eq_trc_cuspFormSpan fs tr h hF hX hk hD hP b f H⟩⟩
  · have y := fun φ (a : φ ∈ CuspFormSpan X D N' fun _ => True) => (isPeriodicCuspForm_of_mem_cuspFormSpan hN a).2.1
    let T : I → Module.End Om (CuspFormSpan X D N' fun _ => True) := fun i => (KernelOperatorEnd (s i).2).restrict fun φ a => mem_cuspFormSpan_of_isPeriodicCuspForm (isPeriodicCuspForm_operator h hX hk hP (s i).1 (s i).2 (isPeriodicCuspForm_of_mem_cuspFormSpan hN a)) trivial
    rw [trace_eq_linearMap_trace_of_agree y (∑ i, la i • T i) fun φ g _ => ?_, map_sum]
    · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, trace_eq_linearMap_trace_of_agree y (T i) fun _ _ _ => rfl]; rfl
    · have : ((∑ i, la i • T i) φ).1 g = ∑ i, la i * Rop X N' (kr (l i) Φ) φ.1 g := by
        simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]; rfl
      simp only [this, convolution_eq_finsum_quotient, mul_finsum]
      rw [← finsum_sum_comm _ _ fun i _ => (finite_levelCoset_support_of_hasFiniteSupportInDegree (s i).2).subset fun c hc => ite_ne_right_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul hc))]
      refine finsum_congr fun c => ?_
      split_ifs <;> simp [e, Finset.sum_mul, mul_assoc]
  · rw [finsum_twisted_conj_eq_card_mul_Rop h hF hX hk hP b f hg fun _ _ _ => rfl, z _ (H _ fun u _ => ⟨fun γ => ?_, fun c hc => ?_⟩), mul_zero]
    · rw [(Cls_mk_eq_mk_iff_exists_doubleCoset (g := u) (u := cst γ * u)).2 ⟨γ, 1, mem_jn_iff_kn.1 (one_mem _), by simp⟩]
    · rw [(Cls_mk_eq_mk_iff_exists_doubleCoset (g := u) (u := u * c)).2 ⟨1, c, hc, funext fun V => by simp [cst]⟩]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
