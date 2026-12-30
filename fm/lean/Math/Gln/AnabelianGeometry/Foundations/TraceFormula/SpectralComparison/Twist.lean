import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClassesLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
variable {X : Ce ka K} {D : WeightData ka K Om k} {Φ Ψ φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}

theorem exists_eigenvalue_mul_az_one (tw : B2.CuspFormTwistsAndAdjoints) {gen K0 om ψ} (F : IsGlobalCharacterFrame X.kb X.L Om gen K0 om ψ) (h : E0) (hX : X.IsValidConstantExtension) (hD : D.IsValidWeightData) (hN : 0 ≤ N') {sq : Om} (hs : sq ^ 2 = Nat.card X.kb)
    {A : Sat X.kb X.L Om} (hA : ∀ V, N' V = 0 → 0 ∉ A V) : ∃ κ : Omˣ, ∀ φ : ExtendedMatrixFamily X k → Om, B2.IsLeftRightInvariantOfLevel ⊤ N' φ → (∀ V, N' V = 0 → EigAt sq φ V (A V)) → ∀ g, IsAdelicFamily g → φ (g * az X D 1) = κ * φ g := by
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  let S : Subgroup (ExtendedMatrixFamily X k) := ⟨⟨⟨{u | IsAdelicFamily u ∧ ∃ κ : Omˣ, ∀ φ : ExtendedMatrixFamily X k → Om, B2.IsLeftRightInvariantOfLevel ⊤ N' φ → (∀ V, N' V = 0 → EigAt sq φ V (A V)) → ∀ g, IsAdelicFamily g → φ (g * u) = κ * φ g},
    fun {a b} ⟨p, κ, ha⟩ ⟨q, κ', hb⟩ => ⟨ad_mul p q, κ' * κ, fun φ x y g hg => by rw [← mul_assoc, hb φ x y _ (ad_mul hg p), ha φ x y g hg, Units.val_mul, mul_assoc]⟩⟩,
    ad_K fun _ => one_mem _, 1, by simp⟩, fun {a} ⟨p, κ, ha⟩ => ⟨ad_inv p, κ⁻¹, fun φ x y g hg => by
      rw [Units.eq_inv_mul_iff_mul_eq, ← ha φ x y _ (ad_mul hg (ad_inv p)), inv_mul_cancel_right]⟩⟩
  let J : (P X.kb X.L → X.Lˣ) →* ExtendedMatrixFamily X k := (B2.ScalarMatrixHomGL k X.L).compLeft _
  let s : P X.kb X.L → X.Lˣ := fun V => if liesOverPlace₄ X D.z V then Units.map (algebraMap K X.L : K →* X.L) (D.t ^ (D.M * (1 : ℤ))) else 1
  have e1 : az X D 1 = J s := funext fun V => by
    show _ = B2.ScalarMatrixHomGL k X.L (s V)
    simp only [az, s]
    split_ifs
    · exact io_sc_eq_sc_map _
    · simp
  choose t ht using hB.1
  have s1 : ∀ V : P X.kb X.L, V.1.valuation (s V : X.L) ≤ 1 := fun V => by
    simp only [s]
    split_ifs with e
    · simpa using pow_le_one' (((((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 D.z).2.1 V e).2.1 _ hD.2.1).1.le) D.M
    · simp
  have lt : ∀ V ∈ N'.support, V.1.valuation (t V) ^ N' V < 1 := fun V hV =>
    zpow_lt_one₀ (valuation_unif_pos₃ (ht V)) (ht V).1 (lt_of_le_of_ne (hN V) (Finsupp.mem_support_iff.1 hV).symm)
  obtain ⟨f, hf⟩ : ∃ f : X.Lˣ, ∀ V ∈ N'.support, V.1.valuation ((s V * f : X.Lˣ) - 1 : X.L) ≤ V.1.valuation (t V) ^ N' V := by
    obtain ⟨f, hf⟩ := WeakApproximationPlaces.approx hX.2.2.1 N'.support (fun V => (s V)⁻¹.val) t (∑ V ∈ N'.support, N' V) fun V _ => ht V
    have : ∀ V ∈ N'.support, V.1.valuation (s V * f - 1 : X.L) ≤ V.1.valuation (t V) ^ N' V := fun V hV => by
      rw [show (s V * f - 1 : X.L) = s V * (f - (s V)⁻¹.val) by simp [mul_sub], map_mul]
      exact (mul_le_of_le_one_left' (s1 V)).trans ((hf V hV).trans (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ (ht V)) (ht V).1.le
        (Finset.single_le_sum (fun V _ => hN V) hV)))
    by_cases e : f = 0
    · exact ⟨1, fun V hV => absurd ((this V hV).trans_lt (lt V hV)) (by simp [e])⟩
    · exact ⟨Units.mk0 f e, this⟩
  have one : ∀ V ∈ N'.support, V.1.valuation (s V * f : X.Lˣ) = 1 := fun V hV => by
    simpa using V.1.valuation.map_one_add_of_lt ((hf V hV).trans_lt (lt V hV))
  have fin : {V : P X.kb X.L | V.1.valuation (s V * f : X.Lˣ) ≠ 1}.Finite := by
    obtain ⟨b, hb, hz⟩ := exists_place_map_ov_iff_finite_fibers h hX
    refine ((hz D.z).union (finite_places_valuation_ne_one₂ hB f.ne_zero)).subset fun V hV => by_contra fun e => hV ?_
    simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_not, ← hb] at e
    simp [s, e.1, e.2]
  choose r hr using fun V => IdeleDivisorExistence.ord_ex hX.2.2.1 V _ (s V * f).ne_zero
  let π : P X.kb X.L → X.Lˣ := fun V => Units.mk0 (t V) fun e => by simpa [e] using valuation_unif_pos₃ (ht V)
  let y : P X.kb X.L → X.Lˣ := ∏ V ∈ fin.toFinset, Pi.mulSingle V (π V) ^ r V
  have y1 : y ∈ S.comap J := prod_mem fun V hV => zpow_mem (by
    have v : N' V = 0 := by_contra fun e => fin.mem_toFinset.1 hV (one V (Finsupp.mem_support_iff.2 e))
    have : J (Pi.mulSingle V (π V)) = Pi.mulSingle V (Lo.pw (π V) 1) := funext fun W => by
      show B2.ScalarMatrixHomGL k X.L _ = _
      by_cases e : W = V
      · subst e; simp only [Pi.mulSingle_eq_same]; exact Units.ext (by simp [B2.ScalarMatrixHomGL, Lo.pw])
      · simp [e]
    rw [Subgroup.mem_comap, this]
    exact ⟨ad_single _ _, Units.mk0 _ (Multiset.prod_ne_zero (hA V v)), fun φ a b =>
      ((tw _ _ Om gen K0 om ψ k F sq N' φ φ V _ hs a v (b V v)).2.2.1 (π V) (ht V)).1⟩) _
  have y2 : ∀ V, y V = if V ∈ fin.toFinset then π V ^ r V else 1 := fun V => by
    simp only [y, Finset.prod_apply, ← Pi.mulSingle_zpow, Finset.prod_pi_mulSingle]
  have f1 : (fun _ => f) ∈ S.comap J := ⟨(affineSimpleCoord_cst hB _).1, 1, fun φ a _ g hg => by
    rw [Units.val_one, one_mul, ← a.2 g hg (B2.ScalarMatrixHomGL k X.L f) trivial 1 (mem_jn_iff_kn.1 (one_mem _)), mul_one]
    exact congrArg φ (funext fun V => (B2.scalarMatrixHom_mul_comm _ _).symm)⟩
  have kn : IsInPrincipalCongruenceLevel N' (J (s * (fun _ => f) * y⁻¹)) := fun V => by
    have e : (J (s * (fun _ => f) * y⁻¹) V).val = diagonal fun _ => ((s V * f * (y V)⁻¹ : X.Lˣ) : X.L) := rfl
    have h1 : V.1.valuation ((s V * f * (y V)⁻¹ : X.Lˣ) : X.L) = 1 := by
      rw [y2]
      split_ifs with c
      · rw [Units.val_mul, map_mul, hr V _ (ht V)]
        simpa [π] using mul_inv_cancel₀ (zpow_pos (valuation_unif_pos₃ (ht V)) (r V)).ne'
      · simpa using c
    have kx : J (s * (fun _ => f) * y⁻¹) V ∈ Kx k V := mem_kx_of_entries_mem_of_det (fun a b => by
      rw [← V.1.valuation_le_one_iff, e, diagonal_apply]
      split_ifs
      exacts [h1.le, by simp]) (by rw [e, det_diagonal, map_prod]; exact Finset.prod_eq_one fun _ _ => h1)
    by_cases v : N' V = 0
    · rw [v]; exact cong_zero_of_mem_Kx₂ kx
    refine ⟨kx, fun u hu a b => ?_⟩
    have v := Finsupp.mem_support_iff.2 v
    rw [e, Matrix.sub_apply, diagonal_apply, Matrix.one_apply, y2, if_neg fun c => fin.mem_toFinset.1 c (one V v), inv_one, mul_one, B2.valuation_eq_of_isUniformizer₃ hu (ht V)]
    split_ifs
    · exact hf V v
    · simp
  have u1 : s * (fun _ => f) * y⁻¹ ∈ S.comap J := ⟨isAdelicFamily_of_mem_level kn, 1, fun φ a _ g hg => by
    rw [Units.val_one, one_mul, ← a.2 g hg 1 trivial _ kn, show (cst 1 : ExtendedMatrixFamily X k) = 1 from rfl, one_mul]⟩
  have := mul_mem (mul_mem u1 y1) (inv_mem f1)
  rw [inv_mul_cancel_right, mul_inv_cancel_right] at this
  exact e1 ▸ this.2

theorem isC0_degree_character_mul (hX : X.IsValidConstantExtension) (c : Om) (a : IsCuspFormWithoutCentralCharacter N' φ) : IsCuspFormWithoutCentralCharacter N' fun g => c ^ B2.dg g * φ g := by
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  refine ⟨a.1, fun g hg γ => ?_, fun g u hg hu => ?_, fun j p q g hg => (a.2.2.2 j p q g hg).imp fun E H E' b R hR nu hn => ?_⟩
  · simp only [a.2.1 g hg, (deg_mul_of_isDeg hB hg (affineSimpleCoord_cst hB γ).2).2, add_zero]
  · simp only [a.2.2.1 g u hg hu, B2.dg, B2.isDeg_mul_of_mem_Kx g fun V => (hu V).1]
  · have : ∀ u, IsDeg (nu u * g) = IsDeg g := fun u => B2.isDeg_eq_of_valuation_det_eq fun V => by rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, B2.det_eq_one_of_un (hn u), one_mul]
    simp only [B2.dg, this, ← Finset.mul_sum, H E' b R hR nu hn, mul_zero]

theorem trace_eq_of_twist_equiv {Y Y' : Submodule Om (ExtendedMatrixFamily X k → Om)} (hY : ∀ φ ∈ Y', ∀ g, ¬ IsAdelicFamily g → φ g = 0) (e : Y ≃ₗ[Om] Y') {w : ExtendedMatrixFamily X k → Om} (he : ∀ φ g, (e φ).1 g = w g * φ.1 g) {R}
    (hR : ∀ φ g, IsAdelicFamily g → R (e φ).1 g = w g * R φ.1 g) (hw : ∀ g, w g ≠ 0) : trc X Y' R = trc X Y R := by
  by_cases ex : ∃ T : Y →ₗ[Om] Y, ∀ φ g, IsAdelicFamily g → (T φ).1 g = R φ.1 g
  · rw [trace_eq_linearMap_trace_of_agree hY (e.conj ex.choose) fun φ g hg => ?_, LinearMap.trace_conj']
    · exact Eq.symm (dif_pos ex)
    · obtain ⟨φ, rfl⟩ := e.surjective φ
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, he, hR _ _ hg, ex.choose_spec _ _ hg]
  · refine (dif_neg fun ⟨T, hT⟩ => ex ⟨e.symm.conj T, fun φ g hg => mul_left_cancel₀ (hw g) ?_⟩).trans (Eq.symm (dif_neg ex))
    rw [← he, ← hR _ _ hg, ← hT _ _ hg, LinearEquiv.conj_apply_apply, e.apply_symm_apply, e.symm_symm]

theorem spectralTwist_of_premises : BaseChangeAuxiliaryClaim → B2.CuspFormTwistsAndAdjoints → CuspFormsFiniteSupport → Diag → E0 → TwoPlaceOperatorRelation → TwistsShareCoefficient := by
  intro kb tw _ _ h _ ka K _ _ _ X Om _ _ k hX hk _ D N' hD hP sq c A Φ hs hΦ hA
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  obtain ⟨gen, K0, om, ψ, F⟩ := exists_isGlobalCharacterFrame₂ (Om := Om) hX.2.2.1
  have hN := (pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP).1
  have b0 := period_pos₂ hX hk hD
  have z := ad_az_and_isDeg_az h hX hD 1
  have au : ∀ φ : ExtendedMatrixFamily X k → Om, IsCuspFormWithoutCentralCharacter N' φ → B2.IsLeftRightInvariantOfLevel ⊤ N' φ := fun φ => HeckeRootBoundMain.au_top_of_isC0_of_adelic_cst fun γ => (affineSimpleCoord_cst hB γ).1
  have tw' := fun φ a V A v => tw _ _ Om gen K0 om ψ k F sq N' φ φ V A hs (au φ a) v
  let M : Om → Module.End Om (ExtendedMatrixFamily X k → Om) := fun c => LinearMap.mulLeft Om fun g => c ^ B2.dg g
  have m1 : ∀ c A, c ^ D.b = 1 → ∀ φ ∈ HeckeEigenspace X D N' sq A, M c φ ∈ HeckeEigenspace X D N' sq (A.tw c) := fun c A hc => by
    have c0 : c ≠ 0 := by rintro rfl; simp [b0.ne'] at hc
    refine (Submodule.span_le (p := (HeckeEigenspace X D N' sq (A.tw c)).comap (M c))).2 fun φ ⟨p, q, r, s⟩ => mem_cuspFormSpan_of_isPeriodicCuspForm ⟨isC0_degree_character_mul hX c p, fun g hg => by simp [M, q g hg], fun g => ?_⟩
      fun V v => (tw' φ p V _ v (s V v)).1 c c0
    show c ^ B2.dg (az X D 1 * g) * φ (az X D 1 * g) = c ^ B2.dg g * φ g
    rw [r]
    by_cases hg : IsAdelicFamily g
    · simp [(deg_mul_of_isDeg hB hg z.2).2, zpow_add₀ c0, hc]
    · simp [q g hg]
  have m2 : ∀ c φ, c ≠ 0 → M c⁻¹ (M c φ) = φ := fun c φ c0 => funext fun g => by simp [M, zpow_ne_zero _ c0]
  refine ⟨⟨fun hA' => ?_, fun hc e => hA ((Submodule.eq_bot_iff _).2 fun φ a => ?_)⟩, fun hc => ?_⟩
  · obtain ⟨φ, ⟨p, q, r, s⟩, g, n⟩ := exists_apply_ne_zero_of_span_ne_bot hA
    obtain ⟨φ', ⟨p', q', r', s'⟩, g', n'⟩ := exists_apply_ne_zero_of_span_ne_bot hA'
    have a : IsAdelicFamily g := by_contra fun e => n (q g e)
    have a' : IsAdelicFamily g' := by_contra fun e => n' (q' g' e)
    have o := fun V v => ((tw' φ' p' V _ v (s' V v)).2.1 _ ⟨g', a', n'⟩ (s' V v)).2
    have c0 : c ≠ 0 := by
      rintro rfl
      have : Infinite (P X.kb X.L) := FunctionFieldLFunctionRoots.infPl_holds _ _ hX.2.2.1
      obtain ⟨V, v⟩ := Infinite.exists_notMem_finset N'.support
      have v := Finsupp.notMem_support_iff.1 v
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (hk.trans (s V v).1.ge)
      exact o V v (Multiset.mem_map.2 ⟨x, hx, by rw [zero_pow (Nat.ne_of_gt (hB.2.2.2.2.2.2.1 V).1), zero_mul]⟩)
    obtain ⟨κ, H⟩ := exists_eigenvalue_mul_az_one tw F h hX hD hN hs o
    have cm := Subgroup.mem_center_iff.1 (az_mem_center (X := X) (D := D) 1)
    have h1 := H φ' (au _ p') s' g' a'
    have h2 := H _ (au _ (isC0_degree_character_mul hX c p)) (fun V v => (tw' φ p V _ v (s V v)).1 c c0) g a
    rw [cm, r', eq_comm, mul_eq_right₀ n'] at h1
    rw [h1, cm] at h2
    simpa [r, n, (deg_mul_of_isDeg hB a z.2).2, zpow_add₀ c0, zpow_ne_zero _ c0] using h2
  · have := m1 c A hc φ a
    rw [e, Submodule.mem_bot] at this
    rw [← m2 c φ (by rintro rfl; simp [b0.ne'] at hc), this, map_zero]
  · have c0 : c ≠ 0 := by rintro rfl; simp [b0.ne'] at hc
    have m3 := m1 c⁻¹ (A.tw c) (by simp [hc])
    rw [show (A.tw c).tw c⁻¹ = A from funext fun V => by simp [Sat.tw, pow_ne_zero _ c0]] at m3
    have f : HasFiniteSupportInDegree N' 0 Φ := by simpa [dl, kr, HasFiniteSupportInDegree] using (kb ka K X Om k hX hk ‹_› D N' hD hP 0 [] Φ hΦ (by simp)).2.1
    refine trace_eq_of_twist_equiv (fun φ a => (isPeriodicCuspForm_of_mem_cuspFormSpan hN a).2.1) (LinearEquiv.ofLinear ((M c).restrict (m1 c A hc)) ((M c⁻¹).restrict m3)
      (LinearMap.ext fun φ => Subtype.ext (show M c (M c⁻¹ φ.1) = φ.1 by simpa using m2 c⁻¹ φ (inv_ne_zero c0))) (LinearMap.ext fun φ => Subtype.ext (m2 c φ c0)))
      (w := fun g => c ^ B2.dg g) (fun _ _ => rfl) (fun φ g hg => ?_) fun g => zpow_ne_zero _ c0
    simp only [Rop_eq_sum_levelCoset_support f, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu := (finite_levelCoset_support_of_hasFiniteSupportInDegree f).mem_toFinset.1 hu
    show _ * (c ^ B2.dg _ * _) = _ * (_ * _)
    rw [(tf_iterate_mul_ad_degree h hX hk _ _ 1).2.2, (deg_mul_of_isDeg hB hg (f.choose_spec _ hu.1 hu.2).1).1, add_zero, mul_left_comm]
    rfl
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
