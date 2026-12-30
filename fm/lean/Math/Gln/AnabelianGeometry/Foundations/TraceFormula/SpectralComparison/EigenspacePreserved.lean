import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClassesLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.FiniteDoubleCosets
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
variable {X : Ce ka K} {D : WeightData ka K Om k} {Φ Ψ φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}
variable {sq : Om} {V : P X.kb X.L}

theorem eigAt_comp_tf (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (i : Inv N' φ) (v : N' V = 0) {A} (a : EigAt sq φ V A) : EigAt sq (fun g => φ (tf X g)) (pl X V) A := by
  have T := spectralTwistedFrobenius_of_premises h ka K X ℚ k hX hk
  have tb : Bijective (tg X : G X k → _) := by
    have : (tg X : G X k → _)^[X.n - 1 + 1] = id := by rw [Nat.sub_add_cancel (one_le_constantExtensionDegree h hX)]; exact funext (tg_iterate_n_eq_self h hX)
    exact ⟨Injective.of_comp (f := (tg X)^[X.n - 1]) (by rw [← iterate_succ, this]; exact injective_id),
      Surjective.of_comp (g := (tg X)^[X.n - 1]) (by rw [← iterate_succ', this]; exact surjective_id)⟩
  have d : (pl X V).deg = V.deg := by
    obtain ⟨-, n1, -, -, -, h3, h4⟩ := h ka K X ℚ 1 hX le_rfl
    obtain ⟨x, hx, -⟩ := (h3 V).1
    exact (Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ n1) ((((h4 x).2.1 V hx).1).trans ((h4 x).2.1 _ (ov_pl_iterate_of_comap (pl_eq_comap_theta₂ h hX) hx 1)).1.symm)).symm
  refine ⟨a.1, fun n s hs g hg => ?_⟩
  have hg' := (T g g).2.2.1.2 hg
  let E : G X k ⧸ Kx k (pl X V) ≃ G X k ⧸ Kx k V := Quotient.congr (Equiv.ofBijective _ tb) fun a b => by
    simp only [QuotientGroup.leftRel_apply, Equiv.ofBijective_apply]
    rw [← map_inv, ← map_mul, twist_mem_maximalCompact_iff h hX]
  rw [d, ← a.2 n _ (isUnif_theta_of_isUnif_pl h hX hs) _ hg', ← finsum_comp_equiv E]
  refine finsum_congr fun c => ?_
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (tg X c.out)
  rw [show E c = (tg X c.out : G X k) from congrArg E c.out_eq.symm, e]
  refine finsum_congr_Prop (propext (and_congr ((isIntegralAtPlace_twist_iff h hX).symm.trans ⟨fun b => isIntegralAtPlace_mul b (mem_kx_iff_isIntegralAtPlace.1 u.2).1,
    fun b => by simpa using isIntegralAtPlace_mul (g := tg X c.out * u.1) b (mem_kx_iff_isIntegralAtPlace.1 u.2).2⟩) ?_)) fun _ => ?_
  · rw [Units.val_mul, det_mul, map_mul, valuation_det_eq_one_of_mem_maximalCompact₂ u.2, mul_one, ← map_pow, ← valuation_map_eq_iff_of_comap_eq _ (pl_eq_comap_theta₂ h hX V).symm, map_pow, map_pow, RingHom.map_det]
    rfl
  · rw [Pi.mulSingle_mul, ← mul_assoc, (i _ (ad_mul hg' (ad_single _ _))).2 _ (kn_mulSingle v u.2), ← (T g g).2.2.2.2.2.2, ← (T _ _).1]

theorem eigAt_comp_tf_iterate (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N} (hP : IsPullbackDivisor X N N') (A : Sat X.kb X.L Om) (n : ℕ) : ∃ A' : Sat X.kb X.L Om, ∀ φ : ExtendedMatrixFamily X k → Om, Inv N' φ →
    (∀ V, N' V = 0 → EigAt sq φ V (A V)) → ∀ V, N' V = 0 → EigAt sq (fun g => φ ((tf X)^[n] g)) V (A' V) := by
  induction n with
  | zero => exact ⟨A, fun _ _ a => a⟩
  | succ n ih =>
    obtain ⟨A', ih⟩ := ih
    refine ⟨fun V => A' ((Equiv.ofBijective _ (pl_bijective h hX)).symm V), fun φ i a V v => ?_⟩
    obtain ⟨V, rfl⟩ := (pl_bijective h hX).2 V
    obtain ⟨x, hx, -⟩ := ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
    rw [hP x (pl X V) (ov_pl_iterate_of_comap (pl_eq_comap_theta₂ h hX) hx 1), ← hP x V hx] at v
    simp only [Equiv.ofBijective_symm_apply_apply]
    exact eigAt_comp_tf h hX hk (inv_comp_tf_iterate (spectralTwistedFrobenius_of_premises h) hX hk hP i n) v (ih φ i a V v)

theorem eigAt_right_translate (i : Inv N' φ) (v : N' V = 0) {A} (a : EigAt sq φ V A) {u : ExtendedMatrixFamily X k} (hu : IsAdelicFamily u) (hV : u V ∈ Kx k V) : EigAt sq (fun g => φ (g * u)) V A := by
  refine ⟨a.1, fun n t ht g hg => ?_⟩
  rw [← a.2 n t ht _ (ad_mul hg hu)]
  have b : IsAdelicFamily (g * u * Pi.mulSingle V (u V)⁻¹) := ad_mul (ad_mul hg hu) (ad_single _ _)
  rw [a.2 n t ht _ (ad_mul hg hu), ← (i _ (ad_mul hg hu)).2 _ (kn_mulSingle v (inv_mem hV)), ← a.2 n t ht _ b]
  refine finsum_congr fun c => finsum_congr fun _ => Eq.trans (congrArg φ (funext fun W => ?_)) ((i _ (ad_mul b (ad_single _ _))).2 _ (kn_mulSingle v hV))
  by_cases e : W = V
  · subst e; simp
  · simp [e]

theorem exists_end_eq_heckeZ {gen K0 om ψ} (br : ClosureApproximationDescent) (F : IsGlobalCharacterFrame X.kb X.L Om gen K0 om ψ) (hk : 1 ≤ k) {t} (ht : B.IsUnif V t) (n : ℕ) : ∃ Z : Module.End Om (ExtendedMatrixFamily X k → Om), ∀ φ, Z φ = B2.IntegralCosetSum V t n φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨∑ c ∈ (finite_integral_cosets_det_valuation (k := k) br F ht n).toFinset, LinearMap.funLeft Om Om fun g => g * Pi.mulSingle V c.out, fun φ => funext fun g => ?_⟩
  refine Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum _ (finite_integral_cosets_det_valuation br F ht n)).symm
  simp [LinearMap.funLeft]

theorem eigAt_of_mem_span {gen K0 om ψ} (br : ClosureApproximationDescent) (F : IsGlobalCharacterFrame X.kb X.L Om gen K0 om ψ) (hk : 1 ≤ k) {A : Multiset Om} (hA : A.card = k) {S : Set (ExtendedMatrixFamily X k → Om)} (hS : ∀ φ ∈ S, EigAt sq φ V A)
    (a : φ ∈ Submodule.span Om S) : EigAt sq φ V A := by
  refine ⟨hA, fun n t ht g hg => ?_⟩
  obtain ⟨Z, hZ⟩ := exists_end_eq_heckeZ br F hk ht n
  refine (congrFun (hZ φ) g).symm.trans ?_
  induction a using Submodule.span_induction with
  | mem f b => exact (congrFun (hZ f) g).trans ((hS f b).2 n t ht g hg)
  | zero => simp
  | add a b _ _ p q => simp [p, q, mul_add]
  | smul c a _ p => simp [p, mul_left_comm]

theorem card_eq_of_heckeEigenspace_ne_bot {A} (a : HeckeEigenspace X D N' sq A ≠ ⊥) (v : N' V = 0) : (A V).card = k := by
  obtain ⟨φ, b, -⟩ := exists_apply_ne_zero_of_span_ne_bot a
  exact (b.2.2.2 V v).1

theorem eq_smul_on_heckeEigenspace {t} (ht : B.IsUnif V t) {n : ℕ} {Z : Module.End Om (ExtendedMatrixFamily X k → Om)} (hZ : ∀ φ, Z φ = B2.IntegralCosetSum V t n φ) (v : N' V = 0) (A) :
    ∀ φ ∈ HeckeEigenspace X D N' sq A, Z φ = (sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC (A V) n) • φ := fun φ a => by
  refine LinearMap.eqOn_span (f := Z) (g := (sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC (A V) n) • LinearMap.id) (fun φ b => funext fun g => ?_) a
  rw [hZ]
  by_cases e : IsAdelicFamily g
  · exact (b.2.2.2 V v).2 n t ht g e
  · simp [B2.IntegralCosetSum, b.2.1 g e, fun c => b.2.1 _ (mt (ad_mul_iff (ad_single V c)).1 e)]

theorem exists_projector_eigenspace {gen K0 om ψ} (br : ClosureApproximationDescent) (tw : B2.CuspFormTwistsAndAdjoints) (F : IsGlobalCharacterFrame X.kb X.L Om gen K0 om ψ) (hk : 1 ≤ k) (hs : sq ^ 2 = Nat.card X.kb) {A} (a : HeckeEigenspace X D N' sq A ≠ ⊥) {I : Type} (S : Finset I)
    (C : I → Sat X.kb X.L Om) (h1 : ∀ i, HeckeEigenspace X D N' sq (C i) ≠ ⊥) (h2 : ∀ i ∈ S, ¬ ∀ V, N' V = 0 → A V = C i V) :
    ∃ p : Module.End Om (ExtendedMatrixFamily X k → Om), (∀ φ ∈ HeckeEigenspace X D N' sq A, p φ = φ) ∧ ∀ i ∈ S, ∀ φ ∈ HeckeEigenspace X D N' sq (C i), p φ = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i S _ ih =>
    obtain ⟨p, p1, p2⟩ := ih fun i b => h2 i (Finset.mem_insert_of_mem b)
    obtain ⟨V, n, v, e⟩ : ∃ V n, N' V = 0 ∧ sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC (A V) n ≠ sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC (C i V) n := by
      by_contra! H
      obtain ⟨φ, b, g, c⟩ := exists_apply_ne_zero_of_span_ne_bot a
      refine h2 i (Finset.mem_insert_self _ _) fun V v => ((tw _ _ Om gen K0 om ψ k F sq N' φ φ V _ hs (B2.isC0_au_top b.1) v (b.2.2.2 V v)).2.1 _
        ⟨g, by_contra fun e => c (b.2.1 g e), c⟩ ⟨card_eq_of_heckeEigenspace_ne_bot (h1 i) v, fun n => ?_⟩).1.symm
      rw [← H V n v]; exact (b.2.2.2 V v).2 n
    have := F.1
    obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds _ _ F.2.1).1 V
    obtain ⟨Z, hZ⟩ := exists_end_eq_heckeZ br F hk ht n
    have s := eq_smul_on_heckeEigenspace (D := D) (sq := sq) ht hZ v
    generalize sq ^ ((k - 1) * V.deg * n) = y at e s
    refine ⟨(y * FunctionFieldLFunctionRoots.hC (A V) n - y * FunctionFieldLFunctionRoots.hC (C i V) n)⁻¹ • p ∘ₗ (Z - (y * FunctionFieldLFunctionRoots.hC (C i V) n) • 1), fun φ b => ?_, fun j b φ c => ?_⟩
    · simp [s _ φ b, p1 φ b, ← sub_smul, smul_smul, sub_ne_zero.2 e]
    · rcases Finset.mem_insert.1 b with rfl | b
      · simp [s _ φ c]
      · simp [s _ φ c, p2 j b φ c]

theorem isShiftedBaseKernel_eq_comp_az_mul [CharZero Om] [IsAlgClosed Om] (h : E0) (br : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') {r} (a : IsShiftedBaseKernel X D r Φ) (b : IsShiftedBaseKernel X D 0 Ψ) {u} (hu : IsAdelicFamily u) :
    Φ u = Ψ (az X D r * u) := by
  obtain ⟨W, a1, a⟩ := a
  obtain ⟨W', b1, b⟩ := b
  obtain ⟨β, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h hX
  choose d hd using fun x => (br ka K X ℚ k hX hk x (D.N x) (a.1 x)).2.1 u
  rw [a.2.2.2 u d hu hd, b.2.2.2 _ (fun x => if x = D.z then io X (sc k (D.t ^ (D.M * r))) * d x else d x) (ad_mul (ad_az_and_isDeg_az h hX hD r).1 hu) fun x V hV => ?_]
  · refine if_congr (forall₂_congr fun x hx => by rw [if_neg fun e : x = D.z => hx (e ▸ hD.1)]) (Finset.prod_congr rfl fun x hx => ?_) rfl
    simp only [bx, mul_zero, zpow_zero, inclusion_scalar_one, one_mul, ite_self, wt]
    refine if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl
    rw [(((localWeightCharacters_of_premises h br ka K X Om k hX hk ‹_› D N' hD hP).1 x hx).2 _ (a1 x hx)).2 _ (b1 x hx) _ e]
  · have := hd x V hV
    simp only [Pi.mul_apply, az, hb, (hb _ _).1 hV]
    split_ifs
    · simpa [mul_assoc] using this
    · simpa using this

theorem Rop_eq_Rop_of_isShiftedBaseKernel [CharZero Om] [IsAlgClosed Om] (h : E0) (br : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') {r} (a : IsShiftedBaseKernel X D r Φ) (b : IsShiftedBaseKernel X D 0 Ψ) (c : IsBiinvariant₂ N' Ψ)
    (G : IsPeriodicCuspForm D N' φ) {g} (hg : IsAdelicFamily g) : Rop X N' Φ φ g = Rop X N' Ψ φ g := by
  have := kernel_finsum_translate c (inv_comp_tf_iterate (spectralTwistedFrobenius_of_premises h) hX hk hP (invariant_of_isC0 G.1) (X.n - 1)) hg (ad_az_and_isDeg_az h hX hD (-r)).1
  rw [convolution_eq_finsum_quotient, convolution_eq_finsum_quotient]
  refine Eq.trans (finsum_congr fun u => ?_) (this.symm.trans (finsum_congr fun u => ?_))
  · split_ifs with e
    · rw [isShiftedBaseKernel_eq_comp_az_mul h br hX hk hD hP a b e, az_eq_az_one_zpow r, az_eq_az_one_zpow (-r), _root_.zpow_neg, inv_inv]
    · rfl
  · rw [Subgroup.mem_center_iff.1 (az_mem_center _) g, mul_assoc, (tf_iterate_mul_ad_degree h hX hk _ _ _).1, iterate_fixed (tf_az_fixed h hX _), az_eq_az_one_zpow, apply_zpow_mul_of_periodic G.2.2]

theorem periodicCuspOperator_maps_eigenspace (h : E0) (br : ClosureApproximationDescent) {gen K0 om ψ} (F : IsGlobalCharacterFrame X.kb X.L Om gen K0 om ψ) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hD : D.IsValidWeightData) (hP : IsPullbackDivisor X D.N N') {r} (b : IsShiftedBaseKernel X D r Ψ) (c : IsBiinvariant₂ N' Ψ)
    {d} (f : HasFiniteSupportInDegree N' d Ψ) (A) : ∃ A', ∀ φ ∈ HeckeEigenspace X D N' sq A, KernelOperatorEnd f φ ∈ HeckeEigenspace X D N' sq A' := by
  obtain ⟨A', H⟩ := eigAt_comp_tf_iterate (sq := sq) h hX hk hP A (X.n - 1)
  obtain ⟨W, -, b⟩ := b
  refine ⟨A', (Submodule.span_le (p := (HeckeEigenspace X D N' sq A').comap (KernelOperatorEnd f))).2 fun φ ⟨p, q, s, e⟩ => mem_cuspFormSpan_of_isPeriodicCuspForm (isPeriodicCuspForm_operator h hX hk hP c f ⟨p, q, s⟩) fun V v => ?_⟩
  have e := H φ (invariant_of_isC0 p) e V v
  refine eigAt_of_mem_span br F hk e.1 (S := {φ | EigAt sq φ V (A' V)}) (fun _ a => a) ?_
  show Rop X N' Ψ φ ∈ _
  rw [Rop_eq_sum_levelCoset_support f]
  refine sum_mem fun u hu => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hu := (finite_levelCoset_support_of_hasFiniteSupportInDegree f).mem_toFinset.1 hu
  exact eigAt_right_translate (inv_comp_tf_iterate (spectralTwistedFrobenius_of_premises h) hX hk hP (invariant_of_isC0 p) _) v e hu.1
    ((mem_kx_and_exists_cong_of_tn_ne_zero h br hX hk b hu.1 hu.2).1 V fun ⟨x, y, z⟩ => ((pullbackLevel_nonneg_and_eq_zero_iff h hX hD hP).2 V).1 v x y z)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
