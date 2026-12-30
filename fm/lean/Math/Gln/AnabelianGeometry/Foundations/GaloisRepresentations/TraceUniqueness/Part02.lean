import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.GaloisSide
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part09
noncomputable section
open Classical Pointwise
namespace PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands FunctionFieldLanglands.B2 FunctionFieldLanglands.DoubleCosetMass
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [Field R] {k : ℕ} {N L : B.HDiv ka K}
  {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka R} {S : Finset (P ka K)}

theorem exists_finite_average_kn_invariant (g0 : G0) (fr : IsGlobalCharacterFrame ka K R gen K0 om ψ) {φ : Fam ka K k → R} (h : IsCuspFormWithoutCentralCharacter L φ) (hL : ∀ V, V ∉ S → L V = 0) (hN : 0 ≤ N) :
    ∃ (n : ℕ) (y : Fin n → Fam ka K k), n ≠ 0 ∧ (∀ i, IsSupportedOnPlaces₂ S (y i) ∧ IsInPrincipalCongruenceLevel N (y i)) ∧
      ∀ g x, IsAdelicFamily g → IsInPrincipalCongruenceLevel N x → ∑ i, φ (g * x * y i) = ∑ i, φ (g * y i) := by
  have le := adelicCongruenceSubgroup_add_le_and_relIndex_ne_zero (k := k) g0 fr hN h.1
  obtain ⟨-, -, gN⟩ := g0 ka K R gen K0 om ψ k fr
  have gJ := (gN N hN).1
  have gJ' := (gN _ (add_nonneg hN h.1)).1
  have : ((AdelicCongruenceSubgroup k (N + L)).subgroupOf (AdelicCongruenceSubgroup _ N)).FiniteIndex := ⟨le.2⟩
  have := Fintype.ofFinite (AdelicCongruenceSubgroup k N ⧸ (AdelicCongruenceSubgroup k (N + L)).subgroupOf (AdelicCongruenceSubgroup _ N))
  have ak : ∀ {y : Fam ka K k}, IsInPrincipalCongruenceLevel N y → IsAdelicFamily y := fun a => ad_of_forall_mem_Kx fun V => (a V).1
  let tr : Fam ka K k → Fam ka K k := fun u V => if V ∈ S then u V else 1
  have t1 : ∀ u, IsInPrincipalCongruenceLevel N u → IsSupportedOnPlaces₂ S (tr u) ∧ IsInPrincipalCongruenceLevel N (tr u) := fun u hu => ⟨fun V hV => if_neg hV, fun V => by
    simp only [tr]; split_ifs; exacts [hu V, cong_one₂ _ _]⟩
  have t2 : ∀ u : AdelicCongruenceSubgroup k N, ∀ g, IsAdelicFamily g → φ (g * tr u.1) = φ (g * u.1) := fun u g hg => by
    have hu := (gJ _).1 u.2
    rw [← h.2.2.1 _ ((tr u.1)⁻¹ * u.1) (adelic_mul hg (ak (t1 _ hu).2)) fun V => by
      by_cases e : V ∈ S
      · simpa [tr, e] using cong_one₂ V _
      · simpa [tr, e, hL V e] using cong_zero_of_mem_Kx (hu V).1]
    simp [mul_assoc]
  refine ⟨_, fun i => tr ((Fintype.equivFin (AdelicCongruenceSubgroup k N ⧸ (AdelicCongruenceSubgroup k (N + L)).subgroupOf (AdelicCongruenceSubgroup _ N))).symm i).out.1, Fintype.card_ne_zero,
    fun i => t1 _ ((gJ _).1 (Subtype.prop _)), fun g x hg hx => ?_⟩
  simp only [t2 _ _ hg, t2 _ _ (adelic_mul hg (ak hx))]
  rw [Equiv.sum_comp (Fintype.equivFin _).symm fun c : AdelicCongruenceSubgroup k N ⧸ (AdelicCongruenceSubgroup k (N + L)).subgroupOf (AdelicCongruenceSubgroup _ N) => φ (g * x * c.out.1),
    Equiv.sum_comp (Fintype.equivFin _).symm fun c : AdelicCongruenceSubgroup k N ⧸ (AdelicCongruenceSubgroup k (N + L)).subgroupOf (AdelicCongruenceSubgroup _ N) => φ (g * c.out.1)]
  have := sum_cosets_mul_left_eq ((AdelicCongruenceSubgroup k (N + L)).subgroupOf (AdelicCongruenceSubgroup _ N)) (fun u => φ (g * u.1)) (fun u l hl => by
    simpa [mul_assoc] using h.2.2.1 _ _ (adelic_mul hg (ak ((gJ _).1 u.2))) (kn_of_kn_add h.1 hN (add_comm N L ▸ (gJ' _).1 hl)))
    ⟨x, (gJ x).2 hx⟩
  simpa [mul_assoc] using this

theorem exists_central_positive_degree_invariant (fr : IsGlobalCharacterFrame ka K R gen K0 om ψ) {φ φ' : Fam ka K (k + 1) → R} (c : IsFiniteOrderCuspForm N φ) (c' : IsFiniteOrderCuspForm L φ') :
    ∃ (z : Fam ka K (k + 1)) (e : ℕ), 1 ≤ e ∧ IsAdelicFamily z ∧ z ∈ Subgroup.center _ ∧ IsDeg z e ∧
      (∀ g, IsAdelicFamily g → φ (z * g) = φ g) ∧ ∀ g, IsAdelicFamily g → φ' (z * g) = φ' g := by
  have := fr.1
  have := FunctionFieldLFunctionRoots.infPl_holds ka K fr.2.1
  obtain ⟨v⟩ : Nonempty (P ka K) := inferInstance
  obtain ⟨t, ht⟩ := fr.2.2.2.2.1.2.2.1 v
  lift t to Kˣ using Ne.isUnit fun e => B.Voc_unif_ne_zero v ht (by rw [e, map_zero])
  obtain ⟨M, hM, eM⟩ := c.2.2.2.1
  obtain ⟨M', hM', eM'⟩ := c'.2.2.2.1
  have cz := centralElementAtPlace_mem_center (k := k + 1) v t
  have az := isAdelicFamily_centralElementAtPlace (k := k + 1) v t
  refine ⟨CentralElementAtPlace v t (M * M'), M * M' * (k + 1) * v.deg, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM') k.succ_pos) (one_le_place_degree fr.1 fr.2.1 v),
    az _, cz _, ?_, fun g hg => ?_, fun g hg => ?_⟩
  · convert isDeg_centralElementAtPlace (k := k + 1) v _ ht (M * M') using 1
    push_cast; ring
  · rw [← centralElementAtPlace_pow]; exact eM g _ hg (az _) (cz _)
  · rw [mul_comm (M : ℤ), ← centralElementAtPlace_pow]; exact eM' g _ hg (az _) (cz _)

theorem eigenform_mem_span_of_same_satake (ir : Irr) (cl : FiniteCuspDataOfLevel) (ot : CuspFormOrthogonalUnlessDual) (lv : DoubleCosetMass.MassLevelChange) (m0 : M0) (g0 : G0) (g1 : G1) (fs : CuspFormsFiniteSupport) (fr : IsGlobalCharacterFrame ka K R gen K0 om ψ) {sq : R}
    (hsq : sq ^ 2 = Nat.card ka) {φ φ' : Fam ka K (k + 1) → R} {A : Sat ka K R} (E1 : Eig sq (sS S) φ A) (E2 : Eig sq (sS S) φ' A) :
    ∃ F ∈ TranslateSpan S φ, ∀ g, IsAdelicFamily g → φ' g = F g := by
  have := fr.2.2.1
  have up : ∀ V : P ka K, ∃ t : Kˣ, B.IsUnif V (t : K) := fun V => by
    obtain ⟨t, ht⟩ := fr.2.2.2.2.1.2.2.1 V
    lift t to Kˣ using Ne.isUnit fun e => B.Voc_unif_ne_zero V ht (by rw [e, map_zero])
    exact ⟨t, ht⟩
  choose pi hpi using up
  by_contra H
  let ρ := LinearMap.funLeft R R (Subtype.val : {g : Fam ka K (k + 1) // IsAdelicFamily g} → _)
  obtain ⟨la, l1, l0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := (TranslateSpan S φ).map ρ) (x := ρ φ')
    (fun ⟨F, a, b⟩ => H ⟨F, a, fun g hg => (congrFun b ⟨g, hg⟩).symm⟩) inferInstance
  replace l0 : ∀ F ∈ TranslateSpan S φ, la (ρ F) = 0 := fun F a =>
    (Submodule.mem_bot R).1 (l0 ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem a))
  obtain ⟨N₁, c1, -, e1⟩ := id E1
  obtain ⟨N, c2, -, e2⟩ := E2
  obtain ⟨z, E, hE, az, cz, dz, z1, z2⟩ := exists_central_positive_degree_invariant fr c1 c2
  obtain ⟨m, f, f', A', _, -, du, sp, pr⟩ := cl ka K R gen K0 om ψ k fr sq N _ _ hsq c2.1 hE az cz dz
  let b : Fin m → R := fun i => if ∀ V : P ka K, V.1 ∉ sS S → A' i V = A V then la (ρ (f i)) else 0
  let Ψ : Fam ka K (k + 1) → R := ∑ i, b i • f' i
  have hΨ : ∀ g, Ψ g = ∑ i, b i * f' i g := fun g => by simp [Ψ]
  have key : ∀ F, IsCuspFormWithoutCentralCharacter N F → (∀ g, IsAdelicFamily g → F (z * g) = F g) → (∀ V : P ka K, V.1 ∉ sS S → EigAt sq F V (A V)) →
      ∑ d ∈ Finset.range E, DegreeClassIntegral N d (Ψ * F) = la (ρ F) := fun F c0 zf eF => by
    obtain ⟨c, hc⟩ := sp F c0 zf
    have pc : ∀ i, ∑ d ∈ Finset.range E, DegreeClassIntegral N d (F * f' i) = c i := fun i => by
      simp only [degreeClassIntegral_linear_combination fs fr (isC0_of_isFiniteOrderCuspForm (pr i).2.1) f c hc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, du]
    have : ρ F = ∑ i, c i • ρ (f i) := funext fun g => by simpa [ρ] using hc g.1 g.2
    simp only [degreeClassIntegral_linear_combination fs fr c0 f' b fun g _ => hΨ g]
    rw [Finset.sum_comm, this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_comm (f' i), pc, map_smul, smul_eq_mul, mul_comm]
    by_cases e : c i = 0
    · simp [e]
    obtain ⟨cf, cf', zi, ei⟩ := pr i
    have au' := isLeftRightInvariantOfLevel_mul (isC0_au_top c0) (au_top_of_isFiniteOrderCuspForm cf')
    refine congrArg _ (if_pos fun V hV => ?_)
    have a := (e2 V hV).1
    exact Multiset.map_injective inv_injective (ot ka K R gen K0 om ψ _ fr sq _ E F (f' i) V _ _ hsq c0 (au_top_of_isFiniteOrderCuspForm cf') a (eF V hV) (ei V a).2.1
      ⟨hE, au', itg_add_deg_of_central_invariant g0 fs fr m0 c0 au' az cz dz fun g hg => congrArg₂ (· * ·) (zf g hg) (zi g hg).2⟩ ((pc i).trans_ne e))
  have n0 : ∃ g, IsAdelicFamily g ∧ Ψ g ≠ 0 := by
    by_contra! H
    refine l1 ((key φ' (isC0_of_isFiniteOrderCuspForm c2) z2 fun V hV => (e2 V hV).2).symm.trans ?_)
    simp [degreeClassIntegral_linear_combination (n := 0) (φ := Ψ) fs fr (isC0_of_isFiniteOrderCuspForm c2) (fun _ => 0) (fun _ => 0) (fun g hg => by simp [H g hg])]
  have e0 : IsHeckeEigenOrZero sq (sS S) A.inv (0 : Fam ka K (k + 1) → R) :=
    ⟨0, ⟨le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ⟨1, le_rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ _ => ⟨0, by simp⟩⟩,
      fun V hV => ⟨rfl, by simpa [Sat.inv] using (e2 V hV).2.1, by simp⟩⟩
  obtain ⟨M, cM, eM⟩ : IsHeckeEigenOrZero sq (sS S) A.inv Ψ := by
    refine Finset.sum_induction _ _ (fun a b p q => by simpa using isHeckeEigenOrZero_smul_add g1 fr hpi 1 p q) e0 fun i _ => ?_
    simp only [b]
    split_ifs with a
    · simpa using isHeckeEigenOrZero_smul_add g1 fr hpi (la (ρ (f i))) ⟨N, (pr i).2.1, fun V hV => ⟨(e2 V hV).1, by
        simpa [Sat.inv, a V hV] using ((pr i).2.2.2 V (e2 V hV).1).2.1⟩⟩ e0
    · simpa using e0
  have d0 : IsCuspFormWithoutCentralCharacter N Ψ := ⟨c2.1, cM.2.1, fun g x hg hx => by simp only [hΨ, fun i => (pr i).2.1.2.2.1 g x hg hx], cM.2.2.2.2⟩
  have zΨ : ∀ g, IsAdelicFamily g → Ψ (z * g) = Ψ g := fun g hg => by simp only [hΨ, fun i => ((pr i).2.2.1 g hg).2]
  obtain ⟨h, N₂, e, hh, ⟨he, au, pe⟩, nz⟩ := ir ka K R gen K0 om ψ k fr sq S A φ Ψ hsq E1 ⟨M, cM, n0, eM⟩
  have ec : (fun g => φ (g * h) * Ψ g) = Ψ * fun g => φ (g * h) := funext fun g => mul_comm _ _
  rw [ec] at au nz pe
  have s0 := fun f => isHeckeEigenOrZero_of_mem_translateSpan (S := S) (f := f) g0 g1 fr hpi (fun V => val_mem_sS_iff_mem.2) ⟨_, c1, e1⟩
  have me : (fun g => φ (g * h)) ∈ TranslateSpan S φ := Submodule.subset_span ⟨_, hh, rfl⟩
  obtain ⟨L, cL, eL⟩ := s0 _ me
  obtain ⟨n, y, n0, hy, iv⟩ := exists_finite_average_kn_invariant g0 fr (isC0_of_isFiniteOrderCuspForm cL) (fun V hV => (eL V (mt val_mem_sS_iff_mem.1 hV)).1) c2.1
  have mF := Submodule.sum_mem _ (t := Finset.univ) fun i _ => translate_mem_translateSpan₂ me (hy i).1
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ i, fun g => φ (g * y i * h) := ⟨_, rfl⟩
  replace mF : F ∈ TranslateSpan S φ := hF ▸ mF
  replace hF : ∀ g, F g = ∑ i, φ (g * y i * h) := fun g => by simp [hF]
  obtain ⟨_, cF, eF⟩ := s0 _ mF
  have c0 : IsCuspFormWithoutCentralCharacter N F := ⟨c2.1, cF.2.1, fun g x hg hx => by rw [hF, hF]; exact iv g x hg hx, cF.2.2.2.2⟩
  have ah := ad_of_onS hh
  have k0 := (key F c0 (fun g hg => by
    rw [hF, hF]
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [mul_assoc] using z1 _ (adelic_mul (adelic_mul hg (ad_of_onS (hy i).1)) ah)) fun V hV => (eF V hV).2).trans (l0 F mF)
  have a1 := isLeftRightInvariantOfLevel_mul (isC0_au_top d0) (isC0_au_top c0)
  have k1 := sum_itg_eq_zero_of_periodPairingVanishes g0 fs lv fr d0 ⟨_, a1, k0⟩ (au_top_add_level a1 au.1)
  have a2 : IsLeftRightInvariantOfLevel ⊤ (N + N₂) _ := add_comm N N₂ ▸ au_top_add_level au d0.1
  have s1 : ∀ d, DegreeClassIntegral (N + N₂) d (Ψ * F) = n * DegreeClassIntegral (N + N₂) d (Ψ * fun g => φ (g * h)) := fun d => by
    rw [mul_comm Ψ F, degreeClassIntegral_linear_combination fs fr (cuspForm_level_add d0 au.1) (fun i g => φ (g * y i * h)) (fun _ => 1) fun g _ => by simp [hF],
      Finset.sum_congr rfl fun i _ => congrArg _ (itg_eq_of_right_translate_Kx g0 fr fs m0 d0 a2 (fun V => ((hy i).2 V).1)
        (fun g hg => by rw [Pi.mul_apply, Pi.mul_apply, d0.2.2.1 g _ hg (hy i).2, mul_comm]) d)]
    simp
  simp only [s1, ← Finset.mul_sum] at k1
  have k2 := sum_itg_eq_zero_of_periodPairingVanishes g0 fs lv fr d0 ⟨_, a2, (mul_eq_zero_iff_left (Nat.cast_ne_zero.2 n0)).1 k1⟩ au
  have p1 := sum_range_mul_of_periodic₂ (fun d => DegreeClassIntegral N₂ d (Ψ * fun g => φ (g * h))) e pe E
  have p2 := sum_range_mul_of_periodic₂ (fun d => DegreeClassIntegral N₂ d (Ψ * fun g => φ (g * h))) E (itg_add_deg_of_central_invariant g0 fs fr m0 d0 au az cz dz fun g hg =>
    congrArg₂ (· * ·) (zΨ g hg) (by simpa only [mul_assoc] using z1 _ (adelic_mul hg ah))) e
  rw [mul_comm e, p1, k2, mul_zero] at p2
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) nz p2

theorem traceUniqueness_lemma_two_implication : FunctionFieldLFunctionRoots.WeilDifferentialExists → CuspFormHypothesesConjunction → U2 := by
  rintro wd ⟨m0, -, lv, -, g0, g1, -, -, -, -, fs, -, -, -, -, -, -, -, cl, -, ot, -, -, ir, -⟩ ka K _ _ _ _ l _ sq r hF - hsq S φ φ' A E1 E2
  cases r with
  | zero =>
    obtain ⟨-, -, ⟨x, -, nx⟩, -⟩ := E1
    refine ⟨Finsupp.single 1 (φ' x / φ x), fun h _ V _ => Subsingleton.elim _ _, fun g _ => ?_⟩
    rw [Finsupp.sum_single_index (by simp), mul_one, Subsingleton.elim g x, div_mul_cancel₀ _ nx]
  | succ k =>
    obtain ⟨gen, K0, om, hW⟩ := wd ka K hF
    have : NeZero (Monoid.exponent (Multiplicative ka)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨χ, h⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative ka) (LadicAlgebraicClosure₂ l) (a := .ofAdd 1) (by simp)
    have fr : IsGlobalCharacterFrame ka K (LadicAlgebraicClosure₂ l) gen K0 om (AddChar.toMonoidHomEquiv.symm ((Units.coeHom _).comp χ)) :=
      ⟨‹_›, hF, inferInstance, inferInstance, hW, fun e => h (Units.ext (DFunLike.congr_fun e 1))⟩
    obtain ⟨F, a, b⟩ := eigenform_mem_span_of_same_satake ir cl ot lv m0 g0 g1 fs fr hsq E1 E2
    obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination (LadicAlgebraicClosure₂ l) (v := fun h g => φ (g * h)) (s := {h | IsSupportedOnPlaces₂ S h})).1
      (Submodule.span_mono (by rintro _ ⟨h, p, q⟩; exact ⟨h, p, q.symm⟩) a)
    exact ⟨c, fun h p => hc p, fun g hg => by simp [b g hg, Finsupp.linearCombination_apply, Finsupp.sum]⟩
end PadicSections.G.PurityGeneralLinear
