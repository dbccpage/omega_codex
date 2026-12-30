import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.PowerIdentity
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
theorem intCoeff_mul (R Γ : PowerSeries Om) (i : ℤ) : zc (R * Γ) i = ∑ n ∈ Finset.range (i + 1).toNat, zc R (i - n) * PowerSeries.coeff n Γ := by
  by_cases h : 0 ≤ i
  · lift i to ℕ using h
    rw [zc_natCast_eq_coeff, mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show ((i : ℤ) + 1).toNat = i.succ by omega]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), zc_natCast_eq_coeff, mul_comm]
  · rw [intCoeff_of_neg₂ _ (by omega), show (i + 1).toNat = 0 by omega, Finset.sum_range_zero]
theorem zc_rescale_eq_pow_mul (c : Om) (R : PowerSeries Om) (i : ℤ) : zc (PowerSeries.rescale c R) i = c ^ i * zc R i := by
  by_cases h : 0 ≤ i
  · lift i to ℕ using h
    rw [zc_natCast_eq_coeff, zc_natCast_eq_coeff, PowerSeries.coeff_rescale, zpow_natCast]
  · rw [intCoeff_of_neg₂ _ (by omega), intCoeff_of_neg₂ _ (by omega), mul_zero]
theorem SS_congr_of_eq_on_integral {T : Finset (P ka K)} (J : Subgroup (Fam ka K k)) (Λ : ℤ → Om) {H H' : Fam ka K k → Om} (h : ∀ y, (∀ V ∉ T, y V ∈ Kx k V) → H y = H' y) : RestrictedCosetSum T J Λ H = RestrictedCosetSum T J Λ H' :=
  congrArg (CosetSum₅ J) (funext fun y => if_ctx_congr Iff.rfl (fun a => by rw [h y a]) fun _ => rfl)
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem degree_nonneg_of_forall_integral {y : Fam ka K k} (a : IsAdelicFamily y) (h : ∀ V : P ka K, Lo.Int V.1 (y V)) : 0 ≤ dg y := by
  obtain ⟨D, e, hD⟩ := (E.isDeg_iff_dg_eq a).2 rfl
  rw [← e]
  refine Finset.sum_nonneg fun V _ => mul_nonneg ?_ (by positivity)
  obtain ⟨n, b⟩ := E.int_len (h V)
  rw [valuation_zpow_injective₃ (E.hp V).1 ((hD V _ (E.hp V)).symm.trans (b.2.trans (zpow_natCast _ _).symm))]; positivity
theorem w_agree {S T₁ : Finset (P ka K)} {n ch ch'} (hk : IsFiniteOrderHeckeCharacter (Om := Om) S pi n ch) (hk' : IsFiniteOrderHeckeCharacter S pi n ch')
    (e : ∀ x ∈ T₁, ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = ch' (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1))) {h : Fam ka K k} (h1 : ∀ z ∈ S, h z = 1) (h2 : ∀ V ∉ T₁, h V ∈ Kx k V) :
    CharacterOfDet ch h = CharacterOfDet ch' h := by
  have a := ad_of T₁ h2
  obtain ⟨D, -, hD⟩ := (E.isDeg_iff_dg_eq a).2 rfl
  have z : ∀ V, h V ∈ Kx k V → D V = 0 := fun V b => valuation_zpow_injective₃ (E.hp V).1 (by rw [← hD V _ (E.hp V), valuation_det_eq_one_of_mem_Kx b, zpow_zero])
  have z' : ∀ V ∈ S, D V = 0 := fun V b => z V (h1 V b ▸ one_mem _)
  rw [w_div hk a h1 D z' fun V => hD V _ (E.hp V), w_div hk' a h1 D z' fun V => hD V _ (E.hp V), ← Finsupp.sum_single D]
  refine congrArg _ (Finset.sum_induction _ (fun D => ch (FunctionFieldLFunctionRoots.piE pi D) = ch' (FunctionFieldLFunctionRoots.piE pi D)) (fun _ _ a b => by simp only [piE_add, map_mul, a, b]) (by simp [piE_zero]) fun V b => ?_)
  rw [piE_single, map_zpow, map_zpow, e V (by_contra fun c => Finsupp.mem_support_iff.1 b (z V (h2 V c)))]
theorem SS_eq_sum_range_of_vanishing_below {T : Finset (P ka K)} {N : B.HDiv ka K} (hN : 0 ≤ N) {H : Fam ka K k → Om} (hH : IsRightInvariantUnder₆ (AdelicCongruenceSubgroup k N) H) (M : ℕ) (h : ∀ y, H y ≠ 0 → ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-M)) :
    ∃ (j : ℤ) (γ : ℕ → Om), ∀ (Λ : ℤ → Om) (d₀ : ℤ), (∀ d < d₀, Λ d = 0) → RestrictedCosetSum T (AdelicCongruenceSubgroup k N) Λ H = ∑ n ∈ Finset.range (j - d₀ + 1).toNat, Λ (j - n) * γ n := by
  obtain ⟨A, -, A1, A0⟩ := lev T M
  have bd : ∀ y, (∀ V ∉ T, y V ∈ Kx k V) → H y ≠ 0 → ∀ V : P ka K, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-A V) := fun y a b V => by
    by_cases c : V ∈ T
    · rw [A1 V c]; exact h y b V c
    · rw [A0 V c]; exact mdK (zpow_mem (a V c) _)
  let j := dg (pD pi k A)
  let F : ℕ → Fam ka K k → Om := fun n y => if (∀ V ∉ T, y V ∈ Kx k V) ∧ dg y = j - n then H y else 0
  have fi : ∀ n, IsRightInvariantFiniteSupport (AdelicCongruenceSubgroup k N) (F n) := fun n => E.fin_bd (E.JN_le_pi_Kx hN) (E.relIndex_JN_pi_Kx_ne_zero hN) (-1) (j - n) A (fun g u hu => by
      have : ∀ V, u V ∈ Kx k V := fun V => E.JN_le_pi_Kx hN hu V trivial
      simp only [F, degree_mul_of_mem_Kx g this, hH g u hu, Pi.mul_apply, mul_mem_cancel_right (this _)]) fun y a => by
    have b : _ ∧ _ := by_contra fun b => a (if_neg b)
    exact ⟨ad_of T b.1, b.2, bd y b.1 (by simpa only [F, if_pos b] using a)⟩
  refine ⟨j, fun n => CosetSum₅ (AdelicCongruenceSubgroup k N) (F n), fun Λ d₀ hΛ => ?_⟩
  simp only [← Sm_const_mul]
  rw [← (Sm_finset_sum _ (f := fun (n : ℕ) y => Λ (j - n) * F n y) fun n => (fi n).mono (fun g u hu => by simp only [(fi n).1 g u hu]) fun _ => right_ne_zero_of_mul).2]
  refine congrArg (CosetSum₅ _) (funext fun y => ?_)
  by_cases a : ∀ V ∉ T, y V ∈ Kx k V
  swap
  · simp only [F, a, false_and, if_false, mul_zero, Finset.sum_const_zero]
  by_cases b : H y = 0
  · simp [F, b]
  have ay := ad_of T a
  have c := E.degree_nonneg_of_forall_integral (adelic_mul (isAdelicFamily_pD (pi := pi) A) (ad_inv ay)) fun V => md_neg_iff_int_scalar_mul.1 (by simpa only [vl, Pi.inv_apply, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one] using bd y a b V)
  rw [E.dg_mul_of_isAdelicFamily (isAdelicFamily_pD A) (ad_inv ay), E.family_degree_inv ay] at c
  have e : j - ((j - dg y).toNat : ℤ) = dg y := by omega
  rw [if_pos a, Finset.sum_eq_single (j - dg y).toNat]
  · simp only [F, e]; rw [if_pos ⟨a, trivial⟩]
  · intro n _ hn
    simp only [F]; rw [if_neg fun b => hn (by omega), mul_zero]
  · intro hn
    rw [hΛ _ (by simp only [Finset.mem_range] at hn; omega), zero_mul]

theorem comp (hι : Nonempty (Om ≃+* ℂ)) {sq : Om} (hs : sq ^ 2 = Nat.card ka) {S T₀ T₁ R : Finset (P ka K)} {m : ℕ} (ST : S ⊆ T₀) (dj : Disjoint T₀ T₁) (hR : R ⊆ T₀ ∪ T₁) (SR : ∀ z ∈ S, z ∉ R)
    {φ : Fam ka K (k + 1) → Om} {A : Sat ka K Om} (hφ : Eig sq (pl R) φ A) {D₀ : Fin (k + 1) → Fin (k + 1) → B.HDiv ka K} {U : AdelicMatrixFamily ka K (k + 1)} {b : Fam ka K (k + 1)}
    {J : P ka K → Subgroup (GL (Fin (k + 1)) K)} (d0 : ∀ V ∉ T₀, ∀ a b, D₀ a b V = 0) (u0 : ∀ V ∉ T₀, U V = 0) (hb : ∀ V ∉ T₀ ∪ T₁, b V = pD pi _ K0 V) (ab : IsAdelicFamily b)
    (hJ : ∀ V, J V ≤ Kx _ V) (hJ' : ∀ V c, Cong V (m + 1) c → c ∈ J V) (ty : ∀ ch, IsSplitPlaceCharacterData K0 om ψ pi S m ch → ∀ V ∈ T₀,
      HasLatticeTypeAtPlace om ψ pi V (fun a b => D₀ a b V) (U V) (J V) (tw ch φ) ∧ LocalTestMatrixCondition pi V (fun a b => D₀ a b V) (fun a b => (K0 - D₀ b a) V) (U V) (b V))
    {ch₁ ch₂} (W₁ : IsSplitPlaceCharacterData K0 om ψ pi S m ch₁) (W₂ : IsSplitPlaceCharacterData K0 om ψ pi S m ch₂) (h12 : ∀ x ∈ T₁, ch₂ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = ch₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1))) :
    ∃ (a : ℤ) (Γ : PowerSeries Om), ∀ ch, ch = ch₁ ∨ ch = ch₂ → ∀ e, zc (PowerSeries.mk (PartialLSeriesCoeff (T₀ ∪ T₁) (A.mul (chS pi ch)))) e =
      CharacterOfDet ch b * zc (PowerSeries.rescale (sq ^ 2)⁻¹ (PowerSeries.mk (PartialLSeriesCoeff (T₀ ∪ T₁) (A.mul (chS pi ch)).inv)) * Γ) (a - e) := by
  have := E.fr.2.2.1
  have s0 := E.sq_ne hs
  have fo : IsEigenformOrZero sq R A φ := .inr hφ
  obtain ⟨N₀, cf, ⟨g, ag, g0⟩, -⟩ := hφ
  obtain ⟨n₁, hn₁⟩ := Finite.exists_le fun V : T₁ => (N₀ V).natAbs
  obtain ⟨L, -, L1, L0⟩ := lev T₁ (n₁ + 1)
  have n0 : ∀ V ∈ T₀, V ∉ T₁ := fun V a => Finset.disjoint_left.1 dj a
  obtain ⟨z, -⟩ := W₁.1
  obtain ⟨c₀, -, mn⟩ := E.main z hι fun a b => D₀ a b - L
  let y₀ : AdelicMatrixFamily ka K (k + 1) := fun V => if V ∈ T₀ ∪ T₁ then 1 else 0
  have y0 : ∀ V ∉ T₀ ∪ T₁, y₀ V = 0 := fun V a => if_neg a
  have y1 : ∀ V ∈ T₀ ∪ T₁, y₀ V = 1 := fun V a => if_pos a
  have u1 : ∀ V ∉ T₀ ∪ T₁, U V = 0 := fun V a => u0 V (Finset.notMem_union.1 a).1
  obtain ⟨M1, h1⟩ := mn Unit (T₀ ∪ T₁) y₀ (fun _ => U) y0 (fun _ => u1) fun V a _ _ => by
    rw [Finset.notMem_union] at a; simp [d0 V a.1, L0 V a.2]
  obtain ⟨M2, h2⟩ := E.exists_level_ri_hh (T₀ ∪ T₁) (fun _ : Unit => y₀) (fun a b => D₀ a b - L) (U := fun _ => U) fun _ => u1
  obtain ⟨M3, h3⟩ := E.exists_level_ri_hh (T₀ ∪ T₁) (-fun _ : Unit => U) (fun a b => K0 - (D₀ b a - L)) (U := fun _ => y₀) fun _ => y0
  have ft := fun ch (W : IsSplitPlaceCharacterData K0 om ψ pi S m ch) => E.isHeckeEigenfunctionOutside_twist hs W.2.2.2.1 fo (ST.trans Finset.subset_union_left) hR
  obtain ⟨M4, h4⟩ := (ft _ W₁).1
  obtain ⟨M5, h5⟩ := (ft _ W₂).1
  obtain ⟨M6, h6, -⟩ := E.pt_inv (T₀ ∪ T₁) (-U) (fun a b => K0 - (D₀ b a - L)) y0
  obtain ⟨M7, h7⟩ := E.bound (T₀ ∪ T₁) fun V => (b V).val
  obtain ⟨N, hN, N1, N0⟩ := lev (T₀ ∪ T₁) (M1 + M2 + M3 + M4 + M5 + n₁ + m + 1)
  have c1 := h4 N hN fun V a => by rw [N1 V a]; omega
  have c2 := h5 N hN fun V a => by rw [N1 V a]; omega
  replace h2 := h2 N hN fun V a => by rw [N1 V a]; omega
  replace h3 := h3 N hN fun V a => by rw [N1 V a]; omega
  let H' := fun ch => ZetaIntegrandSum om ψ pi (T₀ ∪ T₁) (-fun _ : Unit => U) (fun a b => K0 - (D₀ b a - L)) (fun _ => y₀) (fun _ => c₀ * bi om ψ y₀ U) (fun _ => tw ch φ) (-1) b g
  obtain ⟨j, γ, hγ⟩ := E.SS_eq_sum_range_of_vanishing_below (T := T₀ ∪ T₁) hN (H := H' ch₁) (h3 _ _ _ _ _ (fun _ => c1) ab ag) (M6 + M7) fun y a V hV => by
    have := (h6 (vl (-1) (b * y)) (fun z => a (by simp [H', ZetaIntegrandSum, z])) V hV).mul (h7 V hV)
    simp only [vl, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one, Pi.mul_apply, _root_.mul_inv_rev, ← Units.val_mul, inv_mul_cancel_right] at this ⊢
    exact this.mono (E.un V) (by omega)
  let J' : P ka K → Subgroup (GL (Fin (k + 1)) K) := fun V => if V ∈ T₀ then J V else if V ∈ T₁ then LocalCongruenceSubgroup₂ V _ (n₁ + 1 : ℕ) else Kx _ V
  have j0 : ∀ V ∉ T₀ ∪ T₁, J' V = Kx _ V := fun V a => by simp only [J', Finset.notMem_union.1 a, if_false]
  have j1 : ∀ V, J' V ≤ Kx _ V := fun V => by
    simp only [J']; split_ifs
    exacts [hJ V, E.cg_le (by omega), le_rfl]
  have j2 : AdelicCongruenceSubgroup _ N ≤ Subgroup.pi Set.univ J' := fun u hu V _ => by
    have a := (E.jn hN).1 hu V
    change u V ∈ J' V
    simp only [J']; split_ifs with b c
    · exact hJ' V _ (HeckeRootBoundMain.cong_mono (E.hp V) (by rw [N1 V (by simp [b])]; omega) a)
    · exact (E.mem_cg (by omega)).2 (HeckeRootBoundMain.cong_mono (E.hp V) (by rw [N1 V (by simp [c])]; omega) a)
    · exact a.1
  have i0 : (AdelicCongruenceSubgroup _ N).relIndex (Subgroup.pi Set.univ J') ≠ 0 := fun a =>
    E.relIndex_JN_pi_Kx_ne_zero hN (Subgroup.relIndex_eq_zero_of_le_right (K := Subgroup.pi Set.univ J') (fun _ a V _ => j1 V (a V trivial)) a)
  have i1 : ((AdelicCongruenceSubgroup _ N).relIndex (Subgroup.pi Set.univ J') : Om) ≠ 0 := Nat.cast_ne_zero.2 i0
  have κ0 : ∏ V ∈ T₀ ∪ T₁, ps om ψ V (U V).trace ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => ps_ne _ _
  have agb := adelic_mul ag ab
  have sp : ∀ ch, IsSplitPlaceCharacterData K0 om ψ pi S m ch → ∀ y, H' ch y = _ := fun ch W y =>
    zetaIntegrandSum_split dj (fun _ => y0) _ (-1) ab ag J (fun V => ps om ψ V (-(U V).trace)) (fun _ V a y g b => by
      have := (ty ch W V a).1.r (ty ch W V a).2 y g b
      simpa only [y1 V (Finset.mem_union_left _ a), L0 V (n0 V a), Finsupp.sub_apply, sub_zero, Pi.neg_apply, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one] using this) y
  refine ⟨dg b + j, PowerSeries.mk fun n => sq ^ ((k + 2) * (dg b + j - n)) * γ n / ((∏ V ∈ T₀ ∪ T₁, ps om ψ V (U V).trace) * φ g *
    (AdelicCongruenceSubgroup _ N).relIndex (Subgroup.pi Set.univ J') * CharacterOfDet ch₁ (g * b)), fun ch hch e => ?_⟩
  obtain ⟨W, c, ag1⟩ : IsSplitPlaceCharacterData K0 om ψ pi S m ch ∧ IsCuspFormWithoutCentralCharacter N (tw ch φ) ∧ ∀ x ∈ T₁, ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = ch₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) := by
    rcases hch with rfl | rfl
    exacts [⟨W₁, c1, fun _ _ => rfl⟩, ⟨W₂, c2, h12⟩]
  have a1 : IsAdelicFamily (1 : Fam ka K (k + 1)) := ad_of_forall_mem_Kx fun _ => one_mem _
  have key := h1 N hN (fun V a => by rw [N1 V a]; omega) (fun _ => tw ch φ) _ _ (fun _ => c) (fun _ => (ft ch W).2.1) (fun _ => (ft ch W).2.2) (fun _ => E.hc W fo SR)
    (fun V => LocalCongruenceSubgroup₂ V _ (N V)) (fun V a => by rw [N0 V a, E.cg_zero]) (fun V => E.cg_le (hN V)) (E.JN_eq_pi_localCongruenceSubgroup hN).le b g hb ag
    (E.JN_eq_pi_localCongruenceSubgroup hN ▸ h2 _ _ _ _ _ (fun _ => c) a1 ag) (E.JN_eq_pi_localCongruenceSubgroup hN ▸ h3 _ _ _ _ _ (fun _ => c) ab ag) e
  have sl := zetaIntegrandSum_split (I := Unit) (Finset.disjoint_empty_right (T₀ ∪ T₁)) (y₀ := fun _ => y₀) (U := fun _ => U) (D := fun a b => D₀ a b - L) (fun _ => by simpa using u1) 1
    (f := fun _ => tw ch φ) 1 a1 ag J' (fun V => ps om ψ V (U V).trace) (pi := pi) fun _ V a y g b => by
      by_cases t : V ∈ T₀
      · simpa [J', t, y1 V a, L0 V (n0 V t)] using (ty ch W V t).1.l y g b
      have t1 : V ∈ T₁ := by simpa [t] using a
      have q : HasLatticeTypeAtPlace om ψ pi V (fun _ _ => -(n₁ + 1 : ℕ)) 0 (LocalCongruenceSubgroup₂ V _ (n₁ + 1 : ℕ)) φ := ⟨fun c => by simpa using E.cg_d (n := n₁ + 1) (by omega) c, fun c hc g b => by
        rw [mul_zero, trace_zero, ps_zero, mul_one]
        refine cf.2.2.1 g _ b fun X => ?_
        by_cases i : X = V
        · subst i
          have := hn₁ ⟨X, t1⟩
          simpa using HeckeRootBoundMain.cong_mono (E.hp X) (by dsimp only at this; omega) ((E.mem_cg (by omega)).1 hc)
        · simpa [i] using cong_one₂ _ _⟩
      simpa [J', t, t1, y1 V a, L1 V t1, d0 V t, u0 V t] using (q.tw W.2.2.2.1 (mt (@ST V) t) (E.cg_le (by omega))).l y g b
  rw [Finset.union_empty] at sl
  have eL : ∀ Λ, RestrictedCosetSum (T₀ ∪ T₁) (AdelicCongruenceSubgroup _ N) Λ (ZetaIntegrandSum om ψ pi (T₀ ∪ T₁) (fun _ : Unit => y₀) (fun a b => D₀ a b - L) (fun _ => U) 1 (fun _ => tw ch φ) 1 1 g) =
      Λ 0 * ((∏ V ∈ T₀ ∪ T₁, ps om ψ V (U V).trace) * tw ch φ g) * (AdelicCongruenceSubgroup _ N).relIndex (Subgroup.pi Set.univ J') := fun Λ => by
    rw [← Sm_indicator_eq_relIndex E.kf.2.2.1 j2 i0, ← Sm_const_mul]
    refine congrArg (CosetSum₅ _) (funext fun y => ?_)
    rw [sl]
    by_cases a : y ∈ Subgroup.pi Set.univ J'
    · have yK := fun V => j1 V (a V trivial)
      have := heckeKernel_tw W.2.2.2.1 fo (ST.trans Finset.subset_union_left) hR ag 1 (oneOnPlaces (T₀ ∪ T₁) y) a1 (fun V => by unfold oneOnPlaces; split_ifs; exacts [one_mem _, yK V]) fun V a => if_pos a
      simp only [one_mul, mul_one] at this
      rw [if_pos a, if_pos fun V _ => yK V, if_pos ⟨ad_of_forall_mem_Kx yK, fun V _ => a V trivial⟩, E.dg_eq_zero_of_forall_mem_Kx yK]
      simp [this]
    · rw [if_neg a, mul_zero]
      split_ifs with b c
      · refine (a fun V _ => ?_).elim
        by_cases t : V ∈ T₀ ∪ T₁
        exacts [c.2 V t, (j0 V t).ge (b V t)]
      · simp
      · rfl
  have w1 := w_ne (ch := ch₁) agb
  rw [← E.JN_eq_pi_localCongruenceSubgroup hN, eL, SS_congr_of_eq_on_integral _ _ (H' := fun y => CharacterOfDet ch (g * b) / CharacterOfDet ch₁ (g * b) * H' ch₁ y) fun y a => by
      refine (sp ch W y).trans ?_
      simp only [sp ch₁ W₁ y]
      split_ifs with t
      · have := E.w_agree W.2.2.2.1 W₁.2.2.2.1 ag1 (h := oneOnPlaces T₀ y) (fun z i => if_pos (ST i)) fun V i => by
          unfold oneOnPlaces; split_ifs with i'
          exacts [one_mem _, a V (by simp [i, i'])]
        simp only [Fintype.sum_unique, tw, w_mul agb (isAdelicFamily_oneOnPlaces _ t.1), this]
        field_simp
      · simp,
    SS_const_mul, hγ _ (e - dg b) fun d a => by rw [la_lA_eq_pow_mul_zc, intCoeff_of_neg₂ _ (by omega), mul_zero]] at key
  simp only [la_lA_eq_pow_mul_zc, sub_zero, tw, ← hs] at key
  rw [intCoeff_mul, show dg b + j - e + 1 = j - (e - dg b) + 1 by ring, Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum, w_mul ag ab] at key
  have w2 := w_ne (ch := ch) ag
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (zpow_ne_zero (k * e) s0) (mul_ne_zero κ0 (mul_ne_zero w2 g0))) i1) ?_
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun n _ => ?_))
  have q := pw1 (c₀ := 1) s0 k (dg b + j - n) e
  rw [zc_rescale_eq_pow_mul, PowerSeries.coeff_mk, show dg b + (j - n) - e = dg b + j - n - e by ring, show dg b + j - e - n = dg b + j - n - e by ring,
    mul_left_comm, ← mul_assoc (_ ^ _), ← mul_assoc (_ ^ _), ← one_mul ((sq ^ 2) ^ _), q]
  field_simp
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
