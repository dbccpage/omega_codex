import Gln.AnabelianGeometry.Foundations.LFunctions.LocalGammaFactor.PowerSeriesSums
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem cosetSum_localTraceKernel_eq_relIndex_mul {x : P ka K} {χ : AddChar K Om} (f : Lo.Fr x.1 (pi x) χ) {n N : ℕ} (h : n ≤ N) {W : GL (Fin k) K → Om} (r : IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ x k n) W) (β : ℤ) :
    CosetSum₅ (LocalCongruenceSubgroup₂ x k N) (fun c => LocalTraceKernel x (pi x) χ n β c * W c) = (LocalCongruenceSubgroup₂ x k N).relIndex (Kx k x) * NormalisedKernelSum x (pi x) χ n β W := by
  have := E.fr.2.2.1
  have lk := E.cg_le (V := x) (k := k) (n := n) (by omega)
  rw [(cosetSum_subgroup_eq_relIndex_mul E.kf.2.2.1 (E.localCongruenceSubgroup_antitone h) (fun a => E.relIndex_localCongruenceSubgroup_ne_zero x N (Subgroup.relIndex_eq_zero_of_le_right lk a)) (E.fi_localTraceKernel_mul f le_rfl r)).2,
    ← Subgroup.relIndex_mul_relIndex _ _ _ (E.localCongruenceSubgroup_antitone h) lk, NormalisedKernelSum, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (E.relIndex_localCongruenceSubgroup_ne_zero x n))]
theorem splitFunctionalEquation_mulSingle {x : P ka K} {χ χ' : AddChar K Om} (f' : Lo.Fr x.1 (pi x) χ') (eχ : ∀ a, χ' a = ψ (om (Pi.single x a))) {n N m : ℕ} (hN : n ≤ N) {S T : Finset (P ka K)} (x2 : x ∉ T) (xS : x ∉ S)
    {ch} (hk : IsFiniteOrderHeckeCharacter S pi m ch) {φ : Fam ka K k → Om} (iφ : HasCongruenceLevelAt x n φ) {β : ℤ} {δ : Om} (hδ : ∀ g, IsAdelicFamily g → NormalisedKernelSum x (pi x) χ n β (fun c => φ (g * Pi.mulSingle x c)) = δ * φ g)
    {ζ} (zK : ζ ∈ Kx k x) (hζ : ∀ W : GL (Fin k) K → Om, IsRightInvariantUnder₆ (LocalCongruenceSubgroup₂ x k n) W → NormalisedKernelSum x (pi x) χ' n β W = NormalisedKernelSum x (pi x) χ n β fun c => W (ζ * c)) {U y₀ y₂ : AdelicMatrixFamily ka K k}
    {D : Fin k → Fin k → B.HDiv ka K} (y0 : ∀ V ∉ insert x T, y₀ V = 0) (y2 : ∀ V ∉ T, y₂ V = 0) (y1 : y₀ x = 1) (y3 : ∀ V ∈ T, y₂ V = y₀ V) (ux : U x = 0) (dx : ∀ a b, D a b x = n)
    {b g q : Fam ka K k} (ab : IsAdelicFamily b) (ag : IsAdelicFamily g) (aq : IsAdelicFamily q) (bx : b x = 1) (q1 : q x = 1) (c₀ : Om) :
    CosetSum₅ (LocalCongruenceSubgroup₂ x k N) (fun c => if x.1.valuation c.val.det = x.1.valuation (pi x) ^ β then
      ZetaIntegrandSum om ψ pi (insert x T) (fun _ : Unit => U) D (fun _ => y₀) (fun _ => c₀) (fun _ => tw ch φ) (-1) b g (q * Pi.mulSingle x c) else 0) = (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) : Om) ^ β * δ *
      ZetaIntegrandSum om ψ pi T (fun _ : Unit => U) D (fun _ => y₂) (fun _ => c₀ * (LocalCongruenceSubgroup₂ x k N).relIndex (Kx k x)) (fun _ => tw ch φ) (-1) b (g * Pi.mulSingle x ζ) q := by
  have a2 := adelic_mul ag (adelic_mul ab aq)
  have e1 : g * Pi.mulSingle x ζ * (b * q) = g * (b * q) * Pi.mulSingle x ζ := funext fun V => by
    by_cases t : V = x
    · subst t; simp [bx, q1]
    · simp [t]
  have e2 := hδ _ (adelic_mul a2 (ad_single x ζ))
  simp only [mul_assoc (g * (b * q)), ← Pi.mulSingle_mul] at e2
  have e3 := E.cosetSum_localTraceKernel_eq_relIndex_mul f' hN (E.ri_of_hasCongruenceLevelAt iφ a2) β
  rw [hζ _ (E.ri_of_hasCongruenceLevelAt iφ a2), e2] at e3
  have e4 : ∀ u : GL (Fin k) K, LatticeCosetTestFunction om ψ pi (insert x T) U D y₀ (vl (-1) (b * (q * Pi.mulSingle x u))) =
      (if MatrixEntriesDivisibleByPow x.1 (pi x) u⁻¹.val (-n) then χ' u⁻¹.val.trace else 0) * LatticeCosetTestFunction om ψ pi T U D y₂ (vl (-1) (b * q)) := fun u => by
    rw [pt_prod y0, pt_prod y2, Finset.prod_insert x2]
    congr 1
    · simp [LocalLatticeCosetCharacter, MatrixEntriesDivisibleByPow, vl, bx, q1, y1, ux, dx, eχ, ps]
    · exact Finset.prod_congr rfl fun V a => by simp [vl, y3 V a, ne_of_mem_of_not_mem a x2]
  simp only [ZetaIntegrandSum, aq, if_true, Fintype.sum_unique, ad_mul_iff (ad_single _ _), e4, e1, tw]
  rw [w_mul a2 (ad_single _ _), w_K hk (single_K zK) fun V a => Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem a xS) _]
  refine Eq.trans ?_ ((congrArg (c₀ * LatticeCosetTestFunction om ψ pi T U D y₂ (vl (-1) (b * q)) * CharacterOfDet ch (g * (b * q)) *
    (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) : Om) ^ β * ·) e3).trans (by ring))
  rw [← Sm_const_mul]
  refine congrArg (CosetSum₅ _) (funext fun u => ?_)
  by_cases t : x.1.valuation u.val.det = x.1.valuation (pi x) ^ β
  · rw [if_pos t, ← mul_assoc b, ← mul_assoc g, w_mul a2 (ad_single _ _), w_single hk xS t, LocalTraceKernel, LocalKernelSupport, and_iff_left t]
    ring
  · rw [if_neg t, LocalTraceKernel, if_neg fun a => t a.2, zero_mul, mul_zero]
set_option maxHeartbeats 400000 in
theorem functional_equation_split_local_factor (hι : Nonempty (Om ≃+* ℂ)) {sq : Om} (hs : sq ^ 2 = Nat.card ka) {S T₀ T₁ R : Finset (P ka K)} {m : ℕ} (ST : S ⊆ T₀) (dj : Disjoint T₀ T₁) (hR : R ⊆ T₀ ∪ T₁) (SR : ∀ z ∈ S, z ∉ R)
    {φ : Fam ka K (k + 1) → Om} {A : Sat ka K Om} (hφ : Eig sq (pl R) φ A) {D₀ : Fin (k + 1) → Fin (k + 1) → B.HDiv ka K} {U : AdelicMatrixFamily ka K (k + 1)} {b : Fam ka K (k + 1)}
    {J : P ka K → Subgroup (GL (Fin (k + 1)) K)} (d0 : ∀ V ∉ T₀, ∀ a b, D₀ a b V = 0) (u0 : ∀ V ∉ T₀, U V = 0) (hb : ∀ V ∉ T₀ ∪ T₁, b V = pD pi _ K0 V) (ab : IsAdelicFamily b)
    (hJ : ∀ V, J V ≤ Kx _ V) (hJ' : ∀ V c, Cong V (m + 1) c → c ∈ J V) (ty : ∀ ch, IsSplitPlaceCharacterData K0 om ψ pi S m ch → ∀ V ∈ T₀,
      HasLatticeTypeAtPlace om ψ pi V (fun a b => D₀ a b V) (U V) (J V) (tw ch φ) ∧ LocalTestMatrixCondition pi V (fun a b => D₀ a b V) (fun a b => (K0 - D₀ b a) V) (U V) (b V))
    {ch₁ ch₂} (W₁ : IsSplitPlaceCharacterData K0 om ψ pi S m ch₁) (W₂ : IsSplitPlaceCharacterData K0 om ψ pi S m ch₂) {x T₂} (xT : x ∉ T₂) (eT : T₁ = insert x T₂) (bx : b x = 1) (kx : K0 x = 0)
    (h12 : ∀ x ∈ T₂, ch₂ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = ch₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1))) {χ : AddChar K Om} (f : Lo.Fr x.1 (pi x) χ) {δ : ℤ → Om} {i : ℤ} (hi : ∀ β, i < β → δ β = 0)
    (hδ : ∀ β n, 1 ≤ n → HasCongruenceLevelAt x n φ → ∀ g, IsAdelicFamily g → NormalisedKernelSum x (pi x) χ n β (fun c => φ (g * Pi.mulSingle x c)) = δ β * φ g) :
    ∃ (a : ℤ) (Γ : PowerSeries Om), ∀ ch, ch = ch₁ ∨ ch = ch₂ → ∃ w, ∀ e : ℤ, sq ^ (k * e) * zc (PowerSeries.mk (PartialLSeriesCoeff (T₀ ∪ T₁) (A.mul (chS pi ch)))) e =
      w * (sq ^ 2) ^ ((k + 1) * e) * zc (PowerSeries.rescale (sq ^ k) (PowerSeries.mk (PartialLSeriesCoeff (T₀ ∪ T₁) (A.mul (chS pi ch)).inv)) * PowerSeries.expand _ (E.deg_ne x)
        (PowerSeries.mk fun n => (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) : Om) ^ (i - n) * δ (i - n)) * Γ) (a - e) := by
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
  have x1 : x ∈ T₁ := by simp [eT]
  have x0 : x ∉ T₀ := fun a => n0 x a x1
  have x2 : x ∉ T₀ ∪ T₂ := by simp [x0, xT]
  have eU : T₀ ∪ T₁ = insert x (T₀ ∪ T₂) := by rw [eT, Finset.union_insert]
  have sb : T₀ ∪ T₂ ⊆ T₀ ∪ T₁ := eU ▸ Finset.subset_insert _ _
  have x3 := Finset.mem_union_right T₀ x1
  let y₂ : AdelicMatrixFamily ka K (k + 1) := fun V => if V ∈ T₀ ∪ T₂ then 1 else 0
  have y2 : ∀ V ∉ T₀ ∪ T₂, y₂ V = 0 := fun V a => if_neg a
  have y3 : ∀ V ∈ T₀ ∪ T₂, y₂ V = 1 := fun V a => if_pos a
  obtain ⟨M8, h8⟩ := E.exists_level_ri_hh (T₀ ∪ T₂) (-fun _ : Unit => U) (fun a b => K0 - (D₀ b a - L)) (U := fun _ => y₂) fun _ => y2
  obtain ⟨M9, h9, -⟩ := E.pt_inv (T₀ ∪ T₂) (-U) (fun a b => K0 - (D₀ b a - L)) y2
  obtain ⟨-, χ', f', eχ⟩ := E.loc x
  simp only [kx, zpow_zero, div_one] at eχ
  obtain ⟨ζ, zK, zc', hζ⟩ := E.normalisedKernelSum_change_of_character (k := k + 1) f f' (n₁ + 1)
  have iφ : HasCongruenceLevelAt x (n₁ + 1) φ := E.hasCongruenceLevelAt_of_isFiniteOrderCuspForm cf (by have := hn₁ ⟨x, x1⟩; dsimp only at this; omega)
  have agz := adelic_mul ag (ad_single x ζ)
  obtain ⟨N, hN, N1, N0⟩ := lev (T₀ ∪ T₁) (M1 + M2 + M3 + M4 + M5 + M8 + n₁ + m + 1)
  have c1 := h4 N hN fun V a => by rw [N1 V a]; omega
  have c2 := h5 N hN fun V a => by rw [N1 V a]; omega
  replace h2 := h2 N hN fun V a => by rw [N1 V a]; omega
  replace h3 := h3 N hN fun V a => by rw [N1 V a]; omega
  let H' := fun ch => ZetaIntegrandSum om ψ pi (T₀ ∪ T₁) (-fun _ : Unit => U) (fun a b => K0 - (D₀ b a - L)) (fun _ => y₀) (fun _ => c₀ * bi om ψ y₀ U) (fun _ => tw ch φ) (-1) b g
  replace h8 := h8 N hN fun V a => by rw [N1 V (sb a)]; omega
  let H₀ := fun ch => ZetaIntegrandSum om ψ pi (T₀ ∪ T₂) (-fun _ : Unit => U) (fun a b => K0 - (D₀ b a - L)) (fun _ => y₂) (fun _ => c₀ * bi om ψ y₀ U * (LocalCongruenceSubgroup₂ x _ (N x)).relIndex (Kx (k + 1) x))
    (fun _ => tw ch φ) (-1) b (g * Pi.mulSingle x ζ)
  let H'' := fun ch (y : Fam ka K (k + 1)) => if y x ∈ LocalCongruenceSubgroup₂ x _ (N x) then H₀ ch y else 0
  have b0 : ∀ (y : Fam ka K (k + 1)) (M : ℕ), ∀ V ∈ T₀ ∪ T₁, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) (b * y) V) (-M) → M ≤ M6 + M9 → MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-(M6 + M9 + M7 : ℕ)) := fun y M V hV a c => by
    have := a.mul (h7 V hV)
    simp only [vl, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one, Pi.mul_apply, _root_.mul_inv_rev, ← Units.val_mul, inv_mul_cancel_right] at this ⊢
    exact this.mono (E.un V) (by omega)
  have b1 := fun ch y (a : H' ch y ≠ 0) V hV => b0 y _ V hV (h6 (vl (-1) (b * y)) (fun z => a (by simp [H', ZetaIntegrandSum, z])) V hV) (by omega)
  have b3 : ∀ ch y, H'' ch y ≠ 0 → y x ∈ LocalCongruenceSubgroup₂ x _ (N x) := fun ch y a => by_contra fun c => a (if_neg c)
  have b2 : ∀ ch y, H'' ch y ≠ 0 → ∀ V ∈ T₀ ∪ T₁, MatrixEntriesDivisibleByPow V.1 (pi V) (vl (-1) y V) (-(M6 + M9 + M7 : ℕ)) := fun ch y a V hV => by
    rcases Finset.mem_insert.1 (eU ▸ hV) with rfl | c
    · exact (mdK (zpow_mem (E.cg_le (hN _) (b3 ch y a)) _)).mono (E.un _) (by omega)
    · exact b0 y _ V hV (h9 (vl (-1) (b * y)) (fun z => a (by simp [H'', H₀, ZetaIntegrandSum, z])) V c) (by omega)
  have b4 : ∀ ch, IsCuspFormWithoutCentralCharacter N (tw ch φ) → IsRightInvariantUnder₆ (AdelicCongruenceSubgroup _ N) (H'' ch) := fun ch c y u hu =>
    if_congr (mul_mem_cancel_right ((E.JN_eq_pi_localCongruenceSubgroup hN).le hu x trivial)) (h8 _ _ _ _ _ (fun _ => c) ab agz y u hu) rfl
  obtain ⟨j, γ, hγ⟩ := E.SS_eq_sum_range_of_vanishing_below hN (b4 _ c1) _ (b2 ch₁)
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
  have agb := adelic_mul agz ab
  have sp : ∀ ch, IsSplitPlaceCharacterData K0 om ψ pi S m ch → ∀ y, H₀ ch y = _ := fun ch W y =>
    zetaIntegrandSum_split (dj.mono_right (eT ▸ Finset.subset_insert _ _)) (fun _ => y2) _ (-1) ab agz J (fun V => ps om ψ V (-(U V).trace)) (fun _ V a y g b => by
      have := (ty ch W V a).1.r (ty ch W V a).2 y g b
      simpa only [y3 V (Finset.mem_union_left _ a), L0 V (n0 V a), Finsupp.sub_apply, sub_zero, Pi.neg_apply, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one] using this) y
  refine ⟨dg b + j + i * x.deg, PowerSeries.mk γ, fun ch hch => ⟨CharacterOfDet ch (g * Pi.mulSingle x ζ * b) / CharacterOfDet ch₁ (g * Pi.mulSingle x ζ * b) /
    ((∏ V ∈ T₀ ∪ T₁, ps om ψ V (U V).trace) * tw ch φ g * (AdelicCongruenceSubgroup _ N).relIndex (Subgroup.pi Set.univ J')), fun e => ?_⟩⟩
  obtain ⟨W, c, ag1⟩ : IsSplitPlaceCharacterData K0 om ψ pi S m ch ∧ IsCuspFormWithoutCentralCharacter N (tw ch φ) ∧ ∀ x ∈ T₂, ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = ch₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) := by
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
  have xS : x ∉ S := mt (@ST x) x0
  have sx := E.semilocal_zeta_sum_insert_place hN N0 x3 (h3 _ _ _ _ _ (fun _ => c) ab ag) (b4 _ c) _ (b1 ch) (b2 ch) (b3 ch) (j := i)
    (δ := fun β => (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) : Om) ^ β * δ β) (fun β a => by rw [hi β a, mul_zero]) (fun q aq q1 β => ?_)
    (PowerSeries.rescale (sq ^ k) (PowerSeries.mk (PartialLSeriesCoeff (T₀ ∪ T₁) (A.mul (chS pi ch)).inv))) (dg b - e)
  swap
  · have := E.splitFunctionalEquation_mulSingle f' eχ (N := M1 + M2 + M3 + M4 + M5 + M8 + n₁ + m + 1) (by omega) x2 xS W.2.2.2.1 iφ (hδ β _ (by omega) iφ) zK (hζ β) (U := -U) (D := fun a b => K0 - (D₀ b a - L))
      (fun V a => y0 V (eU ▸ a)) y2 (y1 x x3) (fun V a => (y3 V a).trans (y1 V (sb a)).symm) (by simp [u0 x x0]) (by simp [kx, d0 x x0, L1 x x1]) ab ag aq bx q1 (c₀ * bi om ψ y₀ U)
    rw [← N1 x x3, ← eU] at this
    exact this.trans (congrArg _ (if_pos (q1 ▸ one_mem _)).symm)
  rw [← E.JN_eq_pi_localCongruenceSubgroup hN, eL, show (fun d => EulerProductCoefficient (T₀ ∪ T₁) (lA sq k (A.mul (chS pi ch)).inv) (dg b + d - e)) = _ from funext fun d => by
      rw [la_lA_eq_pow_mul_zc, _root_.zpow_mul, zpow_natCast, ← zc_rescale_eq_pow_mul, show dg b + d - e = d + (dg b - e) by ring], sx,
    SS_congr_of_eq_on_integral _ _ (H' := fun y => CharacterOfDet ch (g * Pi.mulSingle x ζ * b) / CharacterOfDet ch₁ (g * Pi.mulSingle x ζ * b) * H'' ch₁ y) fun y a => by
      simp only [H'', sp ch W y, sp ch₁ W₁ y]
      split_ifs with s t
      · have := E.w_agree W.2.2.2.1 W₁.2.2.2.1 ag1 (h := oneOnPlaces T₀ y) (fun z i => if_pos (ST i)) fun V i => by
          unfold oneOnPlaces; split_ifs with i'
          · exact one_mem _
          by_cases o : V = x
          · exact o ▸ E.cg_le (hN x) s
          · exact a V (by simp [eT, i, i', o])
        simp only [Fintype.sum_unique, tw, w_mul agb (isAdelicFamily_oneOnPlaces _ t.1), this]
        field_simp
      · simp
      · simp,
    SS_const_mul, hγ _ (-(dg b - e + i * x.deg)) fun d a => intCoeff_of_neg₂ _ (by omega), la_lA_eq_pow_mul_zc, sub_zero, ← hs] at key
  have w2 : tw ch φ g ≠ 0 := mul_ne_zero (w_ne ag) g0
  rw [intCoeff_mul, show dg b + j + i * x.deg - e + 1 = j - -(dg b - e + i * x.deg) + 1 by ring, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (mul_ne_zero κ0 w2) i1),
    ← mul_assoc, key]
  refine (mul_left_comm _ _ _).trans ((mul_assoc _ _ _).trans (congrArg _ (congrArg _ (Finset.sum_congr rfl fun n _ => ?_)))).symm
  rw [PowerSeries.coeff_mk]; congr 2; ring
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
