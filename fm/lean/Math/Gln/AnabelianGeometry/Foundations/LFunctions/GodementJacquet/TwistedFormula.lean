import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.SplitPlaces
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} (F : AdditiveCharacterFrame ka K Om)
abbrev K0F : B.HDiv ka K := F.D - (2 * F.m) • FunctionFieldLFunctionRoots.fD F.S
abbrev IsTwistedFormulaFrame : Prop := HeckeEigenvalueFrame F.gen (K0F F) F.om F.ψ F.pi
def dF (a b : Fin k) : B.HDiv ka K := -((F.m : ℤ) • FunctionFieldLFunctionRoots.fD F.S) + Finsupp.single F.v (dI a b)
def TwistedFormulaMatrix (k : ℕ) : AdelicMatrixFamily ka K (k + 1) := fun V => if V ∈ F.S then -1 else if V = F.v then bt (F.pi V) k else 0
def frameMatrixFamily (k : ℕ) : Fam ka K (k + 1) := fun V => if V = F.v then bG (F.pi V) k else pD F.pi _ F.D V
def kF (k : ℕ) : Om := ∏ V ∈ F.T, ps F.om F.ψ V (TwistedFormulaMatrix F k V).trace
def aD (k : ℕ) : B.HDiv ka K := (k + 1) • F.D + Finsupp.single F.v (k + 2 : ℤ)
def frameDegreeExponent (k : ℕ) : ℤ := (k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg
variable {F}
def TwistedFormulaLocalSubgroup (E : IsTwistedFormulaFrame F) (k : ℕ) (V : P ka K) : Subgroup (GL (Fin k) K) := if V ∈ F.S then LocalCongruenceSubgroup₂ V k F.m else if V = F.v then IwahoriSubgroup₇ (E.un V) k else Kx k V
def cT (E : IsTwistedFormulaFrame F) (G : Fam ka K k → Om) (y : Fam ka K k) : Om := if IsAdelicFamily y ∧ ∀ V ∈ F.T, y V ∈ TwistedFormulaLocalSubgroup E k V then G (oneOnPlaces F.T y) else 0
def IsRightInvariantOffPlaces (T : Finset (P ka K)) (G : Fam ka K k → Om) : Prop := ∀ y h, IsAdelicFamily y → (∀ V, h V ∈ Kx k V) → (∀ V ∈ T, h V = 1) → G (y * h) = G y
theorem SS_const_mul (T : Finset (P ka K)) (J : Subgroup (Fam ka K k)) (Λ : ℤ → Om) (H : Fam ka K k → Om) (c : Om) : RestrictedCosetSum T J Λ (fun y => c * H y) = c * RestrictedCosetSum T J Λ H := by
  rw [RestrictedCosetSum, RestrictedCosetSum, ← Sm_const_mul]; congr 1; funext y; split_ifs <;> ring
theorem not_T {V} : V ∉ F.T ↔ V ≠ F.v ∧ V ∉ F.S := by simp [AdditiveCharacterFrame.T]
theorem twistedFormulaLocalSubgroup_eq_Kx_of_not_mem (E : IsTwistedFormulaFrame F) {V} (h : V ∉ F.T) : TwistedFormulaLocalSubgroup E k V = Kx k V := by simp [TwistedFormulaLocalSubgroup, not_T.1 h]
theorem twistedFormulaLocalSubgroup_le_Kx (E : IsTwistedFormulaFrame F) (V) : TwistedFormulaLocalSubgroup E k V ≤ Kx k V := by
  unfold TwistedFormulaLocalSubgroup; split_ifs
  exacts [E.cg_le (by omega), fun _ h => mem_Kg_of_iwahori (E.un V) h, le_rfl]
theorem ri_cT_of_ki (E : IsTwistedFormulaFrame F) {G : Fam ka K k → Om} (h : IsRightInvariantOffPlaces F.T G) : IsRightInvariantUnder₆ (Subgroup.pi Set.univ (TwistedFormulaLocalSubgroup E k)) (cT E G) := fun y u hu => by
  have a : ∀ V, u V ∈ Kx k V := fun V => twistedFormulaLocalSubgroup_le_Kx E V (hu V trivial)
  refine if_ctx_congr (and_congr (ad_mul_iff (ad_of_forall_mem_Kx a)) (forall₂_congr fun V _ => mul_mem_cancel_right (hu V trivial))) (fun b => ?_) fun _ => rfl
  rw [← h (oneOnPlaces F.T y) (oneOnPlaces F.T u) (isAdelicFamily_oneOnPlaces _ b.1) (fun V => by unfold oneOnPlaces; split_ifs; exacts [one_mem _, a V]) fun V a => if_pos a]
  congr 1; funext V; simp only [oneOnPlaces, Pi.mul_apply]; split_ifs <;> simp
theorem isFrameShiftElement_bF : IsFrameShiftElement F (frameMatrixFamily F k) := ⟨fun _ a => if_neg a, by simp [frameMatrixFamily, bG, bv]⟩
theorem isAdelicFamily_bF : IsAdelicFamily (frameMatrixFamily F k) := ((Set.finite_singleton F.v).union (isAdelicFamily_pD (pi := F.pi) (k := k + 1) F.D)).subset fun V hV => by
  by_cases a : V = F.v
  · exact .inl a
  · exact .inr (by simpa [frameMatrixFamily, a] using hV)
theorem wl_of_ok (ok : F.IsAdmissibleAdditiveCharacterFrame) : IsSplitPlaceCharacterData (K0F F) F.om F.ψ F.pi F.S F.m F.ch :=
  ⟨ok.2.2.1, ok.2.2.2.1, fun z a => by simp [fD_apply, a, ok.2.2.2.2.2.2.1 z a], ok.2.2.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.2.2⟩
theorem valuation_det_bF (ok : F.IsAdmissibleAdditiveCharacterFrame) (V : P ka K) : V.1.valuation (frameMatrixFamily F k V).val.det = V.1.valuation (F.pi V) ^ aD F k V := by
  unfold frameMatrixFamily aD
  split_ifs with a
  · subst a; simp [valuation_det_bG, ok.2.2.2.2.2.1]
  · simp [pD, det_pw_eq_zpow_sum, a]
theorem bF_eq_one_of_ne {V} (a : V ≠ F.v) (h : F.D V = 0) : frameMatrixFamily F k V = 1 := by rw [frameMatrixFamily, if_neg a, pD, h]; exact uniformizerDiagonal_zero₂
theorem dg_bF_eq_aF (E : IsTwistedFormulaFrame F) (ok : F.IsAdmissibleAdditiveCharacterFrame) : dg (frameMatrixFamily F k) = frameDegreeExponent F k := by
  rw [E.dg_eq_deg_of_valuation_det isAdelicFamily_bF _ (valuation_det_bF ok), aD, deg_add, deg_single, ← natCast_zsmul, deg_smul, frameDegreeExponent]; norm_cast
theorem heckeCharacter_frameMatrixFamily (ok : F.IsAdmissibleAdditiveCharacterFrame) {n ch} (hk : IsFiniteOrderHeckeCharacter (Om := Om) F.S F.pi n ch) : CharacterOfDet ch (frameMatrixFamily F k) = ch (FunctionFieldLFunctionRoots.piE F.pi (aD F k)) := by
  have n : ∀ z ∈ F.S, z ≠ F.v := fun z a => ne_of_mem_of_not_mem a ok.2.2.2.2.1
  exact w_div hk isAdelicFamily_bF (fun z a => bF_eq_one_of_ne (n z a) (ok.2.2.2.2.2.2.1 z a)) _ (fun z a => by simp [aD, ok.2.2.2.2.2.2.1 z a, n z a]) (valuation_det_bF ok)
theorem hasLatticeTypeAtPlace_of_dat (E : IsTwistedFormulaFrame F) {R A η} {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) : HasLatticeTypeAtPlace F.om F.ψ F.pi F.v dI (bt (F.pi F.v) k) (IwahoriSubgroup₇ (E.un F.v) _) φ :=
  ⟨forall_dv_sub_one_iff_mem_IwG _, fun c a g _ => by rw [trace_sub_one_mul_bt]; exact h.2.2.1 g c a⟩
theorem types (E : IsTwistedFormulaFrame F) (ok : F.IsAdmissibleAdditiveCharacterFrame) {ch} (W : IsSplitPlaceCharacterData (K0F F) F.om F.ψ F.pi F.S F.m ch) {R A} {φ : Fam ka K (k + 1) → Om} (h : IsEigenformOrZero F.sq R A φ)
    (h' : HasLatticeTypeAtPlace F.om F.ψ F.pi F.v dI (bt (F.pi F.v) k) (IwahoriSubgroup₇ (E.un F.v) _) φ) (hR : ∀ z ∈ F.S, z ∉ R) {V} (hV : V ∈ F.T) :
    HasLatticeTypeAtPlace F.om F.ψ F.pi V (fun a b => dF F a b V) (TwistedFormulaMatrix F k V) (TwistedFormulaLocalSubgroup E _ V) (tw ch φ) ∧ LocalTestMatrixCondition F.pi V (fun a b => dF F a b V) (fun a b => (K0F F - dF F b a) V) (TwistedFormulaMatrix F k V) (frameMatrixFamily F k V) := by
  have vS := ok.2.2.2.2.1
  by_cases a : V ∈ F.S
  · have n := ne_of_mem_of_not_mem a vS
    have e : ∀ a b : Fin (k + 1), dF F a b V = -F.m := fun _ _ => by simp [dF, fD_apply, a, n]
    have e' : K0F F V - -F.m = -F.m := by rw [W.2.2.1 V a]; ring
    simp only [Finsupp.sub_apply (K0F F), e, e', TwistedFormulaMatrix, TwistedFormulaLocalSubgroup, if_pos a, bF_eq_one_of_ne n (ok.2.2.2.2.2.2.1 V a)]
    exact ⟨E.tl_twist_at_place_of_mem W h a (hR V a), tr_S _ _⟩
  · obtain rfl : V = F.v := by simpa [AdditiveCharacterFrame.T, a] using hV
    have e : ∀ a b : Fin (k + 1), dF F a b F.v = dI a b := fun _ _ => by simp [dF, fD_apply, a]
    simp only [Finsupp.sub_apply (K0F F), e, HeckeRootBoundMain.k0 a ok.2.2.2.2.2.1, zero_sub, TwistedFormulaMatrix, TwistedFormulaLocalSubgroup, if_neg a, frameMatrixFamily, if_true]
    exact ⟨h'.tw W.2.2.2.1 a fun _ h => mem_Kg_of_iwahori (E.un _) h, tr_v _⟩
theorem JN_le_pi_JF (E : IsTwistedFormulaFrame F) {N : B.HDiv ka K} (hN : 0 ≤ N) (h : ∀ V ∈ F.T, (F.m + 1 : ℤ) ≤ N V) : AdelicCongruenceSubgroup k N ≤ Subgroup.pi Set.univ (TwistedFormulaLocalSubgroup E k) := fun u hu V _ => by
  have a := (E.jn hN).1 hu V
  change u V ∈ TwistedFormulaLocalSubgroup E k V
  unfold TwistedFormulaLocalSubgroup; split_ifs with b c
  · have := h V (by simp [AdditiveCharacterFrame.T, b])
    exact (E.mem_cg (by omega)).2 (HeckeRootBoundMain.cong_mono (E.hp V) (by omega) a)
  · have := h V (by simp [AdditiveCharacterFrame.T, c])
    exact fun i j => uniformizerPowDvd_mono (E.un V) ((E.cong_iff.1 a).2 i j) (by split_ifs <;> omega)
  · exact a.1
theorem lev (T : Finset (P ka K)) (M : ℕ) : ∃ N : B.HDiv ka K, 0 ≤ N ∧ (∀ V ∈ T, N V = M) ∧ ∀ V ∉ T, N V = 0 :=
  ⟨(M : ℤ) • FunctionFieldLFunctionRoots.fD T, fun V => by simp only [Finsupp.smul_apply, fD_apply]; split_ifs <;> simp, fun V a => by simp [fD_apply, a], fun V a => by simp [fD_apply, a]⟩

theorem frm (E : IsTwistedFormulaFrame F) (ok : F.IsAdmissibleAdditiveCharacterFrame) (hι : Nonempty (Om ≃+* ℂ)) (k : ℕ) : ∃ c₀ : Om, c₀ ≠ 0 ∧ ∀ ch, IsSplitPlaceCharacterData (K0F F) F.om F.ψ F.pi F.S F.m ch → ∀ (I : Type) [Fintype I] (T₁ : Finset (P ka K))
    (u : I → AdelicMatrixFamily ka K (k + 1)) (b₁ g : Fam ka K (k + 1)) (φ : I → Fam ka K (k + 1) → Om) (A : Sat ka K Om), (∀ V ∈ T₁, V ∉ F.T ∧ F.D V = 0) → (∀ i, ∀ V ∉ T₁, u i V = 0) → (∀ V ∉ T₁, b₁ V = 1) → IsAdelicFamily g →
    (∀ i, IsEigenformOrZero F.sq (insert F.v T₁) A (φ i) ∧ HasLatticeTypeAtPlace F.om F.ψ F.pi F.v dI (bt (F.pi F.v) k) (IwahoriSubgroup₇ (E.un F.v) _) (φ i)) → ∀ G G' : Fam ka K (k + 1) → Om,
    (∀ y, IsAdelicFamily y → ∑ i, (∏ V ∈ T₁, LocalLatticeCosetCharacter F.om F.ψ F.pi V 0 0 (u i V) (y V).val) * tw ch (φ i) (g * y) = G y) →
    (∀ y, IsAdelicFamily y → ∑ i, (∏ V ∈ T₁, LocalLatticeCosetCharacter F.om F.ψ F.pi V (-u i V) 0 0 (b₁ V * y V)⁻¹.val) * tw ch (φ i) (g * (frameMatrixFamily F k * b₁) * y) = G' y) → IsRightInvariantOffPlaces F.T G → IsRightInvariantOffPlaces F.T G' → ∀ e : ℤ,
    RestrictedCosetSum (F.T ∪ T₁) (Subgroup.pi Set.univ (TwistedFormulaLocalSubgroup E _)) (fun d => EulerProductCoefficient (F.T ∪ T₁) (lA F.sq k (A.mul (chS F.pi ch))) (e - d)) (cT E G) = c₀ * (Nat.card ka : Om) ^ ((k + 1) * e) *
      RestrictedCosetSum (F.T ∪ T₁) (Subgroup.pi Set.univ (TwistedFormulaLocalSubgroup E _)) (fun d => EulerProductCoefficient (F.T ∪ T₁) (lA F.sq k (A.mul (chS F.pi ch)).inv) (frameDegreeExponent F k + dg b₁ + d - e)) (cT E G') := by
  obtain ⟨c₀, c0, mn⟩ := E.main F.v hι (dF F (k := k + 1))
  have k0 : kF F k ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => ps_ne _ _
  refine ⟨c₀ / kF F k, div_ne_zero c0 k0, fun ch W I _ T₁ u b₁ g φ A h1 hu hb ag hφ G G' hG hG' r r' e => ?_⟩
  have dj : Disjoint F.T T₁ := Finset.disjoint_right.2 fun V a => (h1 V a).1
  have n1 : ∀ V ∈ F.T, V ∉ T₁ := fun V a => Finset.disjoint_left.1 dj a
  let y₀ : AdelicMatrixFamily ka K (k + 1) := fun V => if V ∈ F.T then 1 else 0
  have y0 : ∀ V ∉ F.T, y₀ V = 0 := fun V a => if_neg a
  have y1 : ∀ V ∈ F.T, y₀ V = 1 := fun V a => if_pos a
  have u0 : ∀ V ∉ F.T, TwistedFormulaMatrix F k V = 0 := fun V a => by simp [TwistedFormulaMatrix, not_T.1 a]
  have d0 : ∀ V ∉ F.T, ∀ a b : Fin (k + 1), dF F a b V = 0 := fun V a _ _ => by simp [dF, fD_apply, not_T.1 a]
  have hU : ∀ i, ∀ V ∉ F.T ∪ T₁, (TwistedFormulaMatrix F k + u i) V = 0 := fun i V a => by
    rw [Finset.notMem_union] at a; simp [u0 V a.1, hu i V a.2]
  have y0' : ∀ V ∉ F.T ∪ T₁, y₀ V = 0 := fun V a => y0 V (Finset.notMem_union.1 a).1
  have hR : ∀ z ∈ F.S, z ∉ insert F.v T₁ := fun z a => by
    simp [ne_of_mem_of_not_mem a ok.2.2.2.2.1, n1 z (by simp [AdditiveCharacterFrame.T, a])]
  obtain ⟨M, hM⟩ := mn I (F.T ∪ T₁) y₀ (fun i => TwistedFormulaMatrix F k + u i) y0' hU fun V a => d0 V (Finset.notMem_union.1 a).1
  have ft := fun i => E.isHeckeEigenfunctionOutside_twist ok.2.2.2.2.2.2.2.1 W.2.2.2.1 (hφ i).1 (T := F.T ∪ T₁) (fun V a => by simp [AdditiveCharacterFrame.T, a]) (fun V a => by
    simp only [AdditiveCharacterFrame.T, Finset.mem_union, Finset.mem_insert] at a ⊢; tauto)
  choose M1 hM1 using fun i => (ft i).1
  obtain ⟨M2, hM2⟩ := Finset.exists_le (Finset.univ.image M1)
  obtain ⟨N, hN, N1, -⟩ := lev (F.T ∪ T₁) (M + M2 + F.m + 1)
  have a1 : IsAdelicFamily b₁ := ad_of T₁ fun V a => by rw [hb V a]; exact one_mem _
  have ty := fun i V (a : V ∈ F.T) => types E ok W (hφ i).1 (hφ i).2 hR a
  have e1 : ZetaIntegrandSum F.om F.ψ F.pi (F.T ∪ T₁) (fun _ => y₀) (dF F) (fun i => TwistedFormulaMatrix F k + u i) 1 (fun i => tw ch (φ i)) 1 1 g = fun y => kF F k * cT E G y := funext fun y => by
    rw [zetaIntegrandSum_split dj hU 1 1 (b := 1) (ad_of_forall_mem_Kx fun _ => one_mem _) ag (TwistedFormulaLocalSubgroup E _) (fun V => ps F.om F.ψ V (TwistedFormulaMatrix F k V).trace) fun i V a y g b => by
      simpa [y1 V a, hu i V (n1 V a)] using (ty i V a).1.l y g b, cT, mul_ite, mul_zero]
    refine if_ctx_congr Iff.rfl (fun a => ?_) fun _ => rfl
    rw [← hG _ (isAdelicFamily_oneOnPlaces _ a.1), mul_one]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.one_apply, one_mul]
    refine congrArg (· * _) (Finset.prod_congr rfl fun V b => ?_)
    have := (h1 V b).1
    simp [y0 V this, u0 V this, d0 V this, oneOnPlaces, this]; rfl
  have kk : ∀ i, bi F.om F.ψ y₀ (TwistedFormulaMatrix F k + u i) * ∏ V ∈ F.T, ps F.om F.ψ V (-(TwistedFormulaMatrix F k V).trace) = 1 := fun i => by
    rw [bi_comm, bi_prod y0, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun V a => by simp [← ps_add, y1 V a, hu i V (n1 V a), ps_zero]
  have e2 : ZetaIntegrandSum F.om F.ψ F.pi (F.T ∪ T₁) (-fun i => TwistedFormulaMatrix F k + u i) (fun a b => K0F F - dF F b a) (fun _ => y₀) (fun i => c₀ * bi F.om F.ψ y₀ (TwistedFormulaMatrix F k + u i))
      (fun i => tw ch (φ i)) (-1) (frameMatrixFamily F k * b₁) g = fun y => c₀ * cT E G' y := funext fun y => by
    rw [zetaIntegrandSum_split dj (fun _ => y0') _ (-1) (adelic_mul isAdelicFamily_bF a1) ag (TwistedFormulaLocalSubgroup E _) (fun V => ps F.om F.ψ V (-(TwistedFormulaMatrix F k V).trace)) fun i V a y g b => by
      simpa only [y1 V a, hu i V (n1 V a), hb V (n1 V a), Pi.neg_apply, Pi.add_apply, add_zero, Pi.mul_apply, mul_one, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one]
        using (ty i V a).1.r (ty i V a).2 y g b, cT, mul_ite, mul_zero]
    refine if_ctx_congr Iff.rfl (fun a => ?_) fun _ => rfl
    rw [← hG' _ (isAdelicFamily_oneOnPlaces _ a.1), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_comm (∏ V ∈ F.T, _), mul_assoc c₀, kk, mul_one, mul_assoc c₀]
    refine congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun V b => ?_) rfl)
    have := (h1 V b).1
    simp only [y0 V this, u0 V this, d0 V this, oneOnPlaces, this, Finsupp.sub_apply (K0F F), HeckeRootBoundMain.k0 (not_T.1 this).2 (h1 V b).2, bF_eq_one_of_ne (not_T.1 this).1 (h1 V b).2,
      Pi.neg_apply, Pi.add_apply, zero_add, Pi.mul_apply, one_mul, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one, sub_zero, if_false]
    rfl
  have := hM N hN (fun V a => by rw [N1 V a]; omega) (fun i => tw ch (φ i)) _ _ (fun i => hM1 i N hN fun V a => by
      have := hM2 _ (Finset.mem_image_of_mem M1 (Finset.mem_univ i)); rw [N1 V a]; omega) (fun i => (ft i).2.1) (fun i => (ft i).2.2)
    (fun i => E.hc W (hφ i).1 hR) (TwistedFormulaLocalSubgroup E _) (fun V a => twistedFormulaLocalSubgroup_eq_Kx_of_not_mem E (Finset.notMem_union.1 a).1) (twistedFormulaLocalSubgroup_le_Kx E)
    (JN_le_pi_JF E hN fun V a => by rw [N1 V (Finset.mem_union_left _ a)]; omega) (frameMatrixFamily F k * b₁) g (fun V a => by
      rw [Finset.notMem_union, not_T] at a
      simp [frameMatrixFamily, hb V a.2, a.1.1, pD, fD_apply, a.1.2]) ag
    (e1 ▸ fun y h a => by simp only [ri_cT_of_ki E r y h a]) (e2 ▸ fun y h a => by simp only [ri_cT_of_ki E r' y h a]) e
  rw [e1, e2, SS_const_mul, SS_const_mul, E.dg_mul_of_isAdelicFamily isAdelicFamily_bF a1, dg_bF_eq_aF E ok] at this
  refine mul_left_cancel₀ k0 (this.trans ?_)
  field_simp
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
