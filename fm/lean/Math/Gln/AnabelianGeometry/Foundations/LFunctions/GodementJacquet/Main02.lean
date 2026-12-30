import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.PowerIdentity
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
open GodementJacquetCoefficient WhittakerUnfolding B2 ConverseTheoremTwists HeckeRootBoundMain

theorem godementJacquetCoefficient_of : CuspFormHypothesesConjunction → LocalAlgebraFacts → GodementJacquetCoefficient := by
  intro kf kl ka K Om _ _ _ _ F k ok hι
  have E : GodementJacquetCoefficient.IsTwistedFormulaFrame F := ⟨kf, kl, ok.1, ok.2.1⟩
  have hs := ok.2.2.2.2.2.2.2.1
  have s0 := E.sq_ne hs
  obtain ⟨c₀, c0, H⟩ := frm E ok hι k
  refine ⟨c₀ * F.sq ^ ((k + 2) * frameDegreeExponent F k), mul_ne_zero c0 (zpow_ne_zero _ s0), ?_⟩
  intro ch F' ε ok'
  have W : IsSplitPlaceCharacterData (K0F F) F.om F.ψ F.pi F.S F.m ch := wl_of_ok ok'
  have hk := W.2.2.2.1
  have hε : ε = c₀ * F.sq ^ ((k + 2) * frameDegreeExponent F k) * CharacterOfDet ch (frameMatrixFamily F k) := by rw [heckeCharacter_frameMatrixFamily ok hk]; rfl
  have ST : F.S ⊆ F.T := Finset.subset_insert _ _
  have vT : F.v ∈ F.T := Finset.mem_insert_self _ _
  clear_value ε
  refine ⟨fun A η φ h0 (hd : Dat F {F.v} A η φ) => ?_, fun x (hx : x ∉ F.T) (h0 : F.D x = 0) A η B B' (hA : CaseA F x k A η) hB hB' c hc φ (hφ : IsLowerResidueVectorForm F x A η φ) e => ?_⟩
  · obtain ⟨η0, g, ag, g0⟩ := dat_ne hd h0
    have r := heckeKernel_tw (T := F.T) hk hd.2.1 ST (by simpa using vT) ag
    have r' := heckeKernel_tw (T := F.T) hk hd.2.1 ST (by simpa using vT) (adelic_mul ag (isAdelicFamily_bF (F := F)))
    have key : ∀ e, zc (PowerSeries.mk (PartialLSeriesCoeff F.T (A.mul (chS F.pi ch)))) e =
        ε * η * ((F.sq ^ 2)⁻¹ ^ (frameDegreeExponent F k - e) * zc (PowerSeries.mk (PartialLSeriesCoeff F.T (A.mul (chS F.pi ch)).inv)) (frameDegreeExponent F k - e)) := fun e => by
      have := H ch W Unit ∅ 0 1 g (fun _ => φ) A (by simp) (by simp) (by simp) ag (fun _ => ⟨hd.2.1, hasLatticeTypeAtPlace_of_dat E hd⟩) _ _ (by simp) (by simp) r r' e
      rw [Finset.union_empty, ss0 E r, ss0 E r', E.family_degree_one, la_lA_eq_pow_mul_zc, la_lA_eq_pow_mul_zc, ← hs] at this
      simp only [mul_one, sub_zero, add_zero, GodementJacquetCoefficient.tw, w_mul ag isAdelicFamily_bF, hd.2.2.2 _ g isFrameShiftElement_bF] at this
      refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (k * e) s0) (mul_ne_zero (w_ne (ch := ch) ag) g0)) ?_
      rw [hε]
      linear_combination this + (CharacterOfDet ch g * CharacterOfDet ch (frameMatrixFamily F k) * η * φ g * zc (PowerSeries.mk (PartialLSeriesCoeff F.T (A.mul (chS F.pi ch)).inv)) (frameDegreeExponent F k - e)) * pw1 (c₀ := c₀) s0 k (frameDegreeExponent F k) e
    have ε0 : ε ≠ 0 := hε ▸ mul_ne_zero (mul_ne_zero c0 (zpow_ne_zero _ s0)) (w_ne isAdelicFamily_bF)
    obtain ⟨B, hB⟩ := E.exists_isL_of_zc_eq_zero (frameDegreeExponent F k) fun e a => by rw [key, intCoeff_of_neg₂ _ (by omega)]; simp
    obtain ⟨B', hB'⟩ := E.exists_isL_of_zc_eq_zero (T := F.T) (A := (A.mul (chS F.pi ch)).inv) (frameDegreeExponent F k) fun e a => by
      have := key (frameDegreeExponent F k - e)
      rw [intCoeff_of_neg₂ _ (by omega), sub_sub_cancel] at this
      simpa [ε0, η0, s0, zpow_ne_zero] using this
    simp only [E.zc_LS_eq_Lc_of_isL hB, E.zc_LS_eq_Lc_of_isL hB'] at key
    refine ⟨B, B', hB, hB', ⟨0, InverseRootPolynomial 1 B, fun T => by simp [Lp_eval]⟩, fun T hT => ?_⟩
    simp only [chS, Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_one, mul_one, Multiset.card_singleton, pow_one]
    rw [Lv_functionalEquation_of_eulerPolynomialCoeff key hT, mul_assoc ε]; rfl
  have E' : HeckeRootBoundMain.IsHeckeRootBoundFrame F := ⟨power_identity_of_local_facts kf kl, ok.1, ok.2.1, hs⟩
  obtain ⟨xv, xS⟩ := not_T.1 hx
  obtain ⟨-, ψ', hF, -⟩ := E.loc x
  have := hF.1
  have := Fintype.ofFinite (Lo.κ x.1)
  obtain rfl : c = ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single x 1)) := Multiset.mem_singleton.1 hc
  let C := EigenformDataSubmodule E' k {F.v, x} A η
  have hC : Tr x C := eigenformDataSubmodule_translate E' (by simp) xv h0
  have m1 : φ ∈ ResidueVectorFormsWithValuesIn x C := ⟨(forall_ym_lc_iff_lYm φ).1 hφ.1, hφ.2⟩
  have m2 : (fun g ξ => φ g (-ξ)) ∈ ResidueVectorFormsWithValuesIn x C := ⟨⟨fun g => by simpa using m1.1.1 g, fun g h y => by simp only [m1.1.2, mulVec_neg]⟩, fun y => hφ.2 _⟩
  have m3 : ∀ n, ResidueFormHeckeOperator F x n (fun g ξ => φ g (-ξ)) ∈ ResidueVectorFormsWithValuesIn x C := fun n => by
    rw [Rm_eq_dY_heckeSumOnFamilies F n m2.1]
    exact dY_mem_YM_of_mem_YP_dC (HQ_mem_YP (biinvariant_length _ n) (fin_len kl.2.1 hF n) (tr_dC_of_tr hC) (dY_mem_YP_dC_of_mem_YM m2))
  have p1 : Cv.FT F x 1 φ ∈ RowEquivariantSubmodule x C := fourierTransform_mem_rowEquivariantSubmodule (C := C) hA m1 1
  have p2 : ∀ n, Cv.ResidueVectorHeckeSum F x n (Cv.FT F x 1 φ) ∈ RowEquivariantSubmodule x C := fun n => HQ_mem_YP (biinvariant_length _ n) (fin_len kl.2.1 hF n) hC p1
  have d0 := E.deg_ne x
  have f1 := Lc_fin B e _ d0
  have f2 := Lc_fin B' (frameDegreeExponent F k + x.deg - e) _ d0
  simp only [sub_right_comm _ e] at f2
  refine finsum_smul_eq_of_last_basis_vector (f1.subset fun n a => left_ne_zero_of_mul a) (f2.subset fun n a z => a (by
    change ε * η * EulerPolynomialCoeff B' (frameDegreeExponent F k + _ - _ - e) / _ * _ * _ * _ = 0
    simp [z])) (fun n => (p2 n).1) (fun n => (jj E' hC (m3 n)).1.1) fun g => ?_
  change ∑ᶠ n : ℕ, EulerPolynomialCoeff B _ * (_ / F.sq ^ _) ^ n * Cv.ResidueVectorHeckeSum F x n (Cv.FT F x 1 φ) g _ = ∑ᶠ n : ℕ, ε * η * EulerPolynomialCoeff B' (frameDegreeExponent F k + x.deg - n * x.deg - e) / F.sq ^ (2 * (frameDegreeExponent F k + x.deg - n * x.deg - e)) * _ * F.sq ^ _ * (_ * F.sq ^ _)⁻¹ ^ n * ResidueVectorTransform F x (ResidueFormHeckeOperator F x n _) g _
  by_cases ag : IsAdelicFamily g
  swap
  · have a := fun n => ((p2 n).2 (Pi.single (Fin.last k) 1)).1 g ag
    have b := fun n => ((jj E' hC (m3 n)).1.2 (Pi.single (Fin.last k) 1)).1 g ag
    dsimp only at a b
    simp [a, b]
  simp only [residueVectorTransform_single_last E (m3 _).1]
  set δ : GL (Fin (k + 1)) K := Lo.pw (F.pi x) (Pi.single (Fin.last k) 1) with hδ
  set l : Fin (k + 1) → Lo.κ x.1 := Pi.single (Fin.last k) 1 with hl
  have δv : x.1.valuation δ.val.det = x.1.valuation (F.pi x) ^ (1 : ℤ) := by simp [hδ, det_pw_eq_zpow_sum]
  let g' := g * (frameMatrixFamily F k * Pi.mulSingle x δ)
  have ag' : IsAdelicFamily g' := adelic_mul ag (adelic_mul isAdelicFamily_bF (GodementJacquetCoefficient.ad_single _ _))
  let G : Fam ka K (k + 1) → Om := fun y => if Lo.Int x.1 (y x ^ ((1 : ℤˣ) : ℤ)) then CharacterOfDet ch (g * y) * Cv.FT F x 1 φ (g * y) (vecMul l ((y x).val.map (red x))) else 0
  let G' : Fam ka K (k + 1) → Om := fun y => if Lo.Int x.1 (y x ^ ((-1 : ℤˣ) : ℤ)) then CharacterOfDet ch (g' * y) * φ (g' * y) (-mulVec ((y x)⁻¹.val.map (red x)) l) else 0
  have ik : ∀ s : ℤˣ, ∀ c : GL (Fin (k + 1)) K, ∀ h ∈ Kx _ x, Lo.Int x.1 ((c * h) ^ (s : ℤ)) ↔ Lo.Int x.1 (c ^ (s : ℤ)) := fun s c h a =>
    ⟨fun b => (E.int_len b).elim fun _ b => ((len_K s a).1 b).1, fun b => (E.int_len b).elim fun _ b => ((len_K s a).2 b).1⟩
  have r : IsRightInvariantOffPlaces F.T G := fun y h a b d => if_ctx_congr (ik 1 _ _ (b x)) (fun i => by
    obtain ⟨u, hu⟩ := b x
    have a' := adelic_mul ag a
    rw [← mul_assoc, w_mul a' (ad_of_forall_mem_Kx b), w_K hk b fun z e => d z (ST e), mul_one, Pi.mul_apply, red_mul (by simpa using i) (int_K (b x)), ← vecMul_vecMul]
    conv_lhs => rw [show g * y * h = g * y * oneOnPlaces {x} h * Pi.mulSingle x (h x) by rw [mul_assoc (g * y), ← split_x], ← hu, map_red_iK_eq_rK, p1.1.2]
    exact congrArg _ (fo_invariant_away_from_place (p1.2 _).2.1 a' b (d _ vT))) fun _ => rfl
  have r' : IsRightInvariantOffPlaces F.T G' := fun y h a b d => if_ctx_congr (ik (-1) _ _ (b x)) (fun i => by
    obtain ⟨u, hu⟩ := b x
    have a' := adelic_mul ag' a
    rw [← mul_assoc, w_mul a' (ad_of_forall_mem_Kx b), w_K hk b fun z e => d z (ST e), mul_one, Pi.mul_apply, _root_.mul_inv_rev, red_mul (int_K (inv_mem (b x))) (by simpa using i)]
    conv_lhs => rw [show g' * y * h = g' * y * oneOnPlaces {x} h * Pi.mulSingle x (h x) by rw [mul_assoc (g' * y), ← split_x], ← hu, ← map_inv, map_red_iK_eq_rK, m1.1.2, mulVec_neg,
      mulVec_mulVec, ← mul_assoc, ← rK_mul, mul_inv_cancel, rK_one, one_mul]
    exact congrArg _ (fo_invariant_away_from_place (hφ.2 _).2.1 a' b (d _ vT))) fun _ => rfl
  have key := H ch W _ {x} (fun ξ => Pi.single x (uX (F.pi x) ξ)) (Pi.mulSingle x δ) g (fun ξ g => φ g ξ) A (by simpa using ⟨hx, h0⟩)
    (fun _ V a => Pi.single_eq_of_ne (by simpa using a) _) (fun V a => Pi.mulSingle_eq_of_ne (by simpa using a) _) ag (fun ξ => ⟨(hφ.2 ξ).2.1, hasLatticeTypeAtPlace_of_dat E (hφ.2 ξ)⟩) G G'
    (fun y _ => by
      simp only [Finset.prod_singleton, Pi.single_eq_same, value_eq_ite_integral_character E (k0 xS h0), G, Units.val_one, zpow_one, Cv.FT, finsum_eq_sum_of_fintype, GodementJacquetCoefficient.tw, Finset.mul_sum]
      split_ifs
      · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      · simp)
    (fun y _ => by
      simp only [Finset.prod_singleton, Pi.single_eq_same, Pi.mulSingle_eq_same, hδ, value_inv_eq_ite_integral_indicator E, G', Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one, GodementJacquetCoefficient.tw]
      split_ifs with i
      · simp only [i, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
      · simp [i]) r r' e
  have un : F.T ∪ {x} = insert x F.T := by ext; simp
  rw [ss1 E r _ hx, ss1 E r' _ hx, un] at key
  simp only [G, G', Pi.mulSingle_eq_same, la_lA_eq_pow_mul_zc, E.zc_LS_eq_Lc_of_isL (T := insert x F.T) (A := A.mul (chS F.pi ch)) hB, E.zc_LS_eq_Lc_of_isL (T := insert x F.T) (A := (A.mul (chS F.pi ch)).inv) hB', E.dg_mulSingle_of_valuation_det δv] at key
  rw [E.sum_len 1 x (fun d => F.sq ^ (k * (e - d)) * EulerPolynomialCoeff B (e - d)) (f1.subset fun n a => by simpa using right_ne_zero_of_mul a)
      fun c : GL (Fin (k + 1)) K => CharacterOfDet ch (g * (Pi.mulSingle x c : Fam ka K (k + 1))) * Cv.FT F x 1 φ (g * (Pi.mulSingle x c : Fam ka K (k + 1))) (vecMul l (c.val.map (red x))),
    E.sum_len (-1) x (fun d => F.sq ^ (k * (frameDegreeExponent F k + 1 * x.deg + d - e)) * EulerPolynomialCoeff B' (frameDegreeExponent F k + 1 * x.deg + d - e)) (f2.subset fun n a => by
      simpa [sub_eq_add_neg] using right_ne_zero_of_mul a)
      fun c : GL (Fin (k + 1)) K => CharacterOfDet ch (g' * (Pi.mulSingle x c : Fam ka K (k + 1))) * φ (g' * (Pi.mulSingle x c : Fam ka K (k + 1))) (-mulVec (c⁻¹.val.map (red x)) l), mul_finsum, ← hs] at key
  set χ : Om := (ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single x 1))).val with hχ
  have χ0 : χ ≠ 0 := Units.ne_zero _
  refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (k * e) s0) (w_ne (ch := ch) ag)) ?_
  rw [mul_finsum, mul_finsum]
  refine (finsum_congr fun n => ?_).trans (key.trans (finsum_congr fun n => ?_))
  · have : ∑ᶠ (c : GL (Fin (k + 1)) K ⧸ Kx _ x) (_ : Lo.Len x.1 (F.pi x) (c.out ^ ((1 : ℤˣ) : ℤ)) n), CharacterOfDet ch (g * Pi.mulSingle x c.out) *
        Cv.FT F x 1 φ (g * Pi.mulSingle x c.out) (vecMul l (c.out.val.map (red x))) = CharacterOfDet ch g * χ ^ n * Cv.ResidueVectorHeckeSum F x n (Cv.FT F x 1 φ) g l := by
      rw [Cv.ResidueVectorHeckeSum, mul_finsum]
      refine finsum_congr fun c => ?_
      simp only [Units.val_one, zpow_one, finsum_eq_if, mul_ite, mul_zero]
      refine if_ctx_congr Iff.rfl (fun a => ?_) fun _ => rfl
      rw [w_mul ag (GodementJacquetCoefficient.ad_single _ _), w_single hk xS (n := n) (by simpa using a.2), zpow_natCast]; rfl
    rw [this, Units.val_one, one_mul, mul_sub, zpow_sub₀ s0, div_pow, ← pow_mul]
    norm_cast
    rw [mul_comm n, ← mul_assoc k]; ring
  · have : ∑ᶠ (c : GL (Fin (k + 1)) K ⧸ Kx _ x) (_ : Lo.Len x.1 (F.pi x) (c.out ^ ((-1 : ℤˣ) : ℤ)) n), CharacterOfDet ch (g' * Pi.mulSingle x c.out) *
        φ (g' * Pi.mulSingle x c.out) (-mulVec (c.out⁻¹.val.map (red x)) l) =
        CharacterOfDet ch g * (CharacterOfDet ch (frameMatrixFamily F k) * χ) * (χ ^ n)⁻¹ * η * ResidueFormHeckeOperator F x n (fun g ξ => φ g (-ξ)) (g * Pi.mulSingle x δ) l := by
      rw [ResidueFormHeckeOperator, mul_finsum]
      refine finsum_congr fun c => ?_
      simp only [finsum_eq_if, mul_ite, mul_zero]
      refine if_ctx_congr (by simp) (fun a => ?_) fun _ => rfl
      have b : g' * Pi.mulSingle x c.out = g * Pi.mulSingle x δ * Pi.mulSingle x c.out * frameMatrixFamily F k := by
        simp only [g', mul_assoc, ← Pi.mulSingle_mul, single_comm (bF_eq_one_of_ne xv h0)]
      have b2 := (hφ.2 (-mulVec (c.out⁻¹.val.map (red x)) l)).2.2.2 _ (g * Pi.mulSingle x δ * Pi.mulSingle x c.out) isFrameShiftElement_bF
      dsimp only at b2
      rw [w_mul ag' (GodementJacquetCoefficient.ad_single _ _), b, b2, w_single hk xS (len_val (-1) (by simpa using a)), w_mul ag (adelic_mul isAdelicFamily_bF (GodementJacquetCoefficient.ad_single _ _)),
        w_mul isAdelicFamily_bF (GodementJacquetCoefficient.ad_single _ _), w_single hk xS δv, lc]
      simp [hχ, mul_assoc]
    have z : frameDegreeExponent F k + 1 * x.deg + ((-1 : ℤˣ) : ℤ) * n * x.deg - e = frameDegreeExponent F k + x.deg - n * x.deg - e := by simp; ring
    have q := pw1 (c₀ := c₀) s0 k (frameDegreeExponent F k + x.deg - n * x.deg) e
    rw [mul_sub ((k : ℤ) + 2), mul_add ((k : ℤ) + 2), zpow_sub₀ s0, zpow_add₀ s0, _root_.inv_zpow, ← zpow_natCast _ 2, ← _root_.zpow_mul _ _ (_ - e), zpow_natCast,
      show ((k : ℤ) + 2) * (n * x.deg) = ((k + 2) * x.deg * n : ℕ) by push_cast; ring, show ((k : ℤ) + 2) * x.deg = ((k + 2) * x.deg : ℕ) by push_cast; ring, zpow_natCast, zpow_natCast] at q
    rw [this, z, hε, ← mul_assoc, ← mul_assoc (c₀ * _), q, inv_pow, mul_pow, ← pow_mul]
    push_cast
    field_simp
end PadicSections.G.FunctionFieldLanglands.Cv
