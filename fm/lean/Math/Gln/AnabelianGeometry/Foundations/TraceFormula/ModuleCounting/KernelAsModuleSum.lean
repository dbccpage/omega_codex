import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.CongruenceGroup
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.TwistedRepresentative
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)} {Om : Type} [Field Om]

theorem exists_cong_conj_of_cong_add (hF : B.IsFunField ka K) (V : P ka K) (c : GL (Fin k) K) : ∃ r : ℕ, ∀ (N : ℤ) (r' : ℕ) y, 0 ≤ N → r ≤ r' → Cong V (N + r') y → Cong V N (c⁻¹ * y * c) := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hF V
  obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices hF ht c.val
  obtain ⟨s, hs⟩ := exists_mem_boundedValuationMatrices hF ht (c⁻¹).val
  refine ⟨r + s + 1, fun N r' y hN h hy => B2.cong_of_cong_add hN zero_le_one ?_⟩
  have := mul_mem_boundedValuationMatrices (mul_mem_boundedValuationMatrices hs ((cong_iff_sub_one_mem_boundedValuationMatrices ht _ _).1 hy).2) hr
  rw [← zpow_add₀ (valuation_unif_pos₃ ht).ne', ← zpow_add₀ (valuation_unif_pos₃ ht).ne'] at this
  obtain ⟨u, hu, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices ht (N := N + 1) (by omega) fun a b => (this a b).trans (FunctionFieldLFunctionRoots.valuation_zpow_anti_of_isUnif ht (by omega))
  rwa [← show u = c⁻¹ * y * c from Units.ext (by rw [e]; simp [mul_sub, sub_mul])]

theorem isProductOfLocalFunctions_biinvariant (h : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (h1 : 1 ≤ k) (H : PlacesAboveFinite X T) {N N'} (hP : IsPullbackDivisor X N N') {Φ : ExtendedMatrixFamily X k → Om} {Φx} (hΦ : IsProductOfLocalFunctions X N T Φ Φx)
    (u) (hu : IsAdelicFamily u) (w : ExtendedMatrixFamily X k) (hw : IsInPrincipalCongruenceLevel N' w) : Φ (w * u) = Φ u ∧ Φ (u * w) = Φ u := by
  choose d hd using fun x => (hB ka K X ℚ k hX h1 x (N x) (hΦ.1 x)).2.1 u
  have aw := B2.ad_of_forall_mem_Kx fun V => (hw V).1
  have : ∀ x ∈ T, ∃ η ∈ Kb X x (N x), ∀ V, liesOverPlace₄ X x V → Cong V (N x) ((η * d x)⁻¹ * (w * u) V) := fun x hx => by
    choose r hr using fun V => exists_cong_conj_of_cong_add H.F V (d x)
    obtain ⟨η, hη⟩ := (hB ka K X ℚ k hX h1 x (N x + (H.ft.toFinset.sup r : ℕ)) (add_nonneg (hΦ.1 x) (Nat.cast_nonneg _))).2.1 w
    refine ⟨η, mem_kb_iff_cong.2 fun V hV => ?_, fun V hV => ?_⟩
    · have := cong_mul_inv (show Cong V (N x) (w V) from hP x V hV ▸ hw V) (B2.cong_of_cong_add (hΦ.1 x) (Nat.cast_nonneg _) (hη V hV))
      rw [_root_.mul_inv_rev, inv_inv] at this
      exact (mul_inv_cancel_left (w V) η) ▸ this
    · simpa [mul_assoc] using congruence_mul (hr V _ _ _ (hΦ.1 x) (Finset.le_sup (H.ft.mem_toFinset.2 ⟨x, hx, hV⟩)) (hη V hV)) (hd x V hV)
  choose! η e1 e2 using this
  rw [eq_ite_prod_of_cong h hB hX h1 hΦ hu d fun x _ => hd x, eq_ite_prod_of_cong h hB hX h1 hΦ (B2.adelic_mul aw hu) _ e2,
    eq_ite_prod_of_cong h hB hX h1 hΦ (B2.adelic_mul hu aw) d fun x _ V hV => by
      simpa [mul_assoc] using congruence_mul (hd x V hV) (hP x V hV ▸ hw V)]
  exact ⟨if_congr (forall₂_congr fun V _ => mul_mem_cancel_left (hw V).1) (Finset.prod_congr rfl fun x hx => ((hΦ.2.2.1 x hx).1 _ _ (e1 x hx)).1) rfl,
    if_congr (forall₂_congr fun V _ => mul_mem_cancel_right (hw V).1) rfl rfl⟩

theorem kr_bi_invariant_kn (hF : B.IsFunField ka K) {N : B.HDiv ka K} {Φ : Fam ka K k → Om} (h : ∀ u, IsAdelicFamily u → ∀ w, IsInPrincipalCongruenceLevel N w → Φ (w * u) = Φ u ∧ Φ (u * w) = Φ u)
    (l : List (P ka K × ℤ)) (hl : ∀ a ∈ l, N a.1 = 0 ∧ (a.2 = 1 ∨ a.2 = -1)) : ∀ u, IsAdelicFamily u → ∀ w, IsInPrincipalCongruenceLevel N w → kr l Φ (w * u) = kr l Φ u ∧ kr l Φ (u * w) = kr l Φ u := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    have ih := ih fun W hW => hl W (by simp [hW])
    obtain ⟨V, j⟩ := a
    obtain ⟨h0, hj⟩ : N V = 0 ∧ (j = 1 ∨ j = -1) := hl (V, j) (by simp)
    intro u hu w hw
    have ad := fun c => B2.adelic_mul (isAdelicFamily_inv₂ (B2.adelic_mulSingle V c)) hu
    simp only [kr_cons_eq_finsum]
    refine ⟨?_, finsum_congr fun c => by rw [← mul_assoc, (ih _ (ad _) w hw).2]⟩
    rw [← finsum_comp_equiv (MulAction.toPerm (w V))]
    refine finsum_congr fun c => ?_
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (w V * c.out)
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, smul_eq_mul, ha,
      ← (ih _ (ad c.out) (Function.update w V a.1⁻¹) fun W => ?_).1]
    · congr 1
      · rcases hj with rfl | rfl
        · rw [hecke_one_eq_ite_colengthOne hF, hecke_one_eq_ite_colengthOne hF, isColengthOne_mul_mul_iff (hw V).1 a.2]
        · rw [fj_neg_one_eq_fj_one_inv, fj_neg_one_eq_fj_one_inv, hecke_one_eq_ite_colengthOne hF, hecke_one_eq_ite_colengthOne hF, ← isColengthOne_mul_mul_iff a.2 (hw V).1]; simp [mul_assoc]
      · congr 1; ext1 W
        by_cases e : W = V
        · subst e; simp [mul_assoc]
        · simp [e]
    · by_cases e : W = V
      · subst e; rw [Function.update_self, h0]; exact cong_zero_of_mem_Kx₂ (inv_mem a.2)
      · rw [Function.update_of_ne e]; exact hw W

theorem mo_tf_familyModule (h : E0) (hX : X.IsValidConstantExtension) : Function.Bijective (tg X : G X k → _) ∧ (∀ g : ExtendedMatrixFamily X k, IsAdelicFamily g → IsAdelicFamily (tf X g)) ∧ (∀ N N', IsPullbackDivisor X N N' → ∀ w : ExtendedMatrixFamily X k, IsInPrincipalCongruenceLevel N' w → IsInPrincipalCongruenceLevel N' (tf X w)) ∧
    ∀ s (g : ExtendedMatrixFamily X k) L, IsModuleOfFamily X T s g L → IsModuleOfFamily X T s (tf X g) (FamilyModule T (tf X g)) ∧ ∀ L', (∀ v : Fin k → X.L, X.θ ∘ v ∈ L' ↔ v ∈ L) ↔ L' = FamilyModule T (tf X g) := by
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := h ka K X ℚ 1 hX le_rfl
  have pc := fun V => (h3 V).2
  have p1 : Function.Bijective (pl X) := by
    have : (pl X)^[X.n - 1 + 1] = id := funext fun W => Subtype.ext (by
      ext a; rw [mem_iterate_placeTwist_iff pc, Nat.sub_add_cancel h1, ← h2, pow_orderOf_eq_one]; rfl)
    exact ⟨Function.Injective.of_comp (f := (pl X)^[X.n - 1]) (by rw [← Function.iterate_succ, this]; exact Function.injective_id),
      Function.Surjective.of_comp (g := (pl X)^[X.n - 1]) (by rw [← Function.iterate_succ', this]; exact Function.surjective_id)⟩
  have p2 : ∀ W (u : G X k), IsIntegralMatrixAtPlace W (tg X u) ↔ IsIntegralMatrixAtPlace (pl X W) u := fun W u => by rw [IsIntegralMatrixAtPlace, IsIntegralMatrixAtPlace, pc]; rfl
  have p3 : ∀ W (u : G X k), tg X u ∈ Kx k W ↔ u ∈ Kx k (pl X W) := fun W u => by rw [mem_kx_iff_isIntegralAtPlace, mem_kx_iff_isIntegralAtPlace, ← map_inv, p2, p2]
  have p4 : ∀ W, liesOverSet X T (pl X W) ↔ liesOverSet X T W := fun W => ⟨fun ⟨x, a, b⟩ => by
    obtain ⟨y, hy, -⟩ := (h3 W).1
    exact ⟨x, a, (h3 _).1.unique (ov_pl_iterate_of_comap pc hy 1) b ▸ hy⟩, fun ⟨x, a, b⟩ => ⟨x, a, ov_pl_iterate_of_comap pc b 1⟩⟩
  have p5 : ∀ g : ExtendedMatrixFamily X k, IsAdelicFamily g → IsAdelicFamily (tf X g) := fun g hg => (Set.Finite.preimage p1.1.injOn hg).subset fun V hV c => hV ((p3 _ _).2 c)
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨GeneralLinearGroup.map (X.θ.symm : X.L →+* X.L), fun u => by ext; simp [tg], fun u => by ext; simp [tg]⟩,
    p5, fun N N' hP w hw V => ?_, fun s g L hg => ⟨mo_iff_ad_and_eq_familyModule.2 ⟨p5 g hg.1, fun V hV => by rw [tf, hg.2.1 _ ((p4 V).2 hV), tg_io_eq], rfl⟩, fun L' => ?_⟩⟩
  · obtain ⟨x, hx, -⟩ := (h3 V).1
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hX.2.1 x
    have hu := (localExtensionProperties_of_isUnif h hX ht).up
    have hx' : liesOverPlace₄ X x (pl X V) := ov_pl_iterate_of_comap pc hx 1
    refine (cong_iff_sub_one_mem_boundedValuationMatrices (hu V hx) _ _).2 ⟨(p3 _ _).2 (hw _).1, fun a b => ?_⟩
    have := (hw _).2 _ (hu _ hx') a b
    rw [hP x _ hx', ← map_zpow₀] at this
    obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 this
    rw [hP x _ hx, ← map_zpow₀]
    refine (V.1.valuation_le_iff _ _).2 ⟨⟨X.θ c, (mem_iterate_placeTwist_iff pc 1 V c).1 c.2⟩, ?_⟩
    have := congrArg X.θ hc
    rw [map_mul, map_zpow₀, AlgEquiv.commutes] at this
    refine this.trans ?_
    simp [tf, tg, Matrix.one_apply, apply_ite X.θ]
  · have e : ∀ v, X.θ ∘ v ∈ FamilyModule T (tf X g) ↔ v ∈ L := fun v => by
      rw [hg.2.2, p1.2.forall]
      refine forall_congr' fun V => imp_congr (p4 V).not.symm (forall_congr' fun i => ?_)
      rw [tf, ← map_inv, ← theta_comp_mulVec, pc]; rfl
    refine ⟨fun c => Submodule.ext fun v => ?_, fun c => c ▸ e⟩
    rw [show v = X.θ ∘ (X.θ.symm ∘ v) by ext; simp, c, e]

theorem kernelAsModuleSum_of_premises : E0 → FunctionFieldLFunctionRoots.WeilDifferentialExists → E1 → ClosureApproximationDescent → TwoPlaceOperatorRelation → DistinctLegsProduct → NoSectionVanishingOnLargeDivisor → AdelicFamilyFactOverPlaceSet → ModuleSumComparisonFact → ModuleCountFormula → C1 := by
  intro h hW hE hB _ _ hN _ hC hD ka K _ _ _ Om _ _ k D r d s hO h1
  by_cases h0 : ∃ X : Ce ka K, X.IsValidConstantExtension
  swap
  · exact ⟨0, 0, fun X _ _ _ _ _ hX => (h0 ⟨X, hX⟩).elim⟩
  obtain ⟨X₀, hX₀⟩ := h0
  have := hX₀.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X₀.kb).injective
  have hF := hX₀.2.1
  have hT : D.T.Nonempty := ⟨_, hO.1⟩
  obtain ⟨gen, K0, om, hW⟩ := hW ka K hF
  obtain ⟨e, he⟩ := hN ka K Om k D r d s hO
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = |d| + |gen| + |D.N.deg| + |K0.deg| + |e| := ⟨_, rfl⟩
  choose t ht using exists_isUnif_of_isFunField₂ hF
  obtain ⟨a, ha⟩ := WeakApproximationPlaces.approx hF D.T (fun x => t x ^ (-m)) t (-m + 1) fun x _ => ht x
  have ha' : ∀ x ∈ D.T, x.1.valuation a = x.1.valuation (t x ^ (-m)) := fun x hx =>
    Valuation.map_eq_of_sub_lt _ ((ha x hx).trans_lt (by rw [map_zpow₀]; exact FunctionFieldLFunctionRoots.valuation_zpow_strictAnti_of_isUnif (ht x) (by omega)))
  have a0 : a ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero _ (ne_zero_of_isUnif₁₂ (ht D.z)) ((map_eq_zero _).1 ((ha' _ hO.1).symm.trans (map_zero _)))
  obtain ⟨E, e1, e2⟩ : ∃ E : B.HDiv ka K, (∀ x, E x = if x ∈ D.T then -m else 0) ∧ E.deg ≤ -m := ⟨(-m) • FunctionFieldLFunctionRoots.fD D.T, fun x => by simp [FunctionFieldLFunctionRoots.finsetDivisor_apply, neg_ite], by
    rw [FunctionFieldLFunctionRoots.divisor_deg_zsmul₄, FunctionFieldLFunctionRoots.deg_finsetDivisor]
    have h2 := Finset.single_le_sum (f := fun x : P ka K => (x.deg : ℤ)) (fun _ _ => Nat.cast_nonneg _) hO.1
    have h3 : (1 : ℤ) ≤ D.z.deg := by exact_mod_cast ((FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.2.2.2.1 D.z).1
    have : 0 ≤ m := by rw [hm]; positivity
    nlinarith⟩
  have k1 : (1 : ℤ) ≤ k := by exact_mod_cast h1
  have b1 := abs_nonneg d
  have b2 := abs_nonneg gen
  have b3 := abs_nonneg D.N.deg
  have b4 := abs_nonneg K0.deg
  have b5 := abs_nonneg e
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (a := d - k * E.deg) (by nlinarith [neg_abs_le d])
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (a := k * (k * (1 - gen - E.deg - D.N.deg) + d))
    (mul_nonneg (by omega) (by nlinarith [neg_abs_le d, le_abs_self gen, le_abs_self D.N.deg]))
  refine ⟨b, c, fun X N' up dn Φ W' hX hP hL hd hs hW' hΦ hI => ?_⟩
  have H := placesAboveFinite_of_nonempty h hX hT
  have h3 := fun V => ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
  obtain ⟨E', pE, dE, -⟩ := (hE ka K X Om k hX h1).1 E
  obtain ⟨N'', pN, dN, -⟩ := (hE ka K X Om k hX h1).1 D.N
  obtain rfl : N'' = N' := Finsupp.ext fun V => by obtain ⟨x, hx, -⟩ := h3 V; rw [pN x V hx, hP x V hx]
  obtain ⟨K0', om', pK, hW2⟩ := (hE ka K X Om k hX h1).2 gen K0 om hW
  have off : ∀ V, ¬ liesOverSet X D.T V → N'' V = 0 ∧ E' V = 0 := fun V hV => by
    obtain ⟨x, hx, -⟩ := h3 V
    have : x ∉ D.T := fun c => hV ⟨x, c, hx⟩
    rw [hP x V hx, pE x V hx, e1, if_neg this]; exact ⟨hO.2.2.2.1 x this, rfl⟩
  have hl : ∀ a ∈ lgs up dn, ¬ liesOverSet X D.T a.1 := fun a ha ⟨x, u, v⟩ => (hL.2 a ha).2 x u v
  have bi := kr_bi_invariant_kn H.F (isProductOfLocalFunctions_biinvariant h hB hX h1 H hP hΦ) (lgs up dn) fun a ha => ⟨(off _ (hl a ha)).1, by
    simp only [lgs, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp⟩
  obtain ⟨t1, t2, t3, t4⟩ := mo_tf_familyModule (k := k) (T := D.T) h hX
  have := H.fin
  simp only [Tr, TwistedKernelTrace, finsum_mem_univ]
  rw [hD ka K X Om k hX h1 D.T (Units.mk0 a a0) N'' E' K0' gen om' d b c _
    (fun L => ∑ᶠ (L' : AffineRingSubmodule X D.T k) (_ : ∀ v : Fin k → X.L, X.θ ∘ v ∈ L' ↔ v ∈ L), cn X D.T up L fun A => cn X D.T dn L' fun B =>
      ∑ᶠ (δ : G X k) (_ : ∀ v : Fin k → X.L, δ.val *ᵥ v ∈ A ↔ v ∈ B), ∏ x ∈ D.T, bx X D r W' x δ)
    hT hW2 (fun V u hu => ?_) (by rw [dE, hc]) (by rw [dE, dN, hb]) (fun g hg => ⟨fun γ => ?_, fun w hw => ?_⟩) (fun g M hM => ?_) fun g v hg dg hF hv => ?_]
  · refine finsum_congr fun L => ?_
    simp only [finsum_eq_if, ← and_assoc, ite_and (_ ∧ _)]
    split_ifs <;> simp
  · split_ifs with hV
    · obtain ⟨x, hx, hV⟩ := hV
      rw [hP x V hV, pE x V hV, e1, if_pos hx, FunctionFieldLFunctionRoots.valuation_eq_of_isUnif₁₈ hu ((localExtensionProperties_of_isUnif h hX (ht x)).up V hV), ← map_zpow₀, ← map_zpow₀]
      exact ⟨(hO.2.2.2.2 x hx).1.1, valuation_algebraMap_eq_of_over hV (ha' x hx)⟩
    · exact off V hV
  · rw [← finsum_comp_equiv ((Equiv.mulLeft γ).trans (Equiv.mulRight (tg X γ)⁻¹))]
    refine finsum_congr fun δ => congrArg _ ?_
    ext1 V; simp [cst, tf, mul_assoc]
  · refine finsum_congr fun δ => ?_
    have ad := B2.adelic_mul (B2.adelic_mul (isAdelicFamily_inv₂ hg) (isAdelicFamily_const H.F δ)) (t2 g hg)
    have hw' := t3 _ _ hP w hw
    rw [← (bi _ ad _ hw').2, ← (bi _ (B2.adelic_mul ad (B2.ad_of_forall_mem_Kx fun V => (hw' V).1)) w⁻¹ fun V => congruence_inv (hw V)).1]
    congr 1; ext1 V; simp [tf, mul_assoc]
  · simp only [(t4 _ g M hM).2, finsum_cond_eq_left]
    refine hC ka K X Om k hX h1 _ _ _ up dn Φ _ g _ M _ hT hΦ (fun V hV => ⟨hd V hV, ?_⟩) hM (t4 _ g M hM).1
    rcases List.mem_append.1 hV with c | c
    · exact hl (V, 1) (by simp [lgs, c])
    · exact hl (V, -1) (by simp [lgs, c])
  · obtain ⟨δ, hδ⟩ := not_forall.1 fun c => hF (finsum_eq_zero_of_forall_eq_zero c)
    refine he X up dn Φ g δ (K0 + E + D.N) _ v hX hL hd hs ⟨W', hW', hΦ⟩ hI hg dg hδ (fun x V hV => ?_) ?_ hv
    · simp only [Finsupp.add_apply, pK x V hV, pE x V hV, hP x V hV]
    · rw [FunctionFieldLFunctionRoots.divisor_deg_add₇, FunctionFieldLFunctionRoots.divisor_deg_add₇]
      linarith [le_abs_self K0.deg, le_abs_self D.N.deg, neg_abs_le e]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
