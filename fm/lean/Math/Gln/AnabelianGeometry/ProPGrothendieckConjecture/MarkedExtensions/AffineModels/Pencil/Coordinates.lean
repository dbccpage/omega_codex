import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open scoped Pointwise Matrix Classical
theorem exists_pencil_coordinates (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (hp : p ≠ 2) (t : X.Ω) (g : ℕ) (ht : Transcendental (Qb p) t) (hg : 2 ≤ g) : ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (π : Z.E →* X.Au) (T : ProPGrothendieck.BranchedGaloisCover X.Ω Y.Q) (Φ : _) (x y : T.KK),
    Y.g = g ∧ Z.ActsOnTowerOverBase π T Φ ∧ π.range = X.PointwiseFixingSubgroup {t} ∧ Z.HasOpenImage₂ ∧ Transcendental X.Ω x ∧ X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤ ∧ (∀ σ : RingAut X.Ω, σ t = t → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ {x, y}) ∧
      ∀ e, ∀ z ∈ ({x, y} : Finset T.KK), Φ e z = z := by
  obtain ⟨eo, gx, gt, ce, iv, r1, hr⟩ : SurfaceActionWeightCriterion.TowerUnramifiedOutside₂ ∧ SurfaceActionWeightCriterion.GaussPointExtension ∧ SurfaceActionWeightCriterion.TowerReduction₃ ∧ SurfaceActionWeightCriterion.InertiaCentralisesGaussGroup ∧ SurfaceActionWeightCriterion.InvolutionInvertsHom ∧ SurfaceActionWeightCriterion.R1 ∧ SurfaceActionWeightCriterion.DoubleCoverResidueField := ⟨openImage_eo_holds, openImage_gx_holds, openImage_gt_holds, openImage_ce_holds, openImage_iv_holds, openImage_r1_holds, openImage_hr_holds⟩
  obtain ⟨ke, tx, te, hk, oo, pr, hq⟩ : SurfaceActionWeightCriterion.CurveMapsLift ∧ SurfaceActionWeightCriterion.FullTowerExistence ∧ SurfaceActionWeightCriterion.ModelGroup ∧ SurfaceActionWeightCriterion.CurveCyclotomicOnHomology ∧ SurfaceActionWeightCriterion.OO ∧ SurfaceActionWeightCriterion.LoopsWithProductOne ∧ SurfaceActionWeightCriterion.HyperellipticCurveExists := ⟨openImage_ke_holds, openImage_tx_holds, openImage_te_holds, openImage_hk_holds, openImage_oo_holds, openImage_pr_holds, openImage_hq_holds⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * g) → Qb p, a = fun i : Fin (2 * g) => ((i : ℕ) + 1 : Qb p) := ⟨_, rfl⟩
  have ai : a.Injective := fun i j h => Fin.ext (by simpa [ha] using h)
  have tn : ∀ c, X.c c ≠ t := fun c h => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨c, h⟩)
  have t0 : t ≠ 0 := fun h => tn 0 (by simp [h])
  have ci := X.c.injective.comp ai
  have nm : t ∉ Finset.univ.image (X.c ∘ a) := by simp [tn]
  obtain ⟨Y, T, x, y, rfl, auxiliaryFullCondition, y0, ey, xy, rk, e1, e2, lf⟩ := exists_hyperelliptic_tower eo ke tx hq X hp hg (insert t (Finset.univ.image (X.c ∘ a)))
    (by simp [Finset.card_insert_of_notMem nm, Finset.card_image_of_injective _ ci]) (by simp [t0.symm, ha, Nat.cast_add_one_ne_zero])
  rw [Finset.prod_insert nm, Finset.prod_image ci.injOn] at ey
  have lt : ∀ σ : RingAut X.Ω, σ t = t → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ {x, y} := fun σ hs => by
    obtain ⟨τ, κ, ov, h1, h2⟩ := lf σ 1 (by simpa [ha] using hs)
    exact ⟨τ, κ, ov.1, ov.2.1, by simpa [h1] using h2⟩
  obtain ⟨Z, π, Φ, ta, rg, fz⟩ := te p Y X T t {x, y} auxiliaryFullCondition ht (by simpa using xy) fun s hs => lt s.toRingEquiv (mem_Fx_iff_forall_apply_eq.1 hs t rfl)
  obtain ⟨ι, κ, ov, i1, i2⟩ := lf (.refl _) (-1) fun _ _ => rfl
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap X.Ω T.KK).injective
  have hx : x ∈ fx X.Ω T.af ⊤ := xy ▸ subset_adjoin _ _ (by simp)
  have hy : ∃ y ∈ fx X.Ω T.af ⊤, ι y ≠ y := ⟨y, xy ▸ subset_adjoin _ _ (by simp), by simpa [i2, CharZero.neg_eq_self_iff] using y0⟩
  have hy1 : SurfaceActionWeightCriterion.LiesOverDoubleCoverInvolution T x ι κ := ⟨hx, rk, ⟨ov.1, ov.2.1, by simp [i1]⟩, hy⟩
  have hy2 : SurfaceActionWeightCriterion.LiesOverDoubleCoverInvolution T x⁻¹ ι κ := ⟨inv_mem hx, by
    rw [← rk, le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ x))) (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ x⁻¹)))], ⟨ov.1, ov.2.1, by simp [i1]⟩, hy⟩
  have sj : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∃ e, π e = s := fun s hs => rg.ge (Fx_le_Fx_of_subset (by simp) hs)
  have ic : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → Set.InjOn (X.ev V) X.ConstantField₃ := by
    rintro V v _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    rw [placeValue_const v, placeValue_const v] at h; rw [h]
  have fin : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → ∀ R, LiesOverGaussPoint V x R → ∀ e, π e ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) → π e • V = V → ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → Z.κ e d = q * d * q⁻¹ := fun V v m R gs e h1 h2 => by
    refine inertia_acts_inner_on_gaussPoint_group ce hr ht T auxiliaryFullCondition v ((Polynomial.X - C ⟨t, m⟩) * ∏ i, (Polynomial.X - C ⟨_, c_mem_valuationSubring v (a i)⟩)) (by simp [ey, Polynomial.map_prod]) ?_ xy gs h1 h2 (ta.2.1 e)
      (fz e _ (by simp)) (fz e _ (by simp))
    rintro ⟨h, hh⟩
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at hh
    have := congrArg natDegree hh
    rw [← sq, natDegree_pow, (monic_X_sub_C _).natDegree_mul (monic_prod_X_sub_C _ _), natDegree_X_sub_C, natDegree_finsetProd_X_sub_C_eq_card] at this
    simp at this; omega
  have mB : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → ∀ b ∈ insert t (Finset.univ.image (X.c ∘ a)), b ∈ V := fun V v m => by simp [m, c_mem_valuationSubring v]
  have good : ∀ V ∈ X.PP t (Set.range a)ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ Z.κ e = 1 := fun V ⟨v, m, n⟩ s hs sV => by
    obtain ⟨e, rfl⟩ := sj s hs
    obtain ⟨R, -, -, u, -⟩ := gt p Y _ T auxiliaryFullCondition (Qb p) V _ x (rs_ev_of_pl v) hx _ e1 (mB V v m) (by
      rw [Finset.coe_insert, Set.injOn_insert (by simpa using nm)]
      exact ⟨(ic V v).mono (by simp [ClosedCurveField.ConstantField₃, Set.range_subset_iff]), by simpa [placeValue_const v] using n⟩)
    have gs := (u R).2 rfl
    obtain ⟨q, hq⟩ := fin V v m R gs e hs sV
    refine ⟨Z.j q⁻¹ * e, by rw [map_mul, ta.2.2.2.2.1.ge ⟨q⁻¹, rfl⟩, one_mul], MulEquiv.ext fun d => ?_⟩
    rw [map_mul, MulAut.mul_apply, kappa_j_apply_conj, hq d (SetLike.ext_iff.1 ((u (R.comap (T.af d : T.KK →+* T.KK))).1 ⟨fun c => by simp [T.lin.1, gs.1], fun c hc =>
      (valuation_comap_isEquiv _ _).eq_one_iff_eq_one.2 (by simpa [T.lin.1, (tower_mem_fixedField_top_iff T x).1 hx] using gs.2 c hc)⟩))]
    simp [mul_assoc]
  refine ⟨Y, Z, π, T, Φ, x, y, rfl, ta, rg, ?_, e1.1, xy, lt, fz⟩
  obtain ⟨V, γ, p1, p2, p3, p4, p5, p6⟩ := pr p X hp t _ a ht ai
  choose e he using fun i => sj _ (γ i).2
  refine oo p Y Z e (fun i => if i = Fin.last _ then -1 else 1) (hk p Y Z X π T Φ ta) (by simp) (fun l q => ?_) fun i => ⟨?_, ?_⟩
  · refine Multiplicative.toAdd.injective (eq_of_forall_dist_le fun ε hε => ?_)
    obtain ⟨W, w1, ⟨S, w2⟩, w3, w4⟩ := exists_normal_dist_character_lt Z ta l hε
    obtain ⟨w, hw, h⟩ := p6 ((W.map π).subgroupOf _) ⟨fun n ⟨w, hw, h⟩ s => (sj _ s.2).elim fun f hf => ⟨f * w * f⁻¹, w1.1 _ hw _, by simp [hf, h]⟩⟩
      ⟨S, S.finite_toSet, fun s hs => (sj _ s.2).elim fun f hf => ⟨f, w2 f (hf ▸ hs), hf⟩⟩ fun U hU s hs => (good U hU _ s.2 hs).elim fun f hf => ⟨f, w3 hf.2, hf.1⟩
    have : π ((List.ofFn e).prod * w⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_eq_one, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      exact congrArg _ (congrArg _ (funext he))
    exact (w4 _ ((W.mul_mem_cancel_right (inv_mem hw)).1 (w2 _ (this ▸ one_mem _))) q).le
  · rw [ta.2.2.2.2.2, MonoidHom.comp_apply, he, res_eq_one_iff_fixes_Cs]
    exact Fx_le_Fx_of_subset (Set.subset_insert _ _) (γ i).2
  induction i using Fin.lastCases with
  | cast i =>
    obtain ⟨v, m, n⟩ := p2 i
    obtain ⟨R, gs⟩ := (gx p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl v) hx).1 e1.1
    obtain ⟨q, hq⟩ := fin _ v m R gs (e _) (he _ ▸ (γ _).2) (he _ ▸ p1 _)
    refine ⟨_, r1 p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl v) hx ι κ _ R hy1 e1 ⟨mB _ v m, X.c (a i), by simp, t, by simp, tn _, (placeValue_const v _).trans n.symm, (ic _ v).mono ?_⟩ gs, fun l d hd => ?_⟩
    · simp [Finset.erase_insert nm, ClosedCurveField.ConstantField₃, Set.range_subset_iff]
    · simp [hq d hd]
  | last =>
    obtain ⟨R, gs⟩ := (gx p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl p3) hx).1 e1.1
    obtain ⟨m, n⟩ := inv_mem_and_ev_inv_eq_zero_of_notMem p3 p4
    obtain ⟨r, hr'⟩ := IsAlgClosed.exists_pow_nat_eq t two_pos
    have r0 : algebraMap X.Ω T.KK r ≠ 0 := by simpa using fun h : r = 0 => t0 (by simp [← hr', h])
    have o := ta.2.1 (e (.last _))
    obtain ⟨q, hq⟩ := inertia_acts_inner_on_gaussPoint_group ce hr ht T auxiliaryFullCondition p3 (x := x) (y := y / algebraMap _ _ r) ((C ⟨_, m⟩ * Polynomial.X - 1) * ∏ i, (Polynomial.X - C ⟨_, c_mem_valuationSubring p3 (a i)⟩))
      (by
        have : algebraMap X.Ω T.KK t ≠ 0 := by simpa using t0
        rw [div_pow, ← map_pow, hr', ey]; simp [Polynomial.map_prod]; field_simp)
      (by
        rintro ⟨h, hh⟩
        simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, placeValueRingHom_apply, n, placeValue_const p3, Polynomial.map_one, map_zero, zero_mul, zero_sub, neg_one_mul] at hh
        have u := (separable_prod_X_sub_C_iff.2 ai).squarefree h (by rw [← hh]; simp)
        have := natDegree_eq_zero_of_isUnit (u.mul u)
        rw [← hh, natDegree_neg, natDegree_finsetProd_X_sub_C_eq_card] at this
        simp at this; omega)
      (by
        rw [← xy]
        refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (subset_adjoin _ _ (by simp)) (div_mem (subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _))))
          (adjoin_le_iff.2 (Set.pair_subset (subset_adjoin _ _ (by simp)) ?_))
        simpa only [div_mul_cancel₀ _ r0, SetLike.mem_coe] using mul_mem (subset_adjoin X.Ω {x, y / algebraMap _ _ r} (.inr rfl)) (IntermediateField.algebraMap_mem _ r))
      gs (γ _).2 (p1 _) (τ := ι * Φ (e (.last _))) (κ := κ * Z.κ (e (.last _)))
      ⟨fun c => (congrArg ι (o.1 c)).trans (he _ ▸ ov.1 _), fun d z => (congrArg ι (o.2.1 d z)).trans (ov.2.1 _ _), by simp⟩
      ((congrArg ι (fz _ _ (by simp))).trans i1)
      (by
        show ι (Φ _ _) = _
        rw [map_div₀, fz _ _ (by simp), o.1, he, p5 r hr', map_div₀, ov.1, i2]; simp)
    refine ⟨_, r1 p Y _ T auxiliaryFullCondition (Qb p) _ _ x⁻¹ (rs_ev_of_pl p3) (inv_mem hx) ι κ _ R hy2 e2 ⟨?_, 0, by simp, t⁻¹, by simp, by simpa using t0.symm, (place_ev_zero p3).trans n.symm, (ic _ p3).mono ?_⟩
      ((gx p Y _ T auxiliaryFullCondition (Qb p) _ _ x (rs_ev_of_pl p3) hx).2 R gs).2.1, fun l d hd => ?_⟩
    · simpa [m] using fun i => (map_inv₀ X.c (a i) ▸ c_mem_valuationSubring p3 _ : (X.c (a i))⁻¹ ∈ V _)
    · intro b hb
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_image, Set.image_insert_eq] at hb
      obtain ⟨rfl | rfl | ⟨_, ⟨i, -, rfl⟩, rfl⟩, h⟩ := hb
      exacts [⟨0, map_zero _⟩, (h rfl).elim, ⟨_, map_inv₀ X.c (a i)⟩]
    · have := iv p Y _ T auxiliaryFullCondition x ι κ hy1 l (Z.κ (e (.last _)) d)
      rw [← MulAut.mul_apply, hq d hd] at this
      rw [← inv_eq_iff_eq_inv.2 this]; simp
end ProPGrothendieck.MarkedExtensions₂.M
