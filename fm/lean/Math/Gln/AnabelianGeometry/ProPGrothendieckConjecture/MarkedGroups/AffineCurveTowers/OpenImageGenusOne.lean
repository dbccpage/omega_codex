import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Assembly.Example

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open scoped Pointwise Classical
theorem open_image_genus_one {p : ℕ} [Fact p.Prime] {X : SenTheoryCharts.ClosedCurveField p} {t : X.Ω} (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {a : Fin (2 * 1) → Qb p} (ha : a = fun i : Fin (2 * 1) => ((i : ℕ) + 1 : Qb p))
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {α β : Fin 1 → Q} {u : Multiplicative ℤ_[p] →* Q}
    {T : BranchedGaloisCover X.Ω Q} {P} {x y : T.KK} (hx : x ∈ fx X.Ω T.af ⊤) {B : Finset X.Ω} (hB : B = insert t (Finset.univ.image (X.c ∘ a))) (pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (f2 : SurfaceActionLimitTower.F2 p α β)
    (cu : Continuous u) (u1 : u (.ofAdd 1) = rel α β) (pu : IsRamifiedOnlyAtPuncture T 1 (rel α β) P) (xP : x ∉ P.1) (e0 : IsUnramifiedOutside₄ (⟨x, hx⟩ : fx X.Ω T.af ⊤) B)
    (un : ∀ (O : Place X.Ω T.KK) d (l : ContinuousPadicCharacter p Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → l.1 d = 1) (y0 : y ≠ 0) (ey0 : y ^ 2 = ∏ b ∈ B, (x - algebraMap _ _ b)) (xy : X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤)
    (rk : relfinrank X.Ω⟮x⟯ (fx X.Ω T.af ⊤) = 2) (e1 : IsUnramifiedOutside₄ x B) (e2 : IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))))
    (lf : ∀ (σ : X.Ω ≃+* X.Ω) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ x = x ∧ τ y = (u : ℤ) • y)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {j : Q →* E} {K : E →* MulAut Q} {π : E →* X.Au} (cK : Continuous fun z : E × Q => K z.1 z.2)
    (ij : Function.Injective j) (inn : ∀ e q, j (K e q) = e * j q * e⁻¹) (op : ∀ z, IsOpen {e | π e z = z}) (ker : π.ker = j.range) (rg : π.range = X.PointwiseFixingSubgroup {t})
    (hΦ : ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (K e) {x, y}) : SurfaceGroupOuterActions.K.E.HasOpenImageGenusOne p α β (K '' {e | X.res (π e) = 1}) := by
  subst hB
  have cp := SurfaceGroupOuterActions.K.E.cuspLoopProperties_holds
  have iv := involutionInvertsCharacters_holds
  have r1 := oneVanishingCycle_holds
  have yc := gaussPointInertiaCentralises_holds
  have yh := loopCyclotomicPower_holds
  have oo := freeRankTwoCompactGroupProperty_holds
  have ai : a.Injective := fun i j h => Fin.ext (by simpa [ha] using h)
  have tn : ∀ c, X.c c ≠ t := fun c h => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨c, h⟩)
  have t0 : t ≠ 0 := fun h => tn 0 (by simp [h])
  have ci := X.c.injective.comp ai
  have nm : t ∉ Finset.univ.image (X.c ∘ a) := fun h => (Finset.mem_image.1 h).elim fun _ h => tn _ h.2
  have cB : (insert t (Finset.univ.image (X.c ∘ a))).card = 2 * 1 + 1 := by simp [Finset.card_insert_of_notMem nm, Finset.card_image_of_injective _ ci]
  have ey := ey0
  rw [Finset.prod_insert nm, Finset.prod_image ci.injOn] at ey
  choose Φ ta using hΦ
  have fz := fun e => (ta e).2.2
  have tb (e) : T.LiesOverWithActionFixing (π e) (Φ e) (K e) ∅ := ⟨(ta e).1, (ta e).2.1, by simp⟩
  have lp := fun e => yh _ Q T p 1 P u (π e).toRingEquiv _ _ cu (u1 ▸ pu) (tb e)
  rw [u1] at lp
  obtain ⟨ι, κ, ov, i1, i2⟩ := lf (.refl _) (-1) fun _ _ => rfl
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap X.Ω T.KK).injective
  have hy : ∃ y ∈ fx X.Ω T.af ⊤, ι y ≠ y := ⟨y, xy ▸ subset_adjoin _ _ (by simp), by simpa [i2, CharZero.neg_eq_self_iff] using y0⟩
  have sj : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∃ e, π e = s := fun s hs => rg.ge (Fx_le_Fx_of_subset (by simp) hs)
  have ic : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → Set.InjOn (X.ev V) X.ConstantField₃ := by
    rintro V v _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    rw [placeValue_const v, placeValue_const v] at h; rw [h]
  have mB : ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → ∀ b ∈ insert t (Finset.univ.image (X.c ∘ a)), b ∈ V := fun V v m => by simp [m, c_mem_valuationSubring v, or_imp, forall_and]
  have good : ∀ V ∈ X.PP t (Set.range a)ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ K e = 1 := fun V ⟨v, m, n⟩ s hs sV => by
    obtain ⟨e, rfl⟩ := sj s hs
    obtain ⟨d, hd⟩ := inertia_good_place_eq_conj T goodReduction_inertia_inner_holds ht pu (x := ⟨x, hx⟩) xP e0 ⟨1, cB⟩ ey0 xy v (mB V v m) (by
      rw [Finset.coe_insert, Set.injOn_insert (by simpa using nm)]
      exact ⟨(ic V v).mono (by simp [ClosedCurveField.ConstantField₃, Set.range_subset_iff]), by simpa [placeValue_const v] using n⟩) hs sV (ta e)
    exact ⟨j d⁻¹ * e, by rw [map_mul, ker.ge ⟨d⁻¹, rfl⟩, one_mul], MulEquiv.ext fun z => ij (by rw [map_mul, MulAut.mul_apply, inn, hd]; simp [mul_assoc])⟩
  obtain ⟨V, γ, p1, p2, p3, p4, p5, p6⟩ := openImage_pr_holds p X hp t _ a ht ai
  choose e he using fun i => sj _ (γ i).2
  let G := (X.res.comp π).ker
  have : CompactSpace G := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    convert isClosed_biInter fun z (_ : z ∈ X.ConstantField₃) => ((MulAction.stabilizer X.Au z).comap π).isClosed_of_isOpen (op z)
    ext; simp [G, res_eq_one_iff_fixes_Cs, mem_Fx_iff_forall_apply_eq]))
  have pp : ProP p Q := fun N h _ => pro ⟨N, h⟩
  rw [Set.image_eq_range]
  refine oo p Q α β u hp pp f2 cu u1 G (K.comp G.subtype) (fun i => ⟨e i, res_eq_one_iff_fixes_Cs.2 (he i ▸ Fx_le_Fx_of_subset (Set.subset_insert _ _) (γ i).2)⟩) (fun i => if i = Fin.last _ then -1 else 1)
    (cK.comp (continuous_subtype_val.prodMap continuous_id)) (fun s l m => ?_) (by simp) (fun l q => ?_) fun i => ?_
  · obtain ⟨q, hq⟩ := lp s
    rw [cyclotomicCharacter_eq_padicCyclotomicChar_res X (π s) _ fun _ => rfl, show X.res (π s) = 1 from s.2, map_one] at hq
    exact (((cp p Q α β u hp pp f2 cu u1).2.2.2 (K s : Q →* Q) q _ (cK.comp (.prodMk_right s.1)) hq).2 _ _ l.2 m.2).trans (one_mul _)
  · rw [MonoidHom.comp_apply, map_list_prod G.subtype, List.map_ofFn]
    refine Multiplicative.toAdd.injective (eq_of_forall_dist_le fun ε hε => ?_)
    obtain ⟨W, w1, ⟨S, w2⟩, w3, w4⟩ := exists_normal_dist_hom_lt cK op l (ker ▸ fun _ ⟨d, h⟩ q => by simp [← h, show K (j d) q = d * q * d⁻¹ from ij (by simp [inn])]) hε
    obtain ⟨w, hw, h⟩ := p6 ((W.map π).subgroupOf _) ⟨fun n ⟨w, hw, h⟩ s => (sj _ s.2).elim fun f hf => ⟨f * w * f⁻¹, w1.1 _ hw _, by simp [hf, h]⟩⟩
      ⟨S, S.finite_toSet, fun s hs => (sj _ s.2).elim fun f hf => ⟨f, w2 f (hf ▸ hs), hf⟩⟩ fun U hU s hs => (good U hU _ s.2 hs).elim fun f hf => ⟨f, w3 hf.2, hf.1⟩
    have : π ((List.ofFn e).prod * w⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_eq_one, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      exact congrArg _ (congrArg _ (funext he))
    exact (w4 _ ((W.mul_mem_cancel_right (inv_mem hw)).1 (w2 _ (this ▸ one_mem _))) q).le
  have o1 : T.LiesOverWithActionFixing id ι κ {x} := ⟨ov.1, ov.2.1, by simp [i1]⟩
  induction i using Fin.lastCases with
  | cast i =>
    obtain ⟨v, m, n⟩ := p2 i
    obtain ⟨R, gs⟩ := ((yc _ Q T ⟨x, hx⟩).2 (Qb p) _ _ (rs_ev_of_pl v)).1 e1.1
    obtain ⟨q, hq⟩ := exists_conj_eq_on_stabilizer_gauss_point yc ht T v ((Polynomial.X - C ⟨t, m⟩) * ∏ i, (Polynomial.X - C ⟨_, c_mem_valuationSubring v (a i)⟩)) (by simp [ey]) (by
      rintro ⟨h, hh⟩
      simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C] at hh
      have := congrArg natDegree hh
      rw [← sq, natDegree_pow, (monic_X_sub_C _).natDegree_mul (monic_prod_X_sub_C _ _), natDegree_X_sub_C, natDegree_finsetProd_X_sub_C_eq_card] at this
      simp at this; omega) xy gs (he _ ▸ (γ _).2) (he _ ▸ p1 _) (tb (e i.castSucc)) (fz _ _ (by simp)) (fz _ _ (by simp))
    refine ⟨_, r1 _ Q T p x ι κ hp pro un hx rk o1 hy (Qb p) _ _ _ R (rs_ev_of_pl v) e1 ⟨mB _ v m, X.c (a i), by simp, t, by simp, tn _, (placeValue_const v _).trans n.symm, (ic _ v).mono ?_⟩ gs, fun l d hd => ?_⟩
    · simp [Finset.erase_insert nm, ClosedCurveField.ConstantField₃, Set.range_subset_iff]
    · rw [if_neg (Fin.castSucc_ne_last i)]; simp [hq d hd]
  | last =>
    obtain ⟨R, gs⟩ := ((yc _ Q T ⟨x, hx⟩).2 (Qb p) _ _ (rs_ev_of_pl p3)).1 e1.1
    obtain ⟨m, n⟩ := inv_mem_and_ev_inv_eq_zero_of_notMem p3 p4
    obtain ⟨r, hr'⟩ := IsAlgClosed.exists_pow_nat_eq t two_pos
    have r0 : algebraMap X.Ω T.KK r ≠ 0 := by simpa using fun h : r = 0 => t0 (by simp [← hr', h])
    have o := tb (e (.last _))
    obtain ⟨q, hq⟩ := exists_conj_eq_on_stabilizer_gauss_point yc ht T p3 (x := x) (y := y / algebraMap _ _ r) ((C ⟨_, m⟩ * Polynomial.X - 1) * ∏ i, (Polynomial.X - C ⟨_, c_mem_valuationSubring p3 (a i)⟩))
      (by
        have : algebraMap X.Ω T.KK t ≠ 0 := by simpa using t0
        rw [div_pow, ← map_pow, hr', ey]; simp; field_simp)
      (by
        rintro ⟨h, hh⟩
        simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, placeValueRingHom_apply, n, placeValue_const p3, Polynomial.map_one, map_zero, zero_mul, zero_sub, neg_one_mul] at hh
        have u := (separable_prod_X_sub_C_iff.2 ai).squarefree h (by rw [← hh]; simp)
        have := natDegree_eq_zero_of_isUnit (u.mul u)
        rw [← hh, natDegree_neg, natDegree_finsetProd_X_sub_C_eq_card] at this
        simp at this)
      (by
        rw [← xy]
        refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (subset_adjoin _ _ (by simp)) (div_mem (subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _))))
          (adjoin_le_iff.2 (Set.pair_subset (subset_adjoin _ _ (by simp)) ?_))
        simpa only [div_mul_cancel₀ _ r0, SetLike.mem_coe] using mul_mem (subset_adjoin X.Ω {x, y / algebraMap _ _ r} (.inr rfl)) (IntermediateField.algebraMap_mem _ r))
      gs (γ _).2 (p1 _) (τ := ι * Φ (e (.last _))) (κ := κ * K (e (.last _)))
      ⟨fun c => (congrArg ι (o.1 c)).trans (he _ ▸ ov.1 _), fun d z => (congrArg ι (o.2.1 d z)).trans (ov.2.1 _ _), by simp⟩
      ((congrArg ι (fz _ _ (by simp))).trans i1)
      (by
        show ι (Φ _ _) = _
        rw [map_div₀, fz _ _ (by simp), o.1, he, p5 r hr', map_div₀, ov.1, i2]; simp)
    refine ⟨_, r1 _ Q T p x⁻¹ ι κ hp pro un (inv_mem hx) (by
      rw [← rk, le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ x))) (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ x⁻¹)))]) ⟨ov.1, ov.2.1, by simp [i1]⟩ hy
      (Qb p) _ _ _ R (rs_ev_of_pl p3) e2 ⟨?_, 0, by simp, t⁻¹, by simp, by simpa using t0.symm, (place_ev_zero p3).trans n.symm, (ic _ p3).mono ?_⟩ (liesOverGaussPoint_inv gs), fun l d hd => ?_⟩
    · simpa [or_imp, forall_and, -Fin.reduceLast] using And.intro m fun i => (map_inv₀ X.c (a i) ▸ c_mem_valuationSubring p3 _ : (X.c (a i))⁻¹ ∈ V _)
    · intro b hb
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_image, Set.image_insert_eq] at hb
      obtain ⟨rfl | rfl | ⟨_, ⟨i, -, rfl⟩, rfl⟩, h⟩ := hb
      exacts [⟨0, map_zero _⟩, (h rfl).elim, ⟨_, map_inv₀ X.c (a i)⟩]
    · have := iv _ Q T p x ι κ hp pro un hx rk o1 hy l (K (e (.last _)) d)
      rw [← MulAut.mul_apply, hq d hd] at this
      exact (inv_eq_iff_eq_inv.2 this).symm.trans (by simp)
end ProPGrothendieck.MarkedSurfaceGroups
