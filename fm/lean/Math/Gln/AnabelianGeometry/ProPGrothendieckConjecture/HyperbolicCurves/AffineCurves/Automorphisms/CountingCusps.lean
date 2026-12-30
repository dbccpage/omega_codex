import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FieldOfCovering

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q}
  {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)} {A : Cu X Q} {k : ProPGrothendieck.Ge M →* Q}
  (hp : p ≠ 2) (G : IsProPCurveGroup p C k) (hJ : A.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A.J A.π .refl k)
include hp G hJ hI
theorem exists_mc_of_normal_of_cusp (o : IsOpen (O : Set Q)) [O.Normal] (cs : ∃ V, A.IsCuspPlace V) : ∃ (g n : ℕ) (a b : Fin g → Q) (y : Fin (n + 1) → Q), A.IsCuspMarking O a b y := by
  classical
  have := G.1.2.2.2.1
  obtain ⟨-, -, hP⟩ := compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)
  obtain ⟨L, ML, cL, hL, hO, eL⟩ := mk_fld hJ hI G o
  have := cL.2.2.2.1
  have := isGalois_of_isAlgebraic_ambient (L := L)
  have : IsAlgClosure L X.Ω := ⟨inferInstance, inferInstance⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  obtain ⟨g, gn⟩ := exists_genus_of_curve cL
  obtain ⟨ρ, ρc, hρ, ρs⟩ : ∃ ρ : (X.Ω ≃ₐ[L] X.Ω) →* ProPGrothendieck.Ge M, Continuous ρ ∧ (∀ t x, (ρ t).1 x = t x) ∧ ∀ s : ProPGrothendieck.Ge M, (∀ x ∈ L, s.1 x = x) → s ∈ ρ.range := by
    obtain ⟨ρ, ρc, hρ, ρs⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup ML
    refine ⟨ρ.comp (geometricGroupEquiv₂ L).toMonoidHom, ρc.comp (continuous_geometricGroupEquiv L), fun t => hρ _, fun s h => ?_⟩
    obtain ⟨u, rfl⟩ := ρs s h
    exact ⟨u.1, rfl⟩
  have hr : ρ.range = O.comap k := le_antisymm (by
    rintro _ ⟨γ, rfl⟩
    exact (hL _).2 fun z m => (hρ γ z).trans (γ.commutes ⟨z, m⟩)) fun u m => ρs u ((hL u).1 m)
  have hm : ∀ γ, (k.comp ρ) γ ∈ O := fun γ => hr.le ⟨γ, rfl⟩
  obtain ⟨r, re⟩ : ∃ r : (X.Ω ≃ₐ[L] X.Ω) →* O, ∀ γ, (r γ).1 = k (ρ γ) := ⟨(k.comp ρ).codRestrict O hm, fun _ => rfl⟩
  have rc : Continuous r := continuous_induced_rng.2 ((G.2.1.comp ρc).congr fun γ => (re γ).symm)
  have rs : Function.Surjective r := fun v => by
    obtain ⟨u, e⟩ := G.2.2.1 v.1
    obtain ⟨γ, rfl⟩ := hr.ge (show k u ∈ O from e ▸ v.2)
    exact ⟨γ, Subtype.ext ((re γ).trans e)⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place (Qb p) L), ∀ b (V : X.ValuationRings), V.comap (algebraMap L _) = b.1 → (b ∈ S ↔ A.IsCuspPlace V) := by
    have f : {b : Place (Qb p) L | ∃ V : X.ValuationRings, V.comap (algebraMap L _) = b.1 ∧ A.IsCuspPlace V}.Finite :=
      (mk_fin ML gn G.1.2.2.2.2).subset fun b ⟨V, e, c⟩ => ⟨V, e, mk_inc hJ hI G c⟩
    refine ⟨f.toFinset, fun b V e => f.mem_toFinset.trans ⟨fun ⟨W, e', c⟩ => ?_, fun c => ⟨V, e, c⟩⟩⟩
    obtain ⟨s, m, rfl⟩ := (comap_eq_comap_iff_exists_smul_eq W V).1 (e.trans e'.symm)
    exact mk_cs c ((hO s).2 m).1
  have gr : CurveSurfaceGroup.Grp p S r := by
    refine ⟨rc, rs, fun γ => (level_quotient_eq_one_iff_forall_open_normal hP k G.2.2.1 ρ ρc (fun a b e => AlgEquiv.ext fun z => by rw [← hρ, e, hρ]) o hr
      {δ | ∃ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W ∧ ¬ A.IsCuspPlace W ∧ ∀ z, z ∈ W ↔ δ.1 z ∈ W} ?_ ?_ _ (fun v => Iff.rfl) r rc re rs (.id O) continuous_id Function.surjective_id ?_ γ).trans ?_⟩
    · rintro δ ⟨W, v, n, h⟩ c
      refine ⟨(algEquivMulEquivFixing X M c.1).1 • W, Pl_smul_valuationSubring v _, fun a => n ?_, fun z => mem_smul_valuationSubring_iff_inv_apply_mem.trans ((h _).trans apply_mem_smul_valuationSubring_iff.symm)⟩
      simpa using mk_cs a (inv_mem (hJ.ge (algEquivMulEquivFixing X M c.1).2))
    · refine fun U h1 h2 h3 h4 => G.2.2.2.le.trans (sInf_le ⟨h1, h2, h3, fun W v m δ h =>
        h4 δ ⟨W, Pl_Qb_iff_Pl_padic.1 v, fun c => m (mk_inc hJ hI G c), (inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) _).1 h⟩ ?_⟩)
      exact G.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 W v m δ h)
    · refine le_antisymm (fun v (e : v = 1) => e ▸ one_mem _) (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (isClosed_singleton (x := (1 : O))))
      rintro v ⟨δ, ⟨W, w, n, h⟩, e⟩
      exact Subtype.ext (e.symm.trans ((not_cusp_iff_stabilizer_trivial hJ hI w).1 n δ h))
    · refine forall₄_congr fun U _ _ _ => imp_congr_left ⟨fun h b W δ n i => h δ ⟨W, (pl_iff_exists_place_comap_eq₂ W).2 ⟨b, i.1⟩, mt (hS b W i.1).2 n, fun z => ?_⟩, fun h δ ⟨W, v, n, i⟩ => ?_⟩
      · rw [hρ]
        exact i.2 z
      · obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W).1 v
        exact h b W δ (mt (hS b W e).1 n) ⟨e, fun z => by rw [← hρ]; exact i z⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := by
    obtain ⟨V, c⟩ := cs
    obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) V).1 c.1
    exact Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem ((hS b V e).2 c))
  obtain ⟨b, bi, hb⟩ : ∃ b : Fin (n + 1) → Place (Qb p) L, Function.Injective b ∧ ∀ V, V ∈ S ↔ ∃ c, b c = V :=
    ⟨fun c => (Finset.equivFinOfCardEq hn).symm c, Subtype.val_injective.comp (Equiv.injective _),
      fun W => ⟨fun m => ⟨Finset.equivFinOfCardEq hn ⟨W, m⟩, by simp⟩, by rintro ⟨c, rfl⟩; exact Subtype.prop _⟩⟩
  have gn' := gn
  obtain ⟨_, _, _, rfl⟩ := gn'
  choose V hV using fun c => (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) L X.Ω X.ζ (b c) X.ep).1
  choose γ hγ using fun c => ((CurveSurfaceGroup.curveGroupExists_holds p (Qb p) L X.Ω S).2.2 O r gr).2 X.ζ X.ep (b c) (V c) (hV c)
  obtain ⟨-, α, β, y, cj, pre, -⟩ := CurveSurfaceGroup.curveGroupMarkedType_holds p hp L X.Ω O r S X.ζ _ b (fun c => r (γ c)) gr X.ep ⟨bi, hb, fun c => ⟨_, ⟨_, hγ c⟩, IsConj.refl _⟩⟩
  have : ∀ c, ∃ (W : X.ValuationRings) (δ : _), CurveSurfaceGroup.NuO p X.ζ (b c) W δ ∧ r δ = y c := fun c => by
    obtain ⟨u, e⟩ := isConj_iff.1 (cj c)
    obtain ⟨η, rfl⟩ := rs u
    exact ⟨_, _, mk_nu (hγ c) η, by rw [map_mul, map_mul, map_inv, e]⟩
  choose W δ hδ e using this
  refine ⟨_, n, _, _, _, mk_pre o (exists_index_openSubgroup_eq_pow_of_proP Fact.out hP) pre, ⟨L, eL, gn⟩, W, fun c => (algEquivMulEquivFixing X L (δ c)).1, fun c => ⟨(hS _ _ (hδ c).1.1).1 ((hb _).2 ⟨c, rfl⟩),
    eL ▸ (cg_iff_nuO gn (hδ c).1.1 _ _ fun _ => rfl).2 (hδ c), ?_⟩, fun U c => ?_⟩
  · rw [← e, re]
    exact (mk_pi hJ hI fun z => (hρ _ z).symm).2
  · obtain ⟨d, hd⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) U).1 c.1
    obtain ⟨j, rfl⟩ := (hb d).1 ((hS d U hd).2 c)
    simp only [hO, ← comap_eq_comap_iff_exists_smul_eq, hd, (hδ _).1.1]
    exact ⟨j, rfl, fun i h => bi (Subtype.ext h.symm)⟩
omit [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem mk_cnt {P : Type} [CommGroup P] [Finite P] (φ : Q →* P) (lc : IsLocallyConstant φ) (su : Function.Surjective φ) (le : O ≤ φ.ker) {e : ℕ} (e0 : 0 < e) (he : ∀ a : P, a ^ e = 1)
    {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (h : A.IsCuspMarking O a b y) : Nat.card P ≤ e * (n + 1) := by
  obtain ⟨-, -, V, _, c, u⟩ := h
  replace c := (c 0).1
  obtain ⟨w, hw⟩ := image_inertia_procyclic hp G c.1
  have : ∀ z : P ⧸ Subgroup.zpowers (φ w), ∃ s ∈ A.J, z = φ (A.π s) := fun z => by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨v, rfl⟩ := (su.comp G.2.2.1) z
    have := mk_pi hJ hI (s := (algEquivMulEquivFixing X M v.1).1) (u := v) fun _ => rfl
    exact ⟨_, this.1, by rw [this.2]; rfl⟩
  choose s m hs using this
  choose j t ht e using fun z => (u _ (mk_cs c (m z))).exists
  have ji : Function.Injective j := fun z z' h => by
    have m1 := mul_mem (inv_mem (m z)) (ht z).1
    have m2 := mul_mem (inv_mem (ht z').1) (m z')
    obtain ⟨v, h1, h2⟩ := hI _ (mul_mem m1 m2)
    have st : ((s z)⁻¹ * t z * ((t z')⁻¹ * s z')) • V 0 = V 0 := by
      rw [mul_smul, mul_smul, mul_smul, ← e z', inv_smul_smul, ← h, e, inv_smul_smul]
    have := (show IsClosed (φ ⁻¹' Subgroup.zpowers (φ w)) from ⟨lc (Subgroup.zpowers (φ w))ᶜ⟩).closure_subset_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨i, by simp⟩)
      (hw v fun x => (smul_valuationSubring_eq_iff₂.1 st x).symm.trans (iff_of_eq (congrArg (· ∈ V 0) (h1 x))))
    rw [h2, A.mp.mul _ m1 _ m2, A.mp.mul _ (inv_mem (m z)) _ (ht z).1, A.mp.mul _ (inv_mem (ht z').1) _ (m z'), mk_inv (m z), mk_inv (ht z').1] at this
    rw [hs z, hs z', QuotientGroup.eq]
    simpa [show φ _ = 1 from le (ht z).2, show φ _ = 1 from le (ht z').2] using this
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (φ w)), mul_comm, Nat.card_zpowers]
  exact Nat.mul_le_mul (orderOf_le_of_pow_eq_one e0 (he _)) (by simpa using Nat.card_le_card_of_injective j ji)
omit hp G hJ hI
theorem mk_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) : MarkingStatement := by
  classical
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  have pp : p.Prime := Fact.out
  have fr := ((hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p X hp Q A tg).2.2.2 na cs).2
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg
  obtain ⟨_, -, _, -, ab⟩ := na
  obtain ⟨_, _, -, lf⟩ := decompositionGroups_statement_holds p X hp M C Q k G ⟨_, _, ab⟩
  obtain ⟨V, L₀, Y, k', _, -, ⟨-, gq, -, hV⟩, -⟩ := lf ⊤
  obtain ⟨v, v1⟩ : ∃ v : V.toSubgroup, v.1 ≠ 1 := by
    obtain ⟨r, x, -, -, -, z, -, h⟩ := fr V.toOpenSubgroup
    obtain ⟨t, ⟨-, ht⟩, -⟩ := h _ CurveSurfaceGroup.as_zmodp fun _ => .ofAdd 1
    refine ⟨z 0, fun e => ?_⟩
    have := congrFun ht 0
    rw [Function.comp_apply, show z 0 = 1 from Subtype.ext e, map_one] at this
    exact zero_ne_one (α := ZMod p) this
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := v.1)) v1.symm
  obtain ⟨r₀, _, r1, -, -, z, -, h⟩ := fr ⊤
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ pp.ne_zero⟩
  have cd : Nat.card (Multiplicative (Fin (r₀ + 1) → ZMod (p ^ 2))) = p ^ (2 * (r₀ + 1)) := by simp [pow_mul]
  obtain ⟨t, ⟨lc, ht⟩, -⟩ := h _ (IsPGroup.of_card cd) fun i => .ofAdd (Pi.single i 1)
  let φ := t.comp ((MonoidHom.id Q).codRestrict _ fun _ => trivial)
  have lφ : IsLocallyConstant φ := lc.comp_continuous (continuous_id.subtype_mk fun _ => trivial)
  have su : Function.Surjective φ := fun w => by
    have : w = ∏ i, φ (z i) ^ (w.toAdd i).val := by
      have : ∀ i, φ (z i) = .ofAdd (Pi.single i 1) := congrFun ht
      apply Multiplicative.toAdd.injective
      ext j
      simp [this, toAdd_prod, Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]
    rw [this]
    exact prod_mem (S := φ.range) fun i _ => φ.range.pow_mem ⟨_, rfl⟩ _
  refine ⟨V.toOpenSubgroup ⊓ U.toOpenSubgroup ⊓ ⟨φ.ker, lφ {1}⟩, fun O le r x ch _ f => ?_⟩
  have : O.Normal := ⟨fun u m q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 m⟩
  obtain ⟨g, n, a, b, y, mc⟩ := exists_mc_of_normal_of_cusp hp G hJ hI f.1 cs
  refine ⟨g, n, a, b, y, ?_, by have := mk_rk mc.1.1 f; omega, ?_, mc⟩
  · obtain ⟨L, -, -, hL, -, eL⟩ := mk_fld hJ hI G f.1
    obtain ⟨L', e, gn⟩ := mc.2.1
    obtain rfl : L' = L := SetLike.coe_injective (e.trans eL.symm)
    have := gq.1.2.2.2.1
    refine (mk_gen (fun w m => e.ge fun s hs => ?_) (gn_of_gq gq) gn Y.sf.1).resolve_right fun l => ?_
    · obtain ⟨u, h1, h2⟩ := hI s hs.1
      exact (h1 w).trans ((hV u).1.1 (h2 ▸ (le hs.2).1.1) w m)
    · obtain ⟨u, hu⟩ := G.2.2.1 v.1
      exact hU (le ((hL u).2 fun w m => (hV u).1.1 (hu ▸ v.2) w (l m))).1.2 hu
  · have := mk_cnt hp G hJ hI φ lφ su (fun u m => (le m).2) (pow_pos pp.pos 2) (fun w => by
      apply Multiplicative.toAdd.injective
      ext j
      rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rfl) mc
    rw [cd] at this
    have h4 := (Nat.pow_le_pow_right pp.pos (show 2 + 2 ≤ 2 * (r₀ + 1) by omega)).trans this
    rw [pow_add] at h4
    have h5 := Nat.le_of_mul_le_mul_left h4 (pow_pos pp.pos 2)
    have h6 : 3 ≤ p := by have := pp.two_le; omega
    have := Nat.pow_le_pow_left h6 2
    omega
end ProPGrothendieck.HyperbolicCurves
