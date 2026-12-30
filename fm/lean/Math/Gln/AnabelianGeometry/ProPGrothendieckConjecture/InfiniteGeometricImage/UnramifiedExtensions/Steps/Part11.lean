import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.MultiplierUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR ProPGrothendieck.SO.M Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
set_option maxHeartbeats 400000 in
theorem unramified_extension_step_of_frame_criterion {𝒜} (k0 : K0 𝒜) (ka : LevelMultipliersFinite 𝒜) (kl : FrameOfLevel 𝒜) (kw : FrameCriterion 𝒜) (sg : DeepFamiliesGiveCut) (nf : M.FamilyOfFiniteOrbit) (lv : M.ExistsDeepLevels₂) (hx : M.MarkExponentIsMultiplier) (a1 : M.A1) (a3 : M.A3) : SN' 𝒜 := by
  intro p _ M E _ _ _ _ _ j κ Γ ar u cu bY inf
  obtain ⟨cj, ij, hκ, nΓ, cΓ, X, _, _, _, _, _, π, cπ, hk⟩ := k0 p _ E j κ Γ M.Y.odd ar
  have kc : ∀ e, Continuous (κ e) := fun e => (bY e).choose_spec.1
  have kq : IsStableUnderAction κ (⋃₀ MarkedSurfaceGroups.In M.x) := fun e => MarkedSurfaceGroups.map_mem_sUnion_In_of_By M (bY e).choose_spec
  have cκ : Continuous fun z : E × M.Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun y => ij (by rw [hκ]; simp)
  have u1 : ∀ e q, κ e = MulAut.conj q → u e = 1 := fun e q m => MarkedSurfaceGroups.actsOnSecondHomologyBy_scalar_unique (τ := fun _ => q) ⟨kc e, fun c => by simp [m, (M.lop c).2]⟩ (bY e).choose_spec
  have fo := ka p _ E j κ Γ M.Y.odd ar u cu (sup_le (by rintro _ ⟨q, rfl⟩; exact u1 _ q (kj q)) fun e m => u1 e 1 (m.trans (map_one _).symm))
  have jG : ∀ q, j q ∈ u.ker ⊓ Γ := fun q => ⟨u1 _ q (kj q), (hk.ge ⟨q, rfl⟩).2⟩
  obtain ⟨rf, N₀, lv⟩ := lv p M
  obtain ⟨l₀, α₀, cr₀, a₀, i₀⟩ : ∃ (l : SO.M.MarkedLevel M) (α : E →* MulAut l.Y.Q), MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ (∀ e, Continuous (α e) ∧ ∀ c, l.In (κ e) c ↔ c = α e) ∧ HasInfiniteOuterImage α Γ := by
    by_contra z
    obtain ⟨N₁, a1⟩ := a1 p M
    have i := relIndex_ker_inf_eq_zero M.Y.odd fo ((Subgroup.relIndex_comap ..).trans inf)
    have b1 : ∀ e : (u.ker ⊓ Γ :), ∃ τ, M.RaisesMarksToPower (κ e) 1 τ := fun e => (show u e = 1 from e.2.1) ▸ bY e
    have lG : u.ker ⊓ Γ ≤ Γ := inf_le_right
    have : CompactSpace (u.ker ⊓ Γ :) := isCompact_iff_compactSpace.1 ((isClosed_eq cu continuous_const).inter cΓ).isCompact
    generalize u.ker ⊓ Γ = G at *
    refine a3 p M G X (j.codRestrict G jG) (κ.comp G.subtype) (π.comp G.subtype) (cj.subtype_mk _) (fun _ _ e => ij (congrArg Subtype.val e)) (cπ.comp continuous_subtype_val)
      (SetLike.ext fun e => ⟨fun m => (hk.le ⟨m, lG e.2⟩).imp fun _ => Subtype.ext, fun ⟨q, m⟩ => (hk.ge ⟨q, congrArg Subtype.val m⟩).1⟩) (fun e q => Subtype.ext (hκ e q)) b1 (fun N => ?_) ?_
    · obtain ⟨O, le, cr⟩ := exists_characteristic_level_le M.mk' M.pro (N ⊓ N₀ ⊓ N₁)
      obtain ⟨l, rfl⟩ := lv O fun y m => (le m).1.2
      have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
      obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
      have fi : ((MulAut.conj.range.comap α).subgroupOf G).FiniteIndex := ⟨fun w => z ⟨l, α, cr, ha, by rw [HasInfiniteOuterImage, ← Subgroup.relIndex_comap]; exact Subgroup.relIndex_eq_zero_of_le_right lG w⟩⟩
      have cl : IsClosed {e : G | ∃ d : l.Y.Q, ∀ s : l.O.toSubgroup, l.q ⟨_, ko e _ s.2⟩ = d * l.q s * d⁻¹} := by
        convert isClosedMap_fst_of_compactSpace {w : G × l.Y.Q | ∀ s : l.O.toSubgroup, l.q ⟨_, ko w.1 _ s.2⟩ = w.2 * l.q s * w.2⁻¹} (by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun s => isClosed_eq (l.con.comp ((cκ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)).subtype_mk _)) (by fun_prop)) using 1
        exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨(e, d), w, rfl⟩, fun ⟨w, c, d⟩ => ⟨w.2, d ▸ c⟩⟩
      have ac : ∀ e (s : l.O.toSubgroup), l.q ⟨_, ko e _ s.2⟩ = α e (l.q s) := fun e s => ((ha e).2 _).2 rfl s _ rfl
      refine ⟨_, fun y m => (le m).1.1, ?_⟩
      filter_upwards [(((MulAut.conj.range.comap α).subgroupOf G).isOpen_of_isClosed_of_finiteIndex (by
        convert cl using 1
        exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨d, fun s => (ac _ s).trans (DFunLike.congr_fun w _).symm⟩, fun ⟨d, w⟩ => ⟨d, MulEquiv.ext (l.sur.forall.2 fun s => (w s).symm.trans (ac _ s))⟩⟩)).mem_nhds (one_mem _),
        isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun e y => y⁻¹ * κ e y ∈ l.O) fun y _ => (l.O.isOpen.preimage (continuous_snd.inv.mul (cκ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))).mem_nhds (by simp)] with e ⟨d, w⟩ c
      exact a1 l (fun y m => (le m).2) _ _ d (b1 e).choose_spec (c · trivial) (((ha e).2 _).2 (congrArg _ w))
    rwa [MonoidHom.range_comp, Subgroup.range_subtype, ← Subgroup.relIndex_comap]
  have act : ∀ l : SO.M.MarkedLevel M, l.O ≤ l₀.O → MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → ∃ α : E →* MulAut l.Y.Q, (∀ e c, l.In (κ e) c ↔ c = α e) ∧ (∀ e, HasMultiplier₂ (α e) (u e)) ∧ HasInfiniteOuterImage α Γ := fun l le cr => by
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
    obtain ⟨α, ha⟩ := exists_action_on_level₂ l kc kq ko
    refine ⟨α, fun e => (ha e).2, fun e => ⟨(ha e).1, hx p M l _ _ _ _ (bY e).choose_spec (fun y => ⟨fun m => by simpa using ko e⁻¹ _ m, ko e y⟩) (((ha e).2 _).2 rfl)⟩, ?_⟩
    rw [HasInfiniteOuterImage, ← Subgroup.relIndex_comap] at i₀ ⊢
    exact Subgroup.relIndex_eq_zero_of_le_left (comap_conj_range_le_of_deeper_level l₀ l le ko (fun e => ((a₀ e).2 _).2 rfl) fun e => ((ha e).2 _).2 rfl) i₀
  by_cases z : ∃ N₂ : OpenNormalSubgroup M.Q, ∀ l : SO.M.MarkedLevel M, l.O ≤ N₂ → MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → ¬ NoFiniteCyclicOrbitOnLevel j l
  · obtain ⟨N₂, z⟩ := z
    refine .inl (sg p M E κ u cκ cu (by rintro _ ⟨q, rfl⟩; exact ⟨_, kj q⟩) bY fun N => ?_)
    obtain ⟨O, le, cr⟩ := exists_characteristic_level_le M.mk' M.pro (N ⊓ N₀ ⊓ (l₀.O ⊓ N₂))
    obtain ⟨l, rfl⟩ := lv O fun y m => (le m).1.2
    obtain ⟨α, a, hu, i⟩ := act l (fun y m => (le m).2.1) cr
    obtain ⟨S, s1, s2, s3, s4⟩ := exists_invariant_orthogonal_family₂ cκ (fun e => cr.2 _ (kc e)) a ij hκ nf cΓ cu (fun q _ => jG q) fo hu i (z l (fun y m => (le m).2.2) cr)
    exact ⟨l, fun y m => (le m).1.1, cr, S, s1, s2, s3, by rintro _ ⟨e, rfl⟩ s t w m; exact (a e _).2 rfl s t w ▸ s4 e _ m⟩
  have key : ∀ N : OpenNormalSubgroup M.Q, ∃ l : SO.M.MarkedLevel M, l.O ≤ N ∧ (∃ e, ¬ IsOfFinOrder (u e)) ∧ ∀ f : l.Y.Q →* Multiplicative ℤ_[p], Continuous f → (∀ᶠ e in 𝓝 1, ∀ s t : l.O.toSubgroup, t.1 = κ e s → f (l.q t) = f (l.q s)) → f = 1 := fun N => by
    simp only [not_exists, not_forall, not_not] at z
    obtain ⟨l, le, cr, nl⟩ := z (N ⊓ l₀.O)
    obtain ⟨α, a, hu, i⟩ := act l (fun y m => (le m).2) cr
    obtain ⟨R, E₁, _, _, _, _, _, m, j1, κ1, Γ1, om, ar1, i1, km, -⟩ := kl p _ E j κ Γ M.Y.odd ar _ _ (Set.mem_singleton p) rf kq l α cr a i
    obtain ⟨-, i2, h1, -⟩ := k0 p _ E₁ j1 κ1 Γ1 M.Y.odd ar1
    obtain ⟨⟨e, v, b, d⟩, w⟩ := kw p l.Y E₁ j1 κ1 Γ1 ar1 i1 fun x o V => by
      obtain ⟨_, ⟨e, he, rfl⟩, c, s, v⟩ := nl x o ⟨(V.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage om.continuous)⟩
      exact ⟨_, he, fun q w => v q (by rw [← h1, km, Subgroup.mem_map_iff_mem i2] at w; exact (a _ _).1 ((inducesOnLevel_iff ij hκ _ _).1 s) ▸ w)⟩
    obtain ⟨e, rfl⟩ := om.surjective e
    refine ⟨l, fun y m => (le m).1, ⟨e, multiplier_unique (km e ▸ b) (hu e) ▸ d⟩, fun f c o => w f c ?_⟩
    rw [← map_one m, ← om.map_nhds_eq, eventually_map]
    exact ((continuous_subtype_val.tendsto' (1 : R.toSubgroup) 1 rfl).eventually o).mono fun e o => l.sur.forall.2 fun s => by
      rw [km, ← (a _ _).2 rfl s ⟨_, cr.2 _ (kc _) _ s.2⟩ rfl]; exact o _ _ rfl
  refine .inr ⟨(key N₀).elim fun _ h => h.2.1, fun O f o h v => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o O.one_mem
  obtain ⟨l, le, i, w⟩ := key N
  obtain ⟨e, e1, e2⟩ := exists_not_isOfFinOrder_of_eventually i v
  have lO : ∀ y ∈ l.O, y ∈ O := fun y m => hN (le m)
  let φ : O →* Multiplicative ℤ_[p] := .mk' (fun s => ofAdd (f s)) fun s t => h.2.2 _ s.2 _ t.2
  have := l.O.toSubgroup.quotient_finite_of_isOpen l.O.isOpen
  have cs : ∀ y ∈ l.O, y ∈ ⋃₀ MarkedSurfaceGroups.In M.x → f y = 0 := by
    rintro y m ⟨_, rfl | ⟨c, q, rfl⟩, s⟩
    · exact s ▸ congrArg toAdd φ.map_one
    obtain ⟨τ, -, b⟩ := bY e
    have st : ∀ g : M.Q, ∃ g' : M.Q, f (g⁻¹ * y * g) = u e * f (g'⁻¹ * y * g') := fun g => by
      obtain ⟨ε, c1, c2, c3⟩ := AbsoluteGrothendieck.MarkedGraphOfGroups.padicPower_conj (κ e (g⁻¹ * q) * τ c * q⁻¹) (SurfaceGraphMultiplier.as_ex M.pro (MulAut.conj (q * (τ c)⁻¹ * κ e q⁻¹) * κ e).toMonoidHom (by have := kc e; show Continuous fun z => _ * κ e z * _; fun_prop) (u := u e)
        (by simpa [b c, mul_assoc] using AbsoluteGrothendieck.MarkedGraphOfGroups.padicPower_conj q ⟨M.u c, (M.lop c).1, (M.lop c).2, rfl⟩) s)
      have n := lO _ (l.O.isNormal'.conj_mem y m (κ e (g⁻¹ * q) * τ c * q⁻¹))
      have := (SurfaceGraphMultiplier.as_all (P := fun z => ε (ofAdd z) ∈ O ∧ f (ε (ofAdd z)) = z * f (ε (ofAdd 1))) (((O.isClosed_of_isOpen o).preimage c1).inter (isClosed_eq (h.1.comp c1) (by fun_prop))) ⟨by simp, by simpa using show f 1 = 0 from congrArg toAdd φ.map_one⟩
        (fun z a => by rw [ofAdd_add, map_mul, h.2.2 _ a.1 _ (c2 ▸ n), a.2, add_one_mul]; exact ⟨mul_mem a.1 (c2 ▸ n), rfl⟩) (u e)).2
      exact ⟨(κ e (g⁻¹ * q) * τ c * q⁻¹)⁻¹, by rw [inv_inv, ← c2, ← this, c3, ← congrFun e1 (g⁻¹ * y * g)]; simp [mul_assoc]⟩
    choose σ hσ using st
    have it : ∀ n : ℕ, f y = u e ^ n * f ((σ^[n] 1)⁻¹ * y * σ^[n] 1) := fun n => n.rec (by simp) fun n o => by rw [o, hσ, pow_succ, Function.iterate_succ_apply', mul_assoc (_ ^ n : ℤ_[p])]
    obtain ⟨n, n', ne, t⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (σ^[n] 1 : M.Q ⧸ l.O.toSubgroup)
    have := congrArg toAdd ((mul_right_comm (φ ⟨_, lO _ (QuotientGroup.eq.1 t)⟩⁻¹) (φ ⟨_, lO _ (l.O.isNormal'.conj_mem' y m (σ^[n] 1))⟩) (φ ⟨_, lO _ (QuotientGroup.eq.1 t)⟩)).trans (by rw [← map_mul, inv_mul_cancel, map_one, one_mul]))
    rw [← map_mul, ← map_mul] at this
    replace this : f ((σ^[n'] 1)⁻¹ * y * σ^[n'] 1) = f ((σ^[n] 1)⁻¹ * y * σ^[n] 1) := (congrArg f (by simp [mul_assoc])).trans this
    by_contra y0
    exact ne (injective_pow_iff_not_isOfFinOrder.2 e2 (Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul (it n ▸ y0)) (by simpa [this] using (it n).symm.trans (it n')))))
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have c : Continuous (φ.comp (Subgroup.inclusion lO)) := h.1.comp continuous_subtype_val
  obtain ⟨t, t1, t2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q _ l.con l.sur c fun s o => ProPGrothendieck.ProSigmaSurfaceGroups.primeSetResidualKernel_le_ker_padic (.id _) continuous_id (klA (J := {1}) _ c (fun y j => cs _ y.2 j) (l.ker.le o))
  obtain rfl := w t t1 (v.mono fun e o s s' b => (t2 _).trans ((congrArg f b).trans ((congrFun o _).trans (t2 s).symm)))
  refine funext fun y => (em _).elim (fun m => ?_) (h.2.1 y)
  show φ ⟨y, m⟩ = 1
  simpa [l.O.toSubgroup.index_ne_zero_of_finite] using congrArg toAdd ((t2 ⟨_, l.O.toSubgroup.pow_index_mem y⟩).trans (map_pow φ ⟨y, m⟩ _))
end ProPGrothendieck.SO.W
