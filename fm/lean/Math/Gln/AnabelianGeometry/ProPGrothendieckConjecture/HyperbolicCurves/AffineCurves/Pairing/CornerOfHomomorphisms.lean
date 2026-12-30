import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.SumOfLocalTerms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {X : ClosedCurveField p}
omit [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem is_down (A : Cu X Q) (tg : A.IsProPGroupOfCurve₂) (O : OpenSubgroup Q) {l : X.Au → ℂ_[p]} (r : IsUnramifiedContinuousRep X A.t A.B (co_sub A.mp O.toSubgroup) fun s => !![1, l s; 0, 1])
    (i : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ co_sub A.mp O.toSubgroup, s • V = V → l s = 0) : ∃ m, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m ∧ ∀ s ∈ co_sub A.mp O.toSubgroup, m (A.π s) = l s := by
  classical
  obtain ⟨M, C, k, g, hJ, id⟩ := tg
  have := g.1.2.2.2.1
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  replace hι : ∀ u x, ι u x = u.1 x := hι
  have iJ : ∀ u, ι u ∈ A.J := fun u => hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x hx => (hι u x).trans (u.1.commutes ⟨x, hx⟩)
  have up : ∀ s ∈ A.J, ∃ u, ι u = s ∧ k u = A.π s := fun s hs => (id s hs).imp fun u h => ⟨AlgEquiv.ext fun x => (hι u x).trans (h.1 x).symm, h.2⟩
  have pk : ∀ u, A.π (ι u) = k u := fun u => by
    obtain ⟨v, hv, ev⟩ := up _ (iJ u)
    rw [← ev, show v = u from Subtype.ext (AlgEquiv.ext fun x => by rw [← hι, ← hι, hv])]
  have mO : ∀ u : O.toSubgroup.comap k, ι u.1 ∈ co_sub A.mp O.toSubgroup := fun u => ⟨iJ _, pk _ ▸ u.2⟩
  let T : O.toSubgroup.comap k → ℂ_[p] := fun u => l (ι u.1)
  have h : ∀ a b, T (a * b) = T a + T b := fun a b => by simpa [T] using (cocycle_of_rc_affine (ψ := fun _ => 1) r (mO a) (mO b)).2
  have c : Continuous T := fz_con h (Tendsto.comp (show Tendsto l (automorphismGermFilter X) (𝓝 0) by simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_germFilter_one_of_rc r) 0) 1)
    (tι.comp (continuous_subtype_val.tendsto' _ _ rfl)))
  have := compactSpace_Ge M
  have o : IsOpen (O.toSubgroup.comap k : Set (ProPGrothendieck.Ge M)) := O.isOpen.preimage g.2.1
  have : CompactSpace (O.toSubgroup.comap k) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨N, n, -, ⟨a, ha⟩, lN⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M ⟨g.2.1, g.2.2.1, g.2.2.2.ge, g.2.2.2 ▸ normal_map_Nu M C p⟩ O O.isOpen O.one_mem
  have z : ∀ u, k u.1 = 1 → T u = 0 := fun u hu => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => by
    obtain ⟨U, n, o, j, r, b⟩ := fz_core (N := N.comap k) o ((N.index_comap_of_surjective g.2.2.1).trans ha) (fun _ x => lN x) h c e
    refine (b u (Subgroup.mem_sInf.1 (g.2.2.2.le hu) U ⟨n, o, j, fun V v hV s hs => r s fun x => ⟨?_, ?_⟩⟩)).le
    · have : k s = 1 := g.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V v hV s hs)
      simp [Subgroup.mem_comap, this]
    · replace v := Pl_Qb_iff_Pl_padic.1 v
      refine i (ι x • V) (Pl_smul_valuationSubring v _) _ (mO _) ?_
      rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, (smul_valuationSubring_eq_iff₂ (s := ι s) (W := V)).2 fun y => by
        rw [hι]; exact ((inertia_iff_decomposition v s.1).1 hs y).symm])
  let κ := k.subgroupComap O.toSubgroup
  have su : Function.Surjective κ := k.subgroupComap_surjective_of_surjective _ g.2.2.1
  have cκ : Continuous κ := (g.2.1.comp continuous_subtype_val).subtype_mk _
  have e : ∀ u, T (Function.surjInv su (κ u)) = T u := fun u => by
    have := h u (u⁻¹ * Function.surjInv su (κ u))
    rw [mul_inv_cancel_left, z (u⁻¹ * _) (congrArg Subtype.val (show κ _ = 1 by rw [map_mul, Function.surjInv_eq su, map_inv, inv_mul_cancel])), add_zero] at this
    exact this
  obtain ⟨m, hm⟩ : ∃ m : Q → ℂ_[p], ∀ u : O.toSubgroup, m u = T (Function.surjInv su u) := ⟨fun u => if h : u ∈ O.toSubgroup then T (Function.surjInv su ⟨u, h⟩) else 0, fun u => dif_pos u.2⟩
  have em : ∀ u, m (k u.1) = T u := fun u => (hm (κ u)).trans (e u)
  refine ⟨m, ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 ((cκ.isClosedMap.isQuotientMap cκ su).continuous_iff.2 (c.congr fun u => (em u).symm)), rfl,
    fun u hu v hv => ⟨by simp, ?_⟩⟩, fun s hs => ?_⟩
  · obtain ⟨u, rfl⟩ := g.2.2.1 u
    obtain ⟨v, rfl⟩ := g.2.2.1 v
    rw [← map_mul, em ⟨u, hu⟩, em ⟨v, hv⟩, Pi.one_apply, one_mul, ← h]
    exact em (⟨u, hu⟩ * ⟨v, hv⟩)
  · obtain ⟨u, rfl, b⟩ := up s hs.1
    rw [← b]
    exact em ⟨u, show k u ∈ O.toSubgroup from b ▸ hs.2⟩
omit [T2Space Q] in
theorem is_fr {O : Subgroup Q} {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (mk : IsSurfaceMarking p O a b y) (hy : ∀ k, y k ∈ O) {l l' : Q → ℂ_[p]} (zl : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (zl' : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l')
    (ly : l ∘ y = 0) (ly' : l' ∘ y = 0) : (l ∘ Sum.elim a b = l' ∘ Sum.elim a b → Set.EqOn l l' O) ∧
      ∃ e, HeisenbergCochainCondition O 1 l' l e ∧ ∑ k, e (y k) + sy (l ∘ Sum.elim a b) (l' ∘ Sum.elim a b) = 0 := by
  classical
  obtain ⟨⟨o, pr, z, hz, fr⟩, rl⟩ := mk
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have hU : isOneRelatorProPGroup p z 1 := ⟨map_one _, fun P _ _ hP a _ => fr P hP a⟩
  have hD := denseRange_freeGroup_lift_of_oneRelator (fun N oN _ => by
    obtain ⟨e, he⟩ := pr ⟨N.map O.subtype, o.isOpenMap_subtype_val _ oN⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans he))
    exact ⟨j, hj⟩) hU
  have un : ∀ {m : Q → ℂ_[p]} {A : O → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → Continuous A → (∀ u v, A (u * v) = A u + A v) → (∀ i, m (z i) = A (z i)) → ∀ u : O, m u = A u := fun {m A} zm cA hA e u =>
    sub_eq_zero.1 (norm_le_zero_iff.1 (norm_hom_le_of_norm_generators_le hD (A := fun u => m u - A u) ((continuousOn_iff_continuous_domRestrict.1 zm.2.1).sub cA)
      (fun u v => by
        rw [Subgroup.coe_mul, (zm.2.2.2 _ u.2 _ v.2).2, hA, Pi.one_apply]; ring) le_rfl (fun i => by simp [e]) u))
  refine ⟨fun e u hu => un zl (A := fun u => l' u) (continuousOn_iff_continuous_domRestrict.1 zl'.2.1) (fun u v => by simpa using (zl'.2.2.2 _ u.2 _ v.2).2) (fun i => ?_) ⟨u, hu⟩, ?_⟩
  · rw [← hz]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact congrFun e (.inl i)
      · rw [Fin.append_right]; exact congrFun e (.inr i)
    · rw [Fin.append_right]; exact (congrFun ly i.succ).trans (congrFun ly' i.succ).symm
  have hn : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨A, B, C, cA, cB, cC, e, m⟩ := exists_heisenberg_coordinates_on_generators hU hD hn (fun i => ⟨l (z i), l' (z i), 0⟩) (map_one _)
  have eA := un zl cA (fun u v => (m u v).1) fun i => congrArg heisenbergGroupOver.a (e i)
  have eB := un zl' cB (fun u v => (m u v).2.1) fun i => congrArg heisenbergGroupOver.b (e i)
  obtain ⟨E, hE⟩ : ∃ E : Q → ℂ_[p], ∀ u : O, E u = C u := ⟨fun u => if h : u ∈ O then C ⟨u, h⟩ else 0, fun u => dif_pos u.2⟩
  have E0 : ∀ i, E (Fin.append (Fin.append a b) (y ∘ .succ) i) = 0 ∧ Fin.append (Fin.append a b) (y ∘ .succ) i ∈ O := fun i => by
    rw [hz, hE]; exact ⟨(congrArg heisenbergGroupOver.c (e i)).symm, (z i).2⟩
  have E1 : ∀ i, E (Sum.elim a b i) = 0 ∧ Sum.elim a b i ∈ O := by
    rintro (i | i)
    · simpa only [Fin.append_left, Sum.elim_inl] using E0 (Fin.castAdd n (Fin.castAdd g i))
    · simpa only [Fin.append_left, Fin.append_right, Sum.elim_inr] using E0 (Fin.castAdd n (Fin.natAdd g i))
  have mE : ∀ u v : O, E (u * v) = E u + E v + l u * l' v := fun u v => by rw [← Subgroup.coe_mul, hE, hE, hE, eA, eB, (m u v).2.2]
  refine ⟨E, ⟨zl', (inv_one (G := Q → ℂ_[p])).symm ▸ zl, continuousOn_iff_continuous_domRestrict.2 (cC.congr fun u => (hE u).symm), fun u hu v hv => by simpa using mE ⟨u, hu⟩ ⟨v, hv⟩⟩, ?_⟩
  let f : O →* heisenbergGroupOver ℂ_[p] := MonoidHom.mk' (fun u => ⟨l u, l' u, E u⟩) fun u v => by
    simp [heisenberg_mul, mE, (zl.2.2.2 _ u.2 _ v.2).2, (zl'.2.2.2 _ u.2 _ v.2).2]
  let w : Ix g ⊕ Fin (n + 1) → O := Sum.elim (fun i => ⟨_, (E1 i).2⟩) fun k => ⟨_, hy k⟩
  have w1 : FreeGroup.lift w (surfaceRelationWord g (n + 1)) = 1 := O.subtype_injective (by rw [map_freeGroup_lift, lift_surfaceRelationWord, map_one]; exact rl)
  have := map_freeGroup_lift f w (surfaceRelationWord g (n + 1))
  rw [w1, map_one, show f ∘ w = Sum.elim (fun i => ⟨(l ∘ Sum.elim a b) i, (l' ∘ Sum.elim a b) i, 0⟩) fun k => ⟨0, (l' ∘ y) k, (E ∘ y) k⟩ from funext fun i => by
    rcases i with i | k
    · exact congrArg (heisenbergGroupOver.mk _ _) (E1 i).1
    · exact congrArg (heisenbergGroupOver.mk · _ _) (congrFun ly k), heisenberg_lift_surfaceRelationWord] at this
  exact (congrArg heisenbergGroupOver.c this).symm
end
theorem is_of (_hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (_we : ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) : ProPGrothendieck.HyperbolicCurves.IsotropyStatement₂ := by
  intro p _ X hp Q _ _ _ _ _ _ A O g n a b y tg _ mc
  obtain ⟨O, rfl⟩ : ∃ U : OpenSubgroup Q, U.toSubgroup = O := ⟨⟨O, mc.1.1.1⟩, rfl⟩
  have co := fun U => (co_holds p X hp A.t A.B A.J Q A.π A.mp U).2
  obtain ⟨L, -, hL, cL, tL, -⟩ := is_fld hp A O
  obtain ⟨mk, ⟨L0, e0, gn⟩, V, s, hV, -⟩ := id mc
  obtain rfl : L = L0 := SetLike.coe_injective (cL.trans e0.symm)
  have sm : ∀ k, s k ∈ co_sub A.mp O.toSubgroup := fun k => hL ▸ cL ▸ (hV k).2.1.1
  have hy : ∀ k, y k ∈ O := fun k => (hV k).2.2 ▸ (sm k).2
  refine ⟨fun ζ c c' e ⟨m, hm⟩ ne he z z' => ?_, ?_⟩
  · let U : Subgroup Q :=
      { carrier := {u | u ∈ O ∧ ζ.1 u = 1}
        one_mem' := ⟨one_mem _, he.1.2.2.1⟩
        mul_mem' := fun {u v} x y => ⟨mul_mem x.1 y.1, by rw [(he.1.2.2.2 u x.1 v y.1).1, x.2, y.2, mul_one]⟩
        inv_mem' := fun {u} x => ⟨inv_mem x.1, by
          have := (he.1.2.2.2 u x.1 _ (inv_mem x.1)).1
          rw [mul_inv_cancel, he.1.2.2.1, x.2, one_mul] at this
          exact this.symm⟩ }
    have o : IsOpen (U : Set Q) := U.isOpen_of_mem_nhds (g := 1) (by
      have := (he.1.1.continuousAt O.mem_nhds_one).eventually (((Polynomial.nthRootsFinset (p ^ m) (1 : ℂ_[p])).finite_toSet.sdiff (t := {1})).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 he.1.2.2.1)
      filter_upwards [this, O.mem_nhds_one] with u h k
      exact ⟨k, by_contra fun n => h ⟨(Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos m) _).2 (hm u k), n⟩⟩)
    have rs : ∀ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → (∀ u ∈ U, ψ u = 1) → A.bz ψ c = 0 → NodalCurveWithGroup.IsCharacterCocyclePair U 1 c ∧ A.bz 1 c = 0 := fun ψ c x k z =>
      have x' : NodalCurveWithGroup.IsCharacterCocyclePair U 1 c := ⟨continuousOn_const, x.2.1.mono fun _ h => h.1, rfl, fun u hu v hv => ⟨by simp, by rw [(x.2.2.2 u hu.1 v hv.1).2, k u hu]; rfl⟩⟩
      ⟨x', ((co ⟨U, o⟩ 1 c x').1 ψ c (fun u hu => (k u hu).symm) fun _ _ => rfl).trans z⟩
    obtain ⟨x1, x2⟩ := rs _ _ he.1 (fun _ h => h.2) z
    obtain ⟨x3, x4⟩ := rs _ _ he.2.1 (fun u h => by rw [Pi.inv_apply, h.2, inv_one]) z'
    exact is_key hp A O mc ⟨U, o⟩ (fun _ h => h.1) ⟨x1, (inv_one (G := Q → ℂ_[p])).symm ▸ x3, he.2.2.1.mono fun _ h => h.1, fun u hu v hv => by
      rw [he.2.2.2 u hu.1 v hv.1, hu.2]; rfl⟩ x2 x4 _ fun k q hq j h => is_p2 he hq (hy k) (ne k) j h.2
  have Jt : co_sub A.mp O.toSubgroup ≤ X.PointwiseFixingSubgroup {A.t} := fun _ h => A.mp.ft h.1
  have z0 : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (0 : Q → ℂ_[p]) := ⟨continuousOn_const, continuousOn_const, rfl, fun _ _ _ _ => by simp⟩
  have lin := fun c x => (co O 1 c x).2.1
  have b0 : A.bz 1 0 = 0 := by simpa using lin 0 z0 (-1) 0 z0
  let Z : Submodule ℂ_[p] (Q → ℂ_[p]) :=
    { carrier := {l | NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ A.bz 1 l = 0}
      zero_mem' := ⟨z0, b0⟩
      add_mem' := fun {u v} x y => ⟨by simpa using is_lin 1 x.1 y.1, by simpa [show CocycleForm X A.t A.B A.π 1 u = 0 from x.2, show CocycleForm X A.t A.B A.π 1 v = 0 from y.2] using lin u x.1 1 v y.1⟩
      smul_mem' := fun r u x => ⟨by simpa using is_lin r x.1 z0, by simpa [show CocycleForm X A.t A.B A.π 1 u = 0 from x.2, show CocycleForm X A.t A.B A.π 1 0 = 0 from b0] using lin u x.1 r 0 z0⟩ }
  have zy : ∀ l ∈ Z, l ∘ y = 0 := fun l h => funext fun k => (congrArg l (hV k).2.2.symm).trans
    (f3_res hp (l := l ∘ A.π) (affine_matrix_cocycle_comp_openSubgroup A.mp O h.1) Jt A.mp.ne (fun W w => congrFun h.2 ⟨W, w⟩) (V k) (hV k).1.1 _ (sm k) (hV k).2.1.2.1)
  have iso : ∀ l ∈ Z, ∀ l' ∈ Z, sy (l ∘ Sum.elim a b) (l' ∘ Sum.elim a b) = 0 := fun l h l' h' => by
    obtain ⟨e, he, k⟩ := (is_fr mk hy h.1 h'.1 (zy l h) (zy l' h')).2
    rwa [is_key hp A O mc O le_rfl he h'.2 h.2 _ fun k q hq j _ => is_p3 he hq (hy k) (congrFun (zy l' h') k) (congrFun (zy l h) k) j, zero_add] at k
  refine fun l zl => ⟨fun h => ⟨zy l ⟨zl, h⟩, fun l' x y => iso l ⟨zl, h⟩ l' ⟨x, y⟩⟩, fun ⟨ly, h⟩ => ?_⟩
  obtain ⟨e, li, he⟩ := (fv_holds p X hp A.t A.B L g tL A.mp.ne gn (hL ▸ co_rc0 A.mp O)).2
  rw [hL] at li he
  have e1 := fun i => (he (e i)).2 ⟨Pi.single i 1, fun s _ => by simp [Pi.single_apply]⟩
  choose m zm hm using fun i => is_down A tg O (e1 i).1 (f3_res hp (e1 i).1 Jt A.mp.ne (e1 i).2)
  have mZ : ∀ i, m i ∈ Z := fun i => ⟨zm i, funext fun W => (cr_congr_germ (gm_of_rc_of_forall_mem (e1 i).1 fun s hs => ⟨rfl, hm i s hs⟩)).trans ((e1 i).2 W W.2)⟩
  let P : (Q → ℂ_[p]) →ₗ[ℂ_[p]] (Ix g → ℂ_[p]) := LinearMap.funLeft _ _ (Sum.elim a b)
  have lj : LinearIndependent ℂ_[p] fun i => P (m i) := by
    rw [Fintype.linearIndependent_iff] at li ⊢
    refine fun r hr => li r (funext fun s => ?_)
    have x : ∑ i, r i • m i ∈ Z := Z.sum_mem fun i _ => Z.smul_mem _ (mZ i)
    have := (is_fr mk hy x.1 z0 (zy _ x) rfl).1 (show P (∑ i, r i • m i) = 0 by simpa only [map_sum, map_smul] using hr) s.2.2
    simpa [hm _ _ s.2] using this
  have le : Submodule.span ℂ_[p] (Set.range fun i => P (m i)) ≤ Z.map P := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, mZ i, rfl⟩)
  obtain ⟨w, hw, k⟩ := (isotropicSubspace_holds ℂ_[p] g _ fun u hu v hv => by
    obtain ⟨u, x, rfl⟩ := le hu
    obtain ⟨v, y, rfl⟩ := le hv
    exact iso u x v y).2 (by rw [finrank_span_eq_card lj, Fintype.card_fin]) (P l) 0 fun u hu _ => by
      obtain ⟨u, x, rfl⟩ := le hu
      rw [norm_le_zero_iff, ← neg_eq_zero, ← h u x.1 x.2, sy, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [P, LinearMap.funLeft_apply, Sum.elim_inl, Sum.elim_inr]; ring
  obtain ⟨w, x, rfl⟩ := le hw
  rw [norm_le_zero_iff, sub_eq_zero] at k
  exact ((co O 1 l zl).1 1 w (fun _ _ => rfl) ((is_fr mk hy zl x.1 ly (zy w x)).1 k)).trans x.2
end ProPGrothendieck.HyperbolicCurves
