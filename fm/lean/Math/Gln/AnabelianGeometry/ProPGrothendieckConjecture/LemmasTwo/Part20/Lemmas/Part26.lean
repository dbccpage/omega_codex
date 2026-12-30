import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.FixedEdge
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexModel

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt Multiplicative MulAction
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem fixes_two_vertices_le_edge_group : SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun _ _ _ _ G => ∀ v w f, (v = w ∧ f ∈ G.D v) ∨ ∃ i g, ∀ x ∈ G.D v, f * x * f⁻¹ ∈ G.D w → g * x * g⁻¹ ∈ Cyc (G.c i) := by
  intro p _ Y k G k0 gd _ v w f
  have hP : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := SO.C.proP_surfaceGroup Y
  obtain ⟨V, _, _, _, _, _, _, o, t, u, hT, hst, -, hdis, -⟩ := pt_tree hP gd.1 gd.2.2.1 gd.2.2.2.2.1 ⟨0, k0⟩
  by_cases hne : u v = f⁻¹ • u w
  · obtain rfl := hdis w v f⁻¹ hne.symm
    exact .inl ⟨rfl, inv_mem_iff.1 (hst w ▸ (mem_stabilizer_iff.2 hne.symm : f⁻¹ ∈ stabilizer Y.Q (u w)))⟩
  have hcl : ∀ a : V, IsClosed (stabilizer Y.Q a : Set Y.Q) := fun a => isClosed_eq (continuous_id.smul continuous_const) continuous_const
  obtain ⟨⟨e, y⟩, -, h2⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty.tr_star_main p Y.Q k G.c V o t hP hT (stabilizer Y.Q (u v) ⊓ stabilizer Y.Q (f⁻¹ • u w)) _ _ ((hcl _).inter (hcl _)) hne fun g hg => ⟨hg.1, hg.2⟩
  induction y using QuotientGroup.induction_on with | _ s => ?_
  refine .inr ⟨e, s⁻¹, fun x hx hf => ?_⟩
  have a : x • u v = u v := mem_stabilizer_iff.1 ((hst v).ge hx)
  have b : (f * x * f⁻¹) • u w = u w := mem_stabilizer_iff.1 ((hst w).ge hf)
  exact pt_fix_edge (h2 x ⟨a, mem_stabilizer_iff.2 ((smul_eq_iff_eq_inv_smul f).1 (by rw [smul_smul, smul_smul]; exact b))⟩)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q}
theorem padic_hom_eq_one_of_coe_mem_procyclic (o : IsOpen (O : Set Q)) (l : O →* Multiplicative ℤ_[p]) (cl : Continuous l) (w y : O) (hw : l w = 1) (hy : y.1 ∈ Cyc w.1) : l y = 1 := by
  have c : IsClosed ((l.ker.map O.subtype : Subgroup Q) : Set Q) := (O.isClosed_of_isOpen o).isClosedMap_subtype_val _ (isClosed_singleton.preimage cl)
  obtain ⟨y', h, e⟩ := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show w.1 ∈ l.ker.map O.subtype from ⟨w, hw, rfl⟩)) c hy
  exact Subtype.ext e ▸ h
theorem forms_dependent_on_procyclic (o : IsOpen (O : Set Q)) (fi : O.index ≠ 0) (l m : O →* Multiplicative ℤ_[p]) (cl : Continuous l) (cm : Continuous m) (c : Q) (y z : O) (hy : y.1 ∈ Cyc c) (hz : z.1 ∈ Cyc c) :
    (l y).toAdd * (m z).toAdd = (l z).toAdd * (m y).toAdd := by
  classical
  obtain ⟨n0, h0, -, h1⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi c
  have ex : ∃ n, 0 < n ∧ c ^ n ∈ O := ⟨n0, h0, h1⟩
  have e := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.cyc_pow_eq_cyc_inf o (Nat.find_spec ex).1 (Nat.find_spec ex).2 fun m a b d => Nat.find_min ex b ⟨a, d⟩
  obtain ⟨w, hw⟩ : ∃ w : O, w.1 = c ^ Nat.find ex := ⟨⟨_, (Nat.find_spec ex).2⟩, rfl⟩
  rw [← hw] at e
  have hy' : y.1 ∈ Cyc w.1 := e ▸ ⟨hy, y.2⟩
  have hz' : z.1 ∈ Cyc w.1 := e ▸ ⟨hz, z.2⟩
  let L : O →* Multiplicative ℤ_[p] := .mk' (fun x => ofAdd ((l x).toAdd * (m w).toAdd - (m x).toAdd * (l w).toAdd)) fun a b => by
    rw [← ofAdd_add]; congr 1; simp only [map_mul, toAdd_mul]; ring
  have cL : Continuous L := continuous_ofAdd.comp (((continuous_toAdd.comp cl).mul continuous_const).sub ((continuous_toAdd.comp cm).mul continuous_const))
  have Lw : L w = 1 := congrArg ofAdd (by ring)
  have a : (l y).toAdd * (m w).toAdd - (m y).toAdd * (l w).toAdd = 0 := congrArg toAdd (padic_hom_eq_one_of_coe_mem_procyclic o L cL w y Lw hy')
  have b : (l z).toAdd * (m w).toAdd - (m z).toAdd * (l w).toAdd = 0 := congrArg toAdd (padic_hom_eq_one_of_coe_mem_procyclic o L cL w z Lw hz')
  by_cases u : (l w).toAdd = 0
  · by_cases v : (m w).toAdd = 0
    · rw [padic_hom_eq_one_of_coe_mem_procyclic o l cl w y u hy', padic_hom_eq_one_of_coe_mem_procyclic o l cl w z u hz']; simp
    · exact mul_right_cancel₀ v (by linear_combination (m z).toAdd * a - (m y).toAdd * b)
  · exact mul_right_cancel₀ u (by linear_combination (l z).toAdd * a - (l y).toAdd * b)
theorem mem_procyclic_conj_of_conj_mem {s x c : Q} (h : s * x * s⁻¹ ∈ Cyc c) : x ∈ Cyc (s⁻¹ * c * s) := by
  have cl : IsClosed (((Cyc (s⁻¹ * c * s)).comap (MulAut.conj s⁻¹).toMonoidHom : Subgroup Q) : Set Q) :=
    (Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun z => s⁻¹ * z * s⁻¹⁻¹ by fun_prop)
  have := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show c ∈ (Cyc (s⁻¹ * c * s)).comap (MulAut.conj s⁻¹).toMonoidHom from by
    show s⁻¹ * c * s⁻¹⁻¹ ∈ Cyc _
    rw [inv_inv]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (s⁻¹ * c * s)))) cl h
  simpa [mul_assoc] using this
theorem isLocallyConstant_of_isOpen_ker₃ {X : Type} [Group X] (φ : Q →* X) (h : IsOpen (φ.ker : Set Q)) : IsLocallyConstant φ := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
  filter_upwards [(h.preimage (continuous_const_mul u⁻¹)).mem_nhds (by simp)] with w hw
  have : φ (u⁻¹ * w) = 1 := hw
  rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
theorem isLocallyConstant_padicInt_toZMod₂ : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, ← dist_eq_norm]
  exact hy
theorem exists_two_characters_of_pGroup_not_comm {P : Type} [Group P] [Finite P] (h : IsPGroup p P) (n : ∃ u v : P, u * v ≠ v * u) : ∃ (f f' : P →* Multiplicative (ZMod p)) (y z : P), f y = ofAdd 1 ∧ f' y = 1 ∧ f' z = ofAdd 1 := by
  obtain ⟨u, v, n⟩ := n
  obtain ⟨f, sf, -⟩ := SO.C.exists_surjective_zmod_le_ker_of_isPGroup h (H := ⊥) fun e => n (by rw [Subgroup.mem_bot.1 (e ▸ Subgroup.mem_top u : u ∈ (⊥ : Subgroup P))]; simp)
  obtain ⟨y, hy⟩ := sf (ofAdd 1)
  obtain ⟨f', sf', k⟩ := SO.C.exists_surjective_zmod_le_ker_of_isPGroup h (H := Subgroup.zpowers y) fun e => n (by
    obtain ⟨a, rfl⟩ := (e ▸ Subgroup.mem_top u : u ∈ Subgroup.zpowers y)
    obtain ⟨b, rfl⟩ := (e ▸ Subgroup.mem_top v : v ∈ Subgroup.zpowers y)
    exact zpow_mul_comm y a b)
  obtain ⟨z, hz⟩ := sf' (ofAdd 1)
  exact ⟨f, f', y, z, hy, k (Subgroup.mem_zpowers y), hz⟩
end
theorem exists_padic_lift_of_character_mod_p₂ {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) (f : U →* Multiplicative (ZMod p)) (cf : IsLocallyConstant f) :
    ∃ l : U →* Multiplicative ℤ_[p], Continuous l ∧ ∀ u, PadicInt.toZMod (l u).toAdd = (f u).toAdd := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨h, -, -, x, -, s⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).1 o
  obtain ⟨l, cl, h1, h2⟩ := FinitelyGeneratedFields.et_ex s (fun k => ((f (x (.inl k))).toAdd.val : ℤ_[p])) fun k => ((f (x (.inr k))).toAdd.val : ℤ_[p])
  let r : U →* Multiplicative (ZMod p) := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp l
  have cr : IsLocallyConstant r := (isLocallyConstant_padicInt_toZMod₂.comp_continuous (continuous_toAdd.comp cl)).comp ofAdd
  refine ⟨l, cl, fun u => congrArg toAdd (SurfaceGroupOuterActions.M.mk_dense (fun N n _ => ?_) s (r.eqLocus f) (isClosed_eq cr.continuous cf.continuous) (fun j => ?_) u)⟩
  · obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  · rcases j with j | j
    · exact congrArg ofAdd ((congrArg PadicInt.toZMod (h1 j)).trans (by simp; rfl))
    · exact congrArg ofAdd ((congrArg PadicInt.toZMod (h2 j)).trans (by simp; rfl))
theorem exists_independent_padic_homs_on_vertex_group : SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y _ G => ∀ v, ∃ (U : Subgroup Y.Q) (l m : U →* Multiplicative ℤ_[p]) (y z : U), IsOpen (U : Set Y.Q) ∧ Continuous l ∧ Continuous m ∧ y.1 ∈ G.D v ∧ z.1 ∈ G.D v ∧
    (l y).toAdd * (m z).toAdd ≠ (l z).toAdd * (m y).toAdd := by
  intro p _ Y k G _ gd _ v
  obtain ⟨a, b, n⟩ := NodalFibres.marked_group_exists_commutator_ne_one (gd.1.1 v).2.1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Y.Q) (isOpen_compl_singleton (x := (a * b * a⁻¹ * b⁻¹ : G.D v).1)) fun e => n (Subtype.ext e.symm)
  let π := QuotientGroup.mk' N.toSubgroup
  let P : Subgroup (Y.Q ⧸ N.toSubgroup) := (G.D v).map π
  obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
  have i0 : N.toSubgroup.index ≠ 0 := he ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : Finite (Y.Q ⧸ N.toSubgroup) := Nat.finite_of_card_ne_zero i0
  have pg : IsPGroup p (Y.Q ⧸ N.toSubgroup) := .of_card (n := e) he
  obtain ⟨f, f', y, z, e1, e2, e3⟩ := exists_two_characters_of_pGroup_not_comm (pg.to_subgroup P) ⟨⟨π a, a, a.2, rfl⟩, ⟨π b, b, b.2, rfl⟩, fun c => hN (show (a * b * a⁻¹ * b⁻¹ : G.D v).1 ∈ N.toSubgroup from
    (QuotientGroup.eq_one_iff _).1 (show π (a * b * a⁻¹ * b⁻¹ : G.D v).1 = 1 by
      have c' : π a * π b = π b * π a := congrArg Subtype.val c
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, c', mul_inv_cancel_right, mul_inv_cancel])) rfl⟩
  have le : N.toSubgroup ≤ P.comap π := fun x hx => by
    have h1 : π x = 1 := (QuotientGroup.eq_one_iff x).2 hx
    show π x ∈ P
    rw [h1]; exact P.one_mem
  have oU : IsOpen ((P.comap π : Subgroup Y.Q) : Set Y.Q) := Subgroup.isOpen_mono le N.isOpen'
  let ρ : P.comap π →* P := (π.comp (P.comap π).subtype).codRestrict P fun u => u.2
  have lc : ∀ φ : P →* Multiplicative (ZMod p), IsLocallyConstant (φ.comp ρ) := fun φ => isLocallyConstant_of_isOpen_ker₃ _ (Subgroup.isOpen_mono (H₁ := N.toSubgroup.subgroupOf (P.comap π))
    (fun x hx => (congrArg φ (Subtype.ext ((QuotientGroup.eq_one_iff x.1).2 hx) : ρ x = 1)).trans (map_one φ)) (N.isOpen'.preimage continuous_subtype_val))
  obtain ⟨l, cl, hl⟩ := exists_padic_lift_of_character_mod_p₂ oU _ (lc f)
  obtain ⟨m, cm, hm⟩ := exists_padic_lift_of_character_mod_p₂ oU _ (lc f')
  obtain ⟨c, hc, ec⟩ := y.2
  obtain ⟨d, hd, ed⟩ := z.2
  have rc : ρ ⟨c, c, hc, rfl⟩ = y := Subtype.ext ec
  have rd : ρ ⟨d, d, hd, rfl⟩ = z := Subtype.ext ed
  refine ⟨_, l, m, ⟨c, c, hc, rfl⟩, ⟨d, d, hd, rfl⟩, oU, cl, cm, hc, hd, fun h => ?_⟩
  have := congrArg PadicInt.toZMod h
  simp only [map_mul, hl, hm, MonoidHom.comp_apply, rc, rd, e1, e2, e3, toAdd_ofAdd, toAdd_one, mul_zero, mul_one] at this
  exact one_ne_zero this
theorem deep_layers_rank_no_loop : LA := by
  intro p _ Y k G k0 gd rg
  choose U l m y z oU cl cm hy hz ne using exists_independent_padic_homs_on_vertex_group p Y k G k0 gd rg
  have oW : IsOpen ((⋂ v, (U v : Set Y.Q)) ∩ ⋂ i, {q | G.vo i = G.vt i → q⁻¹ * G.t i ∉ G.D (G.vt i)}) := by
    refine (isOpen_iInter_of_finite oU).inter (isOpen_iInter_of_finite fun i => ?_)
    by_cases e : G.vo i = G.vt i
    · simp only [e, forall_const]
      exact ((gd.1.1 _).1.preimage (continuous_inv.mul continuous_const)).isOpen_compl
    · simp [e]
  obtain ⟨N, cN, hN⟩ := SO.C.exists_Cr_subset_of_isOpen Y oW ⟨Set.mem_iInter.2 fun v => (U v).one_mem, Set.mem_iInter.2 fun i e => by simpa using rg.2.2.1 i e⟩
  have nN := SO.C.normal_of_Cr cN
  refine ⟨⟨N, cN.1⟩, fun O hO => ?_⟩
  have fi : O.toSubgroup.index ≠ 0 := by obtain ⟨e, h⟩ := Y.pro O; rw [h]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have rk : HomologyRankAtLeastTwo p G O.toSubgroup := by
    rintro A ⟨v, g, rfl⟩
    have kk : ∀ x : O.toSubgroup, g⁻¹ * x.1 * g ∈ U v := fun x => Set.mem_iInter.1 (hN (by simpa using nN.conj_mem x.1 (hO x.2) g⁻¹)).1 v
    let κ : O.toSubgroup →* U v := .mk' (fun x => ⟨g⁻¹ * x.1 * g, kk x⟩) fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group)
    have cκ : Continuous κ := Continuous.subtype_mk (by fun_prop) _
    obtain ⟨n, hn⟩ : ∃ n, n = O.toSubgroup.index.factorial := ⟨_, rfl⟩
    have pw : ∀ d : Y.Q, g * d ^ n * g⁻¹ ∈ O.toSubgroup := fun d => by
      rw [← conj_pow]; exact Subgroup.pow_mem_of_index_ne_zero_of_dvd fi _ fun m a b => hn ▸ Nat.dvd_factorial a b
    have n0 : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (hn ▸ Nat.factorial_ne_zero _)
    have kp : ∀ d : U v, κ ⟨_, pw d.1⟩ = d ^ n := fun d => Subtype.ext (show g⁻¹ * (g * d.1 ^ n * g⁻¹) * g = _ by simp only [Subgroup.coe_pow]; group)
    refine ⟨(l v).comp κ, (m v).comp κ, ⟨_, pw (y v).1⟩, ⟨_, pw (z v).1⟩, (cl v).comp cκ, (cm v).comp cκ, ⟨pw _, _, pow_mem (hy v) n, rfl⟩, ⟨pw _, _, pow_mem (hz v) n, rfl⟩, fun h => ne v ?_⟩
    simp only [MonoidHom.comp_apply, kp, map_pow, toAdd_pow, nsmul_eq_mul] at h
    exact mul_left_cancel₀ (mul_ne_zero n0 n0) (by linear_combination h)
  have c0 : ∀ e, (G.t e)⁻¹ * G.c e * G.t e ∈ G.D (G.vo e) := fun e => by
    rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (gd.1.2.1 e)]
    simpa [mul_assoc, CuspidalGraphOfGroups.vo] using G.hy (.inl (e, false))
  refine ⟨rk, fun i => ⟨O.toSubgroup ⊓ (G.D (G.vo i)).map (MulAut.conj (G.t i)).toMonoidHom, ⟨⟨_, _, rfl⟩, fun q hq e => ?_⟩, fun x hx => ⟨⟨hx.1, ?_⟩, ?_⟩⟩⟩
  · obtain ⟨l', m', y', z', cl', cm', hy', hz', ne'⟩ := rk _ ⟨G.vo i, G.t i, rfl⟩
    rcases fixes_two_vertices_le_edge_group p Y k G k0 gd rg (G.vo i) (G.vt i) (q⁻¹ * G.t i) with ⟨e1, e2⟩ | ⟨j, g, H⟩
    · exact Set.mem_iInter.1 (hN (hO hq)).2 i e1 (e1 ▸ e2)
    · have key : ∀ x ∈ O.toSubgroup ⊓ (G.D (G.vo i)).map (MulAut.conj (G.t i)).toMonoidHom, x ∈ Cyc ((g * (G.t i)⁻¹)⁻¹ * G.c j * (g * (G.t i)⁻¹)) := fun x hx => by
        obtain ⟨d, hd, ed⟩ := hx.2
        obtain ⟨d', hd', ed'⟩ := (e ▸ hx : x ∈ (O.toSubgroup ⊓ G.D (G.vt i)).map (MulAut.conj q).toMonoidHom)
        have ed : G.t i * d * (G.t i)⁻¹ = x := ed
        have ed' : q * d' * q⁻¹ = x := ed'
        refine mem_procyclic_conj_of_conj_mem ?_
        have := H d hd (by rw [show q⁻¹ * G.t i * d * (q⁻¹ * G.t i)⁻¹ = q⁻¹ * (G.t i * d * (G.t i)⁻¹) * q by group, ed, ← ed', show q⁻¹ * (q * d' * q⁻¹) * q = d' by group]; exact hd'.2)
        rwa [← ed, show g * (G.t i)⁻¹ * (G.t i * d * (G.t i)⁻¹) * (g * (G.t i)⁻¹)⁻¹ = g * d * g⁻¹ by group]
      exact ne' (forms_dependent_on_procyclic O.isOpen' fi l' m' cl' cm' _ y' z' (key _ hy') (key _ hz'))
  · have cl : IsClosed (((G.D (G.vo i)).comap (MulAut.conj (G.t i)⁻¹).toMonoidHom : Subgroup Y.Q) : Set Y.Q) :=
      (gd.1.1 _).1.preimage (show Continuous fun z => (G.t i)⁻¹ * z * (G.t i)⁻¹⁻¹ by fun_prop)
    have := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show G.c i ∈ (G.D (G.vo i)).comap (MulAut.conj (G.t i)⁻¹).toMonoidHom from by
      show (G.t i)⁻¹ * G.c i * (G.t i)⁻¹⁻¹ ∈ G.D (G.vo i)
      rw [inv_inv]; exact c0 i)) cl hx.2
    exact ⟨_, this, show G.t i * ((G.t i)⁻¹ * x * (G.t i)⁻¹⁻¹) * (G.t i)⁻¹ = x by group⟩
  · exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy _)) (gd.1.1 _).1 hx.2
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
