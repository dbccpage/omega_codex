import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.NormaliserFiniteConjugates

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
section
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal ProPGrothendieck.TowerLevels₃
attribute [-instance] CurveHodgeTateWeights.FixedFieldTower.algebraConstantsKernelFixedField
theorem vertex_curve_marked_by_conj_cyc {p : ℕ} [Fact p.Prime] {k : IntermediateField ℚ_[p] (Qb p)} {Q E J : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* k.fixingSubgroup) {g n : ℕ} {α β : Fin g → Q} {x0 : Fin n → Q} (hk : FiniteDimensional ℚ_[p] k)
    (hp : p ≠ 2) (hP : ProP p Q) (πc : Continuous π) (jc : Continuous j) (ji : Function.Injective j) (πs : Function.Surjective π) (pk : π.ker = j.range) (hM : CuspedSurfaceGroupWeights.MarkSys p α β x0)
    (ev : Fin n ≃ J) {Cc : MarkedGraphOfGroups.Cv p Q E J} {ε} {y : J → Q} {u0 : ℤ_[p]ˣ} (c13 : CurveSurfaceGroup.Eps p ε) (hC : Cc.IsCurveGaloisGroup ε j (k.fixingSubgroup.subtype.comp π) y u0 g) :
    SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (insert {1} {S | ∃ c q, S = Cyc (q * y c * q⁻¹)}) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = (π e).1 ∧ ∀ q, j (c q) = e * j q * e⁻¹ := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain @⟨M, _, _, _, _, _, b0, S, ρ, a, Φ⟩ := Cc
  obtain ⟨c1, c2, c3', c4, c7, -, c9, c10, c11, -, c14⟩ := hC
  dsimp only at c1 c2 c3' c4 c7 c9 c10 c11 c14
  choose γ w d1 d2 d3 using c14
  let b := b0 ∘ ev
  let x := w ∘ ev
  have c3 : ∀ V, V ∈ S ↔ ∃ c, b c = V := fun V => (c3' V).trans (ev.surjective.exists (p := fun c => b0 c = V))
  have se : {S : Set Q | ∃ c q, S = Cyc (q * x c * q⁻¹)} = {S : Set Q | ∃ c q, S = Cyc (q * y c * q⁻¹)} := Set.ext fun S =>
    (ev.surjective.exists (p := fun c => ∃ q, S = Cyc (q * w c * q⁻¹))).symm.trans (exists₂_congr fun c q => by rw [MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (MarkedGraphOfGroups.padicPower_conj q (d2 c))])
  obtain ⟨p1, -, p3, p4, p5, p6⟩ := (ProPCurveIsomorphisms.place_stabilisers_holds p M Q _ x b S ρ ε c4 c13 ⟨c2.comp ev.injective, c3, fun c => ⟨γ _, d1 _, d3 _⟩⟩).2 (Φ.comp j) c10
  have hl : Lin (Qb p) (Φ.comp j) := ⟨fun f s => (p3 _).2 ⟨algebraMap (Qb p) M s, rfl⟩ f, fun z => (c9 z).preimage jc⟩
  have gn : IsFunctionFieldOfGenus (Qb p) (ProPGrothendieck.fx (Qb p) (Φ.comp j) ⊤) g := by
    let u : M →+* ProPGrothendieck.fx (Qb p) (Φ.comp j) ⊤ := (algebraMap M _).codRestrict _ fun z => (mem_fixedField_top_iff₂ _ hl.1 _).2 ((p3 _).2 ⟨z, rfl⟩)
    exact ((genusBasicProperties_holds _ M _ g ⟨_, ‹_›, ‹_›, c1⟩).1 (.refl _) (.ofBijective u ⟨u.injective, fun z =>
      ((p3 _).1 ((mem_fixedField_top_iff₂ _ hl.1 _).1 z.2)).imp fun _ h => Subtype.ext h⟩) (fun _ => rfl) g).2 rfl
  choose O hO using p4
  have rm : ∀ (W : Place (Qb p) _) d, d ≠ 1 → MapsPlaceTo (Φ.comp j) d W W → ∃ W0 ∈ Finset.univ.image (O ∘ b), ∃ f, MapsPlaceTo (Φ.comp j) f W0 W := fun W d h1 h2 => by
    obtain ⟨V, v1, v2, -⟩ := p6 W
    obtain ⟨c, rfl⟩ := (c3 V).1 (by_contra fun h => h1 (v2 h d h2))
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), p5 _ _ ((hO _).trans v1.symm)⟩
  let T : ProPGrothendieck.BranchedGaloisCover (Qb p) Q := { KK := CrossedProductExtension.Fx ρ, af := Φ.comp j, lin := hl, inj := p1, curveCondition := ⟨g, gn⟩, ram := ⟨_, rm⟩ }
  have ty : TowerHasGroupType p {p} T := .inr ⟨_, Fq_of_proP_of_markSys hp hP hM, g, _, gn, Finset.univ_nonempty.image _, by
    have := (Finset.card_image_le (s := .univ) (f := O ∘ b)).trans_eq (Finset.card_fin _); omega, rm⟩
  have fr : ∀ W : Place (Qb p) T.KK, (∀ d, MapsPlaceTo T.af d W W → d = 1) → {d | MapsPlaceTo T.af d W W} = {1} := fun W h =>
    Set.eq_singleton_iff_unique_mem.2 ⟨fun z => by rw [map_one]; rfl, h⟩
  have sb : PlaceStabilizers (Qb p) T.af = insert {1} {S : Set Q | ∃ c q, S = ProcyclicUniformWeights.Cyc (q * x c * q⁻¹)} := by
    refine Set.ext fun H => ⟨?_, ?_⟩
    · rintro ⟨W, rfl⟩
      obtain ⟨V, -, v2, v3⟩ := p6 W
      by_cases h : V ∈ S
      · obtain ⟨c, rfl⟩ := (c3 V).1 h
        obtain ⟨t, ht⟩ := v3 c rfl
        exact .inr ⟨c, t, Set.ext ht⟩
      · exact .inl (fr W (v2 h))
    · rintro (rfl | ⟨c, q, rfl⟩)
      · have : Infinite (Place (Qb p) M) := FunctionFieldAdelesRiemannRoch.infinite_places
        obtain ⟨V, h⟩ := Infinite.exists_notMem_finset S
        obtain ⟨V', v1, v2, -⟩ := p6 (O V)
        obtain rfl : V = V' := Subtype.ext ((hO V).symm.trans v1)
        exact ⟨O V, (fr _ (v2 h)).symm⟩
      · obtain ⟨V, v1, -, v3⟩ := p6 (O (b c))
        obtain ⟨t, ht⟩ := v3 c (Subtype.ext (v1.symm.trans (hO _)))
        obtain ⟨W, hW⟩ := FieldAction₂.ac_mv hl (O (b c)) (t * q⁻¹)
        rw [show t * x c * t⁻¹ = t * q⁻¹ * (q * x c * q⁻¹) * (t * q⁻¹)⁻¹ by group] at ht
        exact ⟨W, Set.ext fun d => by simpa using (FieldAction₂.ac_st hW ht d).symm⟩
  let π' : E →* (Qb p ≃ₐ[k] Qb p) := k.fixingSubgroupEquiv.toMonoidHom.comp π
  have ps : Function.Surjective π' := k.fixingSubgroupEquiv.surjective.comp πs
  have pk' : π'.ker = j.range := pk ▸ Subgroup.ext fun e => map_eq_one_iff _ k.fixingSubgroupEquiv.injective
  have pc : Continuous π' := continuous_of_isLocallyConstant_action (af := MulSemiringAction.toRingAut (Qb p ≃ₐ[k] Qb p) (Qb p)) (fun a b h => AlgEquiv.ext fun z => DFunLike.congr_fun h z)
    (fun z => stabilizer_isOpen_of_isIntegral (K := k) z) π' fun z => (SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ z).comp_continuous (continuous_subtype_val.comp πc)
  have : j.range.Normal := pk ▸ π.normal_ker
  obtain ⟨Ω, _, _, _, L, C, θ, h, i, mc, -, -, ih, iθ⟩ := curveTower_FN curveTower_F0 p (Qb p) Q hp ⟨RingHom.id _⟩ k E j π'
    ((MulAut.congr (MonoidHom.ofInjective ji).symm).toMonoidHom.comp MulAut.conjNormal) ⟨k, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id k⟩⟩
    ⟨jc, ji, pc, by rw [MonoidHom.range_eq_top.2 ps]; exact isOpen_univ, pk', fun e q => MonoidHom.apply_ofInjective_symm ji _⟩ ps {p} T Φ ty
    ⟨fun e s => (c11 e (algebraMap (Qb p) M s)).trans (congrArg (algebraMap M (CrossedProductExtension.Fx ρ)) ((c7 e).1 s)), c9⟩ rfl
  refine ⟨Ω, _, _, ‹_›, L, C, θ, h, se ▸ sb ▸ mc, ?_⟩
  rintro s σ c a1 ⟨e, a2, a3⟩
  obtain ⟨q, hq⟩ := pk'.le (show i s * e⁻¹ ∈ π'.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact AlgEquiv.ext fun y => θ.injective (((iθ s y).trans (a1 y).symm).trans (congrArg θ (congrFun a2 y))))
  refine ⟨q, fun u v o => ji ?_⟩
  rw [map_mul, map_mul, map_inv, a3, hq, ih, ih, o, map_mul, map_mul, map_inv]
  group
end
theorem exists_quotient_by_central_inertia {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    {j : Q →* E} {r : E →* padicAbsGaloisGroup p} {κ : E →* MulAut Q} (cen : ∀ c : Q, (∀ s, s * c = c * s) → c = 1) (cj : Continuous j) (ij : Function.Injective j) (cr : Continuous r)
    (ro : IsOpen (r.range : Set (padicAbsGaloisGroup p))) (inn : ∀ e q, j (κ e q) = e * j q * e⁻¹ ∧ r (j q) = 1) (ker : ∀ e, r e = 1 → ∃ q, κ e = MulAut.conj q) (w : HasWeightsZeroOneAlong p (κ ·) r Set.univ) :
    ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
      (_ : TotallyDisconnectedSpace E') (π : E' →* Γ) (φ : Q ≃* π.ker) (m : E →* E'), Continuous φ ∧ Continuous φ.symm ∧ Continuous m ∧ Function.Surjective m ∧
      (∀ e, (π (m e)).1 = r e) ∧ (∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹) ∧ IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  obtain ⟨k, hk⟩ : ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), k.fixingSubgroup = r.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨r.range, r.range.isClosed_of_isOpen ro⟩⟩
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun s => ij (by simp [(inn _ _).1])
  let K := (κ.prod r).ker
  let m := QuotientGroup.mk' K
  have hm : ∀ e, m e = 1 ↔ κ e = 1 ∧ r e = 1 := fun e => (QuotientGroup.eq_one_iff e).trans Prod.ext_iff
  let π : E ⧸ K →* k.fixingSubgroup := QuotientGroup.lift K (r.codRestrict _ fun e => hk ▸ ⟨e, rfl⟩) fun _ h => Subtype.ext (congrArg Prod.snd h)
  have oq := QuotientGroup.isOpenQuotientMap_mk (N := K)
  have cπ : Continuous π := oq.continuous_comp_iff.1 (cr.subtype_mk _)
  let F : E ⧸ K → (Q → Q) × padicAbsGaloisGroup p := fun x => ((QuotientGroup.kerLift (κ.prod r) x).1, (QuotientGroup.kerLift (κ.prod r) x).2)
  have cF : Continuous F := oq.continuous_comp_iff.1 ((continuous_pi fun q => (cj.isClosedEmbedding ij).isInducing.continuous_iff.2
    ((show Continuous fun e : E => e * j q * e⁻¹ by fun_prop).congr fun e => (inn e q).1.symm)).prodMk cr)
  have iF : Function.Injective F := fun x y e => QuotientGroup.kerLift_injective _ (Prod.ext (DFunLike.coe_injective (congrArg Prod.fst e)) (congrArg Prod.snd e :))
  have t2 : T2Space (E ⧸ K) := .of_injective_continuous iF cF
  have td : TotallyDisconnectedSpace (E ⧸ K) := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let φ : Q ≃* π.ker := .ofBijective ((m.comp j).codRestrict _ fun q => Subtype.ext (inn 1 q).2) ⟨(injective_iff_map_eq_one _).2 fun q h =>
    cen q fun s => (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ((kj q).symm.trans ((hm _).1 (congrArg Subtype.val h)).1) s)).symm, by
      rintro ⟨⟨e⟩, he⟩
      have h : r e = 1 := congrArg Subtype.val he
      obtain ⟨q, hq⟩ := ker e h
      exact ⟨q, Subtype.ext (QuotientGroup.eq.2 (Prod.ext (show κ _ = 1 by simp [kj, hq]) (show r _ = 1 by simp [h, (inn 1 q).2])))⟩⟩
  have h1 : Continuous φ := (oq.continuous.comp cj).subtype_mk _
  have h2 : Continuous φ.symm := h1.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have hc : ∀ e q, (φ (κ e q) : E ⧸ K) = m e * φ q * (m e)⁻¹ := fun e q => congrArg m (inn e q).1
  refine ⟨_, E ⧸ K, _, _, inferInstance, inferInstance, t2, td, π, φ, m, h1, h2, oq.continuous, oq.surjective, fun _ => rfl, hc,
    by rw [hk]; exact ro, cπ, fun s => ?_, crossedProduct_WE_of_Wg π φ m _ r h1 h2 oq.isOpenMap (fun _ => rfl) hc w⟩
  · obtain ⟨e, he⟩ := hk.le s.2
    exact ⟨m e, Subtype.ext he⟩
section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [Group F'] (φ : F ≃* F') {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
def graphOfGroupsMap : CuspidalGraphOfGroups F' k n := ⟨G.r, fun v => (G.D v).map φ.toMonoidHom, G.vx, φ ∘ G.y, fun b => ⟨_, G.hy b, rfl⟩, φ ∘ G.t, G.gv, G.nv, fun v => φ.subgroupMap (G.D v) ∘ G.α v,
  fun v => φ.subgroupMap (G.D v) ∘ G.β v, fun v => φ.subgroupMap (G.D v) ∘ G.z v, G.ev⟩
variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace F'] [IsTopologicalGroup F']
theorem good_graphOfGroupsMap (c1 : Continuous φ) (c2 : Continuous φ.symm) {x g} (h : G.Good p x g) : (graphOfGroupsMap φ G).Good p (φ ∘ x) g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  let ψ := fun v => φ.subgroupMap (G.D v)
  have d1 : ∀ v, Continuous (ψ v) := fun v => (c1.comp continuous_subtype_val).subtype_mk _
  have d2 : ∀ v, Continuous (ψ v).symm := fun v => (c2.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨fun v => ⟨?_, NodalFibres.markedSystem_comp (ψ v) (d1 v) (d2 v) (h1.1 v).2.1, fun j => ?_⟩, fun e => ?_, fun j => conjCyc_map_mulEquiv φ c1 (h1.2.2 j)⟩,
    ⟨fun e => ⟨maxCyc_map_mulEquiv φ c1 c2 (h2.1 e).1, fun ⟨i, t, m⟩ => ?_⟩, fun e e' n a => h2.2 e e' n ?_⟩,
      fun b b1 b2 b3 v v' f f' => ?_, h4, fun P _ _ hP χ s l m => ?_, h6.1.imp fun u h v j => ?_, fun j => φ.toMonoidHom.map_isConj (h6.2 j)⟩
  · exact (Homeomorph.isClosedMap ⟨φ.toEquiv, c1, c2⟩) _ (h1.1 v).1
  · obtain ⟨d, a, b⟩ := (h1.1 v).2.2 j
    have := cyc_map_eq_of_cyc_eq φ c1 b
    rw [map_mul, map_mul, map_inv] at this
    exact ⟨φ d, ⟨d, a, rfl⟩, this⟩
  · have := congrArg φ (h1.2.1 e)
    rwa [map_mul, map_mul, map_mul, map_inv, map_one] at this
  · exact (h2.1 e).2 ⟨i, φ.symm t, by simpa using map_mem_cyc_map₄ φ.symm c2 (y := φ (G.c e)) m⟩
  · have := conjCyc_map_mulEquiv φ.symm c2 (c := φ (G.c e)) (d := φ (G.c e')) a
    simpa using this
  · have := h3 (fun v f => b v (φ f)) (fun v => (b1 v).comp_continuous c1) (fun v f d hd => by rw [map_mul]; exact b2 v _ _ ⟨d, hd, rfl⟩) (fun i f => by rw [map_mul]; exact b3 i _) v v' (φ.symm f) (φ.symm f')
    simpa using this
  · obtain ⟨⟨t, q⟩, ⟨t1, t2, t3, t4⟩, u⟩ := h5 P hP (fun v => (χ v).comp (ψ v).toMonoidHom) s (fun v => (l v).comp_continuous (d1 v)) m
    refine ⟨(t.comp φ.symm.toMonoidHom, q), ⟨t1.comp_continuous c2, t2, fun v d => ?_, fun e => (congrArg t (φ.symm_apply_apply _)).trans (t4 e)⟩, fun ⟨t', q'⟩ ⟨s1, s2, s3, s4⟩ => ?_⟩
    · obtain ⟨d, rfl⟩ := (ψ v).surjective d
      exact (congrArg t (φ.symm_apply_apply _)).trans (t3 v d)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (u (t'.comp φ.toMonoidHom, q') ⟨s1.comp_continuous c1, s2, fun v d => s3 v (ψ v d), s4⟩)
      exact Prod.ext (MonoidHom.ext fun z => by simp) rfl
  · obtain ⟨d, a, b⟩ := h v j
    have := MarkedGraphOfGroups.padicPower_map φ.toMonoidHom c1 b
    rw [map_mul, map_mul, map_inv] at this
    exact ⟨φ d, ⟨d, a, rfl⟩, this⟩
end
end ProPGrothendieck.MarkedSurfaceGroups
