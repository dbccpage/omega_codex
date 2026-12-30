import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)

theorem eventually_fiber_mem_of_isClosed_tube {E T : Type} [TopologicalSpace E] [TopologicalSpace T] [CompactSpace T] (o : E) {C : Set (E × T)} {W : Set T} (hC : IsClosed C) (hW : IsOpen W)
    (h : ∀ t, (o, t) ∈ C → t ∈ W) : ∀ᶠ e in 𝓝 o, ∀ t, (e, t) ∈ C → t ∈ W := by
  have c := isClosedMap_fst_of_compactSpace _ (hC.inter (hW.isClosed_compl.preimage continuous_snd))
  filter_upwards [c.isOpen_compl.mem_nhds (x := o) (by rintro ⟨⟨e, t⟩, ⟨a, b⟩, rfl⟩; exact b (h t a))] with e he t ht
  by_contra b
  exact he ⟨(e, t), ⟨ht, b⟩, rfl⟩

theorem isOpenMap_mul_inv_of_factorization {D E G : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (j : D →* G) (m : E →* G) (cj : Continuous j) (cm : Continuous m) (s : ∀ z, ∃ d e, z = j d * m e) :
    IsOpenMap fun g : D × E => j g.1 * 1 * (m g.2)⁻¹ := by
  let : MulAction (D × E) G :=
    { smul := fun g z => j g.1 * z * (m g.2)⁻¹
      one_smul := fun z => by change j 1 * z * (m 1)⁻¹ = z; simp
      mul_smul := fun a b z => by
        change j (a.1 * b.1) * z * (m (a.2 * b.2))⁻¹ = j a.1 * (j b.1 * z * (m b.2)⁻¹) * (m a.2)⁻¹
        simp only [map_mul]; group }
  have : ContinuousSMul (D × E) G := ⟨by change Continuous fun x : (D × E) × G => j x.1.1 * x.2 * (m x.1.2)⁻¹; fun_prop⟩
  have : MulAction.IsPretransitive (D × E) G := ⟨fun x y => by
    obtain ⟨d, e, rfl⟩ := s x
    obtain ⟨d', e', rfl⟩ := s y
    refine ⟨(d' * d⁻¹, e'⁻¹ * e), ?_⟩
    change j (d' * d⁻¹) * (j d * m e) * (m (e'⁻¹ * e))⁻¹ = _
    simp only [map_mul, map_inv]; group⟩
  exact isOpenMap_smul_of_sigmaCompact (G := D × E) (1 : G)

variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)

theorem markedGroup_eq_one_of_forall_conj_eq (q : M.Q) (h : ∀ z, q * z * q⁻¹ = z) : q = 1 := by
  obtain ⟨h1, -, h3⟩ := CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p M.Y.odd M.Q _ _ M.a M.b M.x M.pro M.mk'
  have cy : ∀ {t y s : M.Q}, t * y = y * t → s ∈ Cyc y → t * s = s * t := fun {t y s} a b =>
    (Subgroup.topologicalClosure_minimal (t := Subgroup.centralizer {t}) _ (by rw [Subgroup.zpowers_le]; simpa [Subgroup.mem_centralizer_iff] using a)
      (Set.isClosed_centralizer _) b) t rfl
  have sf : ∀ y : M.Q, y ∈ Cyc y := fun y => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
  by_contra n
  have a : ∀ c, q ∈ Cyc (M.x c) := fun c => (h3 c c q _ (h1 c).1 (sf _) (by rw [h]; exact sf _)).2
  have b : ∀ c c' s, c = c' ∧ s ∈ Cyc (M.x c) := fun c c' s => h3 c c' s q n (a c) (by
    have : s * q * s⁻¹ = q := by rw [mul_inv_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul.1 (h s)]
    rw [this]; exact a c')
  have c : ∀ s t : M.Q, s * t = t * s := fun s t => cy (cy rfl (b 0 0 s).2).symm (b 0 0 t).2
  have r := M.mk'.2.2.1
  rw [CuspedSurfaceGroupWeights.rel, List.prod_eq_one, one_mul, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one] at r
  · exact (h1 0).1 r
  · intro y hy
    obtain ⟨k, -⟩ := List.mem_ofFn.1 hy
    exact absurd (b k.succ 0 1).1 (Fin.succ_ne_zero k)
  · intro y hy
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
    rw [c (M.a k)]; group

theorem commute_u_of_commute_mark (c) {t : M.Q} (h : t * M.x c = M.x c * t) (v : ℤ_[p]) : t * M.u c (.ofAdd v) = M.u c (.ofAdd v) * t := by
  have k : Continuous fun v : ℤ_[p] => M.u c (.ofAdd v) := (M.lop c).1.comp continuous_ofAdd
  refine PadicInt.denseRange_natCast.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun n => ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow, (M.lop c).2]
  exact Commute.pow_right h n

theorem inv_mul_map_mem_of_generators_double (φ : MulAut M.Y.Q) (hφ : Continuous φ) (N : Subgroup M.Y.Q) [N.Normal] (hN : IsClosed (N : Set M.Y.Q)) (h1 : ∀ z, (M.i z)⁻¹ * φ (M.i z) ∈ N) (h2 : ∀ z, (M.i' z)⁻¹ * φ (M.i' z) ∈ N)
    (h3 : ∀ c, (M.t c)⁻¹ * φ (M.t c) ∈ N) (d) : d⁻¹ * φ d ∈ N := by
  obtain ⟨hP, -, ci, ci', -, -, -, t0, rl, up, -⟩ := M.dbl
  by_contra n
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hN.isOpen_compl.preimage (continuous_const_mul (d⁻¹ * φ d))) (by simpa using n)
  let W := N ⊔ V.toSubgroup
  have wo : IsOpen (W : Set M.Y.Q) := Subgroup.isOpen_mono le_sup_right V.isOpen
  have := QuotientGroup.discreteTopology wo
  let f := QuotientGroup.mk' W
  have cf : Continuous f := QuotientGroup.continuous_mk
  have e : ∀ y, y⁻¹ * φ y ∈ N → f (φ y) = f y := fun y a => (QuotientGroup.eq.2 (Subgroup.mem_sup_left a)).symm
  have u := (up (M.Y.Q ⧸ W) (fun K o k => by
    rw [← Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective W)]
    exact hP _ (o.preimage cf) (k.comap _)) (f.comp M.i) (f.comp M.i') (fun c => f (M.t c)) (cf.comp ci) (cf.comp ci') (by rw [t0, map_one])
    (fun c => by simp only [MonoidHom.comp_apply, rl c, map_mul, map_inv])).unique (y₁ := f) (y₂ := f.comp φ.toMonoidHom) ⟨cf, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    ⟨cf.comp hφ, fun z => e _ (h1 z), fun z => e _ (h2 z), fun z => e _ (h3 z)⟩
  have w : d⁻¹ * φ d ∈ (W : Set M.Y.Q) := QuotientGroup.eq.1 (DFunLike.congr_fun u d)
  rw [Subgroup.mul_normal] at w
  obtain ⟨a, ha, b, hb, ab⟩ := w
  exact hV (V.toSubgroup.inv_mem hb) (by simpa [← ab] using ha)

theorem doubleActsTriviallyOnLevelGraph_of_input (cn : DoubleOfMapProperties) : DoubleActsTriviallyOnLevelGraph := by
  intro p _ M Z E _ _ _ _ _ j κ m ⟨cj, ij, cm, hκ, mj, hC, sj, kj⟩ O
  obtain ⟨-, -, ci, ci', -, ri, -⟩ := M.dbl
  have im : Function.Injective m := (injective_iff_map_eq_one m).2 fun e he => by
    obtain ⟨q, rfl⟩ : e ∈ j.range := kj ▸ (show m e ∈ Z.j.range from he ▸ one_mem _)
    have a : M.i q = 1 := Z.con.2.1 (((DFunLike.congr_fun mj q).symm.trans he).trans (map_one _).symm)
    rw [← ri q, a, map_one, map_one]
  have : TotallyDisconnectedSpace E := ⟨isTotallyDisconnected_of_image cm.continuousOn im (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let P : Subgroup M.Q := O.toSubgroup.comap M.i ⊓ O.toSubgroup.comap M.i'
  have po : IsOpen (P : Set M.Q) := (O.isOpen.preimage ci).inter (O.isOpen.preimage ci')
  have cu : ∀ c, Continuous fun e => M.u c (.ofAdd (padicCyclotomicChar (Z.pr (m e)) : ℤ_[p]ˣ)) := fun c => (M.lop c).1.comp (continuous_ofAdd.comp (padicCyclotomicChar_cont.comp (Z.con.2.2.comp cm)))
  have A := eventually_fiber_mem_of_isClosed_tube (1 : E) (C := {x : E × M.Q × M.Q | j x.2.2 = x.1 * j x.2.1 * x.1⁻¹}) (W := {x | x.1⁻¹ * x.2 ∈ P}) (isClosed_eq (by fun_prop) (by fun_prop))
    (po.preimage (f := fun x : M.Q × M.Q => x.1⁻¹ * x.2) (by fun_prop)) fun t h => by
      have : t.2 = t.1 := ij (by simpa using h)
      simp [this]
  have B := eventually_fiber_mem_of_isClosed_tube (1 : E) (C := {x : E × M.Q | ∀ z, j (x.2 * z * x.2⁻¹) = x.1 * j z * x.1⁻¹}) (W := P)
    (by simp only [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_eq (by fun_prop) (by fun_prop)) po fun t h => by
      rw [markedGroup_eq_one_of_forall_conj_eq M t fun z => ij (by rw [h z]; simp)]; exact P.one_mem
  have C := eventually_all.2 fun c => eventually_fiber_mem_of_isClosed_tube (1 : E) (C := {x : E × M.Q | j (x.2 * M.u c (.ofAdd (padicCyclotomicChar (Z.pr (m x.1)) : ℤ_[p]ˣ)) * x.2⁻¹) = x.1 * j (M.x c) * x.1⁻¹})
    (W := ⋃ z ∈ {z | z * M.x c = M.x c * z}, {t | t * z⁻¹ ∈ P}) (isClosed_eq (cj.comp ((continuous_snd.mul ((cu c).comp continuous_fst)).mul continuous_snd.inv)) (by fun_prop))
    (isOpen_biUnion fun z _ => po.preimage (continuous_mul_const _)) fun t h => by
      refine Set.mem_biUnion (x := t) (mul_inv_eq_iff_eq_mul.1 (ij ?_)) (by simp)
      simpa only [Set.mem_ofPred_eq, map_one, Units.val_one, (M.lop c).2, one_mul, inv_one, mul_one] using h
  obtain ⟨S, hS, so, s1⟩ := mem_nhds_iff.1 (A.and (B.and C))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one so s1
  refine ⟨U.toOpenSubgroup, ?_, fun e he => ?_⟩
  · convert isOpenMap_mul_inv_of_factorization Z.j m Z.con.1 cm sj _ (O.isOpen.prod U.isOpen) using 1
    ext z
    exact ⟨fun ⟨d, a, e, b, h⟩ => ⟨(d, e⁻¹), ⟨a, U.toSubgroup.inv_mem b⟩, by simp [h]⟩, fun ⟨g, a, h⟩ => ⟨g.1, a.1, g.2⁻¹, U.toSubgroup.inv_mem a.2, by simp [← h]⟩⟩
  obtain ⟨a, b, c⟩ := hS (hU he)
  obtain ⟨cφ, τ, s, ⟨ck, y⟩, -, k, -⟩ := hC e
  have c' : ∀ l, ∃ t ∈ P, κ e (M.x l) = t * M.u l (.ofAdd (padicCyclotomicChar (Z.pr (m e)) : ℤ_[p]ˣ)) * t⁻¹ := fun l => by
    obtain ⟨z, z1, z2⟩ := Set.mem_iUnion₂.1 (c l (τ l) ((congrArg j (y l)).symm.trans (hκ _ _)))
    refine ⟨_, z2, (y l).trans ?_⟩
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc (τ l * z⁻¹), ← commute_u_of_commute_mark M l z1]; group
  choose σ σ1 σ2 using c'
  obtain ⟨g1, g2⟩ := (((cn p M).2 _ _).2 _ (hC e)).2.2.2.2 σ _ ⟨ck, σ2⟩ rfl
  refine ⟨fun q h => b q fun z => by rw [← hκ, h]; rfl, ⟨_, O.toSubgroup.mul_mem (σ1 _).1 (O.toSubgroup.inv_mem (σ1 _).2), g1⟩, fun N nN cN h => ?_⟩
  have h' : ∀ z ∈ P, (QuotientGroup.mk' N) (M.i z) = 1 ∧ (QuotientGroup.mk' N) (M.i' z) = 1 := fun z hz =>
    (h z hz.1 hz.2).imp (QuotientGroup.eq_one_iff _).2 (QuotientGroup.eq_one_iff _).2
  have a' := fun z => h' _ (a (z, κ e z) (hκ e z))
  have o : ∀ w, (QuotientGroup.mk' N) w = 1 → w ∈ N := fun w => (QuotientGroup.eq_one_iff _).1
  simp only [map_mul, map_inv] at a'
  refine inv_mul_map_mem_of_generators_double M _ cφ N cN (fun z => o _ ?_) (fun z => o _ ?_) fun l => o _ ?_
  · rw [(k z).1, map_mul, map_inv, (a' z).1]
  · simp only [g1, map_mul, map_inv, h' _ (σ1 _), inv_one, mul_one, one_mul, (a' z).2]
  · simp only [g2, map_mul, map_inv, h' _ (σ1 _), inv_one, mul_one, one_mul, inv_mul_cancel]
end ProPGrothendieck.MarkedSurfaceGroups
