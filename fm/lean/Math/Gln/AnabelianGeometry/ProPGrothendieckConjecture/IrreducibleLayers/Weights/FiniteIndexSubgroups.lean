import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaCharacterStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.PointWithPrescribedKernel

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem Gl_of_relIndex_ne_zero_of_conj_range_le (g0 : G0) (fi : IrreducibleLayersFiniteIndex) {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (G G' : Subgroup (MulAut Y.Q)) (c : ∀ k ∈ G, Continuous k) (n : MulAut.conj.range ≤ G) (n' : MulAut.conj.range ≤ G')
    (ix : G'.relIndex G ≠ 0) (gl : IrreducibleOnCofinalLayers p ((↑) '' (G : Set (MulAut Y.Q)))) : IrreducibleOnCofinalLayers p ((↑) '' (G' : Set (MulAut Y.Q))) := by
  let G₁ : Subgroup (MulAut Y.Q) :=
    { carrier := {k | k ∈ G ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m}
      one_mem' := ⟨G.one_mem, fun _ _ _ _ => rfl⟩
      mul_mem' := fun {k k'} h h' => ⟨G.mul_mem h.1 h'.1, fun l m u v =>
        (h'.2 (l.comp k.toMonoidHom) (m.comp k.toMonoidHom) (u.comp (c k h.1)) (v.comp (c k h.1))).trans (h.2 l m u v)⟩
      inv_mem' := fun {k} h => ⟨G.inv_mem h.1, fun l m u v => by
        refine (h.2 (l.comp k⁻¹.toMonoidHom) (m.comp k⁻¹.toMonoidHom) (u.comp (c _ (G.inv_mem h.1))) (v.comp (c _ (G.inv_mem h.1)))).symm.trans ?_
        simp [om]⟩ }
  have le : G₁ ≤ G := fun _ h => h.1
  have n₁ : MulAut.conj.range ≤ G₁ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨n ⟨q, rfl⟩, fun l m _ _ => by simp [om]⟩
  refine i1_mono (Set.image_mono fun _ h => h.2) (fi p Y.Q Y.g Y.a Y.b G₁ Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf n₁ (fun k h => ⟨c k h.1, h.2⟩) (G₁ ⊓ G') inf_le_left (le_inf n₁ n')
    (fun h0 => ix ?_) (i1_mono (Set.image_mono fun k h => ⟨h.1, fun l m u v => ?_⟩) (g0 p Y G c gl)))
  · rw [Subgroup.inf_relIndex_left] at h0
    exact Subgroup.relIndex_eq_zero_of_le_right le h0
  · rw [(h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 h.2 l m u v, one_mul]
theorem Gz_of_Gl_of_isAlgClosed (g0 : G0) (fi : IrreducibleLayersFiniteIndex) : OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y _ _ _ _ κ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) i y, W.IsPadicBaseChange ι V i y → IsAlgClosed W.N →
    IrreducibleOnCofinalLayers p ((κ ·) '' {e | ∀ z, IsAlgebraic W.K z → W.Φ e z = z}) → GeometricKernelIrreducibleLayers Z := by
  intro p _ Y E _ _ _ _ _ _ j κ W a b c ι Z V i y h cl gl
  obtain ⟨-, G, H, mG, -, -, le, ix, hH⟩ := MarkedSurfaceGroups.by_idx p Y E j κ W a b c ι Z V i y h cl
  have k1 : ∀ d, Z.κ (Z.j d) = MulAut.conj d := fun d => MulEquiv.ext fun u => Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)
  have k2 : ∀ d, κ (j d) = MulAut.conj d := fun d => MulEquiv.ext fun u => b (by rw [c]; simp)
  refine i1_mono ?_ (Gl_of_relIndex_ne_zero_of_conj_range_le g0 fi Y (G.map κ) (Z.pr.ker.map Z.κ) ?_ ?_ ?_ (fun h0 => ix ?_) (i1_mono ?_ gl))
  · rintro _ ⟨_, ⟨e, o, rfl⟩, rfl⟩
    exact ⟨e, o, rfl⟩
  · rintro _ ⟨e, -, rfl⟩
    exact (continuous_action_of_conj_embedding a b c).comp (Continuous.prodMk_right e)
  · rintro _ ⟨q, rfl⟩
    exact ⟨j q, (mG _).2 fun z _ => by rw [W.trivialOnSurfaceGroup]; rfl, k2 q⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨Z.j q, (Z.inn 1 q).2, k1 q⟩
  · rw [← Subgroup.relIndex_comap] at h0
    exact Subgroup.relIndex_eq_zero_of_le_left (fun e o => by exact hH e o) h0
  · rintro _ ⟨e, o, rfl⟩
    exact ⟨_, ⟨e, (mG e).2 o, rfl⟩, rfl⟩
theorem inertiaCharacterCriterion_of (g0 : ProPGrothendieck.IR.G0) (fi : ProPGrothendieck.IR.IrreducibleLayersFiniteIndex) (hj : ProPGrothendieck.IR.InertiaCharacterExtendsGlobally) (zc : ProPGrothendieck.IR.IrreducibleKernelCurveConditions) : ProPGrothendieck.IR.InertiaCharacterCriterion := by
  have hi := hj
  clear hj
  rintro p _ K _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ⟨ι, m, C₀, hm, fd, hc⟩ gl
  classical
  have hK : IsSubPadic p K := ⟨_, inferInstance, inferInstance, fg_top_iff.2 inferInstance, ⟨(ι.comp (algebraMap K _)).codRestrict
    (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) fun c => subset_adjoin _ _ ⟨c, rfl⟩⟩⟩
  have : CharZero K := (ι.comp (algebraMap K _)).charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := ι.charZero
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj ij hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have hF : IsSubPadic p (adjoin K (A : Set Ω)) := oneFibre_SF_holds p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have hΩ := (emb p Ω _ hF).1
  obtain ⟨d, t, x, n1, n2, n3, n4, n5⟩ := MarkedSurfaceGroups.xi_no K (algebraicClosure K Ω) Ω A m hm
  let Φ : E →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun e => (π e).restrictScalars K) fun u v => by rw [map_mul]; rfl
  have hA : adjoin K (Set.range t ∪ A) = adjoin K (A : Set Ω) :=
    le_antisymm (adjoin_le_iff.2 (Set.union_subset (Set.range_subset_iff.2 n2) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)
  let W : Ba Y E j κ :=
    { K := K, k := algebraicClosure K Ω, N := Ω, Φ := Φ, d := d, t := t, S := A, x := x, tb := n1
      fix := fun z => by
        rw [hA]
        refine ⟨fun h => ?_, fun h e => (π e).commutes ⟨z, h⟩⟩
        obtain ⟨w, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := adjoin K (A : Set Ω)) z).2 fun s => by
          obtain ⟨e, rfl⟩ := ho s
          exact h e)
        exact w.2
      opn := fun z => (isOpen_stabilizer_algEquiv _ z).preimage hπ
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => by
        show π (j q) z = z
        rw [MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)]
        rfl
      un := fun n hn e h => by
        obtain ⟨n', h1, h2⟩ := exists_isMaximal_sub_mem_of_ne_top n3 (π e) n hn h
        obtain ⟨e', h3, h4⟩ := hu n' h1 (π e) h2
        obtain ⟨q, hq⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by simp [h3])
        obtain rfl : e = j q * e' := by rw [hq, inv_mul_cancel_right]
        refine ⟨q, MulEquiv.ext fun u => ij ?_⟩
        rw [hκ, mul_assoc (j q), h4]
        simp [mul_assoc] }
  obtain ⟨Z, V, i, y, bc⟩ := BC_of_B0 pointLifting_B0 p Y E j κ W hj ij hκ ι fd
  have := charZero_ambient_field V
  have oq : GeometricKernelIrreducibleLayers Z := Gz_of_Gl_of_isAlgClosed g0 fi p Y E j κ W hj ij hκ ι Z V i y bc (inferInstance : IsAlgClosed Ω)
    (i1_mono (by exact fun c ⟨e, e1, e2⟩ => ⟨e, (_root_.mem_fixingSubgroup_iff _).1 e1, funext fun q => ij (by rw [e2, hκ])⟩) gl)
  have h2 : ∀ e, Z.H2 e := by
    obtain ⟨b1, b2, b3, b4⟩ := bc
    have iA : ∀ z : CoordinateIntegralClosure K t, i z ∈ CoordinateIntegralClosure (Qb p) V.t := fun z => map_mem_integralElements_of_mem_range i (fun a => ⟨_, b1 a⟩) (fun n => b2.ge ⟨_, ⟨n, rfl⟩, rfl⟩) z.2
    have ic : ∀ c : algebraicClosure K Ω, i c.1 = algebraMap _ _ (ι c) := fun c => by
      obtain ⟨q, e⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ ((mem_algebraicClosure_iff.1 c.2).ringHom_of_comp_eq (ι.comp (algebraMap K _)) i (RingHom.injective _) (RingHom.ext fun c => (b1 c).symm))
      obtain ⟨z, z1, z2⟩ := n5 c
      exact e.symm.trans (congrArg _ ((y.commutes q).symm.trans ((b3 z (algebraMap _ _ q) (e.trans (congrArg i z1.symm))).trans (congrArg ι z2))))
    have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (C₀.image ι : Set (Qb p))) := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
    refine hi p Y Z V oq ⟨y, OpenSubgroup.comap Z.pr Z.con.2.2 ⟨_, (adjoin ℚ_[p] (C₀.image ι : Set (Qb p))).fixingSubgroup_isOpen⟩, fun e he o ine => ?_⟩
    obtain ⟨c, a1, a2⟩ := b4 e
    replace a1 : ∀ z : Ω, V.π e (i z) = i (π c z) := a1
    have c1 := CurvesBelowTowersStatements.chi_eq p i (π c).toRingEquiv (V.π e).toRingEquiv fun c => (a1 c).symm
    have c2 : cyclotomicCharacter V.Ω p (V.π e).toRingEquiv = padicCyclotomicChar (Z.pr e) :=
      CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) V.Ω) (Z.pr e).toRingEquiv _ fun c => (V.pr e c).symm
    unfold Ac.H2
    rw [a2, ← c2, c1]
    refine (h2_action_iff_forall_om_comp_eq_mul a b (κ c) _).2 (hc c _ (fun u v h => ?_) (fun u h => i.injective ?_) (fun u v h l => ?_) (hκ c))
    · have k := (V.de y e).1 he ⟨_, iA ⟨u, (n3 _).2 u.2⟩⟩ ⟨_, iA ⟨v, (n3 _).2 v.2⟩⟩ ((congrArg i h).trans (a1 _).symm)
      replace k : ι (x ⟨v, (n3 _).2 v.2⟩) = Z.pr e (ι (x ⟨u, (n3 _).2 u.2⟩)) := (b3 _ _ rfl).symm.trans (k.trans (congrArg _ (b3 _ _ rfl)))
      rw [n4 u ⟨u, (n3 _).2 u.2⟩ rfl, n4 v ⟨v, (n3 _).2 v.2⟩ rfl, ← map_eq_zero_iff ι ι.injective, k, map_eq_zero_iff _ (Z.pr e).injective, map_eq_zero_iff ι ι.injective]
    · rw [← a1, ic, V.pr]
      exact congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 o _ (subset_adjoin _ _ (Finset.mem_image_of_mem _ h)))
    · rw [show ι v = Z.pr e (ι u) from (algebraMap (Qb p) V.Ω).injective (by rw [← V.pr, ← ic, ← ic, a1, h])]
      exact (ProPGrothendieck.mem_padicInertiaSubgroup_iff _).1 ine _ l
  obtain ⟨gc, zd⟩ := zc p Y Z V h2 oq
  obtain ⟨U, B', C, u1, -, u2⟩ := DS_of_DF_D1_D2_UP fieldOfDefinition_holds pointLifting_D1 (D2_of_LX_GP oneFibre_LX_holds oneFibre_GP_holds) oneFibre_UP_holds p Y E j κ W hj ij hκ ι Z V i y bc (m_emb V)
    (rl_of_g2_m2 oneFibre_G2_holds (openImage_M2 oneFibre_MD_holds) p Y E j κ W hj ij hκ ι Z V i y bc gc zd) Ω (RingHom.id Ω)
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs hΩ hj ij hπ ho hk hκ U u1
    (openSubgroupExtension_holds p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj ij hπ ho hk hκ hF U C u1 fun e he => ?_)
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial he fun _ => rfl
  exact ⟨τ, v1, v2, by simp⟩
end ProPGrothendieck.IR
