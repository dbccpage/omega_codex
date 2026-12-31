import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Main

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase
theorem i1_mono {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G G' : Set (Q → Q)} (h : G ⊆ G') (s : IrreducibleOnCofinalLayers p G) : IrreducibleOnCofinalLayers p G' := fun U => by
  obtain ⟨O, a, b, ψ, c, d, e⟩ := s U
  exact ⟨O, a, b, ψ, c, d, fun W u v w => e W u v fun k ⟨⟨x, y, z⟩, l⟩ => w k ⟨⟨x, h y, z⟩, l⟩⟩
theorem i1_core (fi : IrreducibleLayersFiniteIndex) (zc : IR.IrreducibleKernelCurveConditions) : OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y _ _ _ _ κ W => IsSubPadic p W.K → IsAlgClosed W.N →
    (∀ e, AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (cyclotomicCharacter W.N p (W.Φ e).toRingEquiv : ℤ_[p]ˣ)) → IrreducibleOnCofinalLayers p ((κ ·) '' {e | ∀ z, IsAlgebraic W.K z → W.Φ e z = z}) → W.HoldsForAllEmbeddings := by
  intro p _ Y E _ _ _ _ _ _ j κ W a b c sp cl h2 gl Ω _ _ _ i
  obtain ⟨W₀, f, cn, s₀, cl₀, hf⟩ := MarkedSurfaceGroups.x4_holds p Y E j κ W a b c sp cl
  obtain ⟨ι, hι⟩ := (emb p W₀.k W₀.K s₀).2 cn
  obtain ⟨Z, V, i₀, y, h⟩ := BC_of_B0 pointLifting_B0 p Y E j κ W₀ a b c ι hι
  have := charZero_ambient_field V
  have : CharZero W.N := i.charZero
  have : CharZero W₀.N := f.charZero
  obtain ⟨ch, G, H, mG, -, -, le, ix, hH⟩ := MarkedSurfaceGroups.by_idx p Y E j κ W₀ a b c ι Z V i₀ y h cl₀
  replace h2 : ∀ e, AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (cyclotomicCharacter W₀.N p (W₀.Φ e).toRingEquiv : ℤ_[p]ˣ) := fun e =>
    CurvesBelowTowersStatements.chi_eq p f (W₀.Φ e).toRingEquiv (W.Φ e).toRingEquiv (fun z => (hf z).2 e) ▸ h2 e
  have k1 : ∀ d, Z.κ (Z.j d) = MulAut.conj d := fun d => MulEquiv.ext fun u => Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)
  have k2 : ∀ d, κ (j d) = MulAut.conj d := fun d => MulEquiv.ext fun u => b (by rw [c]; simp)
  have n1 : MulAut.conj.range ≤ G.map κ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨j q, (mG _).2 fun z _ => by rw [W₀.trivialOnSurfaceGroup]; rfl, k2 q⟩
  have n2 : MulAut.conj.range ≤ Z.pr.ker.map Z.κ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨Z.j q, (Z.inn 1 q).2, k1 q⟩
  have : IsAlgClosed (algebraicClosure W₀.K W₀.N) := IsAlgClosure.isAlgClosed W₀.K
  have gz : GeometricKernelIrreducibleLayers Z := by
    refine i1_mono ?_ (fi p Y.Q Y.g Y.a Y.b (G.map κ) Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf n1 ?_ _ inf_le_left (le_inf n1 n2) (fun h0 => ix ?_) (i1_mono ?_ gl))
    · rintro _ ⟨_, ⟨-, e, o, rfl⟩, rfl⟩
      exact ⟨e, o, rfl⟩
    · rintro _ ⟨e, o, rfl⟩
      refine ⟨(continuous_action_of_conj_embedding a b c).comp (Continuous.prodMk_right e), fun l m u v => ?_⟩
      rw [(h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (h2 e) l m u v, CurvesBelowTowersStatements.chi_eq p (algebraicClosure W₀.K W₀.N).val.toRingHom 1 (W₀.Φ e).toRingEquiv
        fun z => ((mG e).1 o z (mem_algebraicClosure_iff.1 z.2)).symm, map_one, Units.val_one, one_mul]
    · rw [← Subgroup.relIndex_comap] at h0
      exact Subgroup.relIndex_eq_zero_of_le_left (fun e o => by exact ⟨⟨e, le o, rfl⟩, hH e o⟩) h0
    · rintro _ ⟨e, o, rfl⟩
      exact ⟨_, ⟨e, (mG e).2 fun z m => f.injective (((hf z).2 e).trans (o _ ((hf z).1 m))), rfl⟩, rfl⟩
  obtain ⟨gc, zd⟩ := zc p Y Z V (fun e => by
    obtain ⟨u, u1, u2⟩ := ch e
    unfold Ac.H2
    rw [u1, u2]; exact h2 u) gz
  obtain ⟨T', B', C, u, v, w⟩ := DS_of_DF_D1_D2_UP fieldOfDefinition_holds pointLifting_D1 (D2_of_LX_GP oneFibre_LX_holds oneFibre_GP_holds) oneFibre_UP_holds p Y E j κ W₀ a b c ι Z V i₀ y h (m_emb V)
    (rl_of_g2_m2 oneFibre_G2_holds (openImage_M2 oneFibre_MD_holds) p Y E j κ W₀ a b c ι Z V i₀ y h gc zd) Ω (i.comp f)
  exact ⟨T', B', C, u, v, fun s e m l k => w s e m l fun z => (k (f z)).trans (congrArg i ((hf z).2 e).symm)⟩
theorem i1_of (fi : IrreducibleLayersFiniteIndex) (zc : IR.IrreducibleKernelCurveConditions) : I1 := by
  rintro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu g a b hs hpro hc gl
  classical
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have hF : IsSubPadic p (adjoin K (A : Set Ω)) := oneFibre_SF_holds p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have hΩ := (emb p Ω _ hF).1
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  obtain ⟨d, t, x, c, n1, n2, n3, -⟩ := oneFibre_NO_holds K Ω A m hm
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
        refine ⟨q, MulEquiv.ext fun u => hi ?_⟩
        rw [hκ, mul_assoc (j q), h4]
        simp [mul_assoc] }
  obtain ⟨U, B', C, u1, -, u2⟩ := i1_core fi zc p Y E j κ W hj hi hκ hK (inferInstance : IsAlgClosed Ω) (fun e => (h2_action_iff_forall_om_comp_eq_mul a b (κ e) _).2 (hc e _ (hκ e)))
    (i1_mono (by exact fun c ⟨e, e1, e2⟩ => ⟨e, (_root_.mem_fixingSubgroup_iff _).1 e1, funext fun q => hi (by rw [e2, hκ])⟩) gl) Ω (RingHom.id Ω)
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ U u1
    (openSubgroupExtension_holds p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ hF U C u1 fun e he => ?_)
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial he fun _ => rfl
  exact ⟨τ, v1, v2, by simp⟩
end ProPGrothendieck.IR
