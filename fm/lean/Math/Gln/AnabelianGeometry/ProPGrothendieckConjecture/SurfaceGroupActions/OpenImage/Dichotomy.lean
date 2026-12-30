import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Conclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurveAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
open scoped Pointwise
theorem XO_of_X3_BC_BO_ZC_RL_DS : X3 → OpenSubgroupCriterionThirdCase.BaseChangeOfConstants → BaseChangeOpenImage → DiscreteCentraliserOfOpenImage → DiscreteCentraliserCurveProperty → OpenSubgroupCriterionThirdCase.ConstantEmbeddingProperty → OpenImageMainStatement := by
  intro x3 bc bo zc rl ds p _ Y E _ _ _ _ _ _ j κ W a b c sp hs Ω _ _ _ i
  obtain ⟨W₀, f, cn, s₀, h₀, hf⟩ := x3 p Y E j κ W a b c sp hs
  obtain ⟨ι, hι⟩ := (emb p W₀.k W₀.K s₀).2 cn
  obtain ⟨Z, V, i₀, y, h⟩ := bc p Y E j κ W₀ a b c ι hι
  have := charZero_ambient_field V
  obtain ⟨h2, oq⟩ := bo p Y E j κ W₀ a b c ι Z V i₀ y h h₀
  obtain ⟨gc, zd⟩ := zc p Y Z V h2 oq
  obtain ⟨T', B', C, u, v, w⟩ := ds p Y E j κ W₀ a b c ι Z V i₀ y h (m_emb V) (rl p Y E j κ W₀ a b c ι Z V i₀ y h gc zd) Ω (i.comp f)
  exact ⟨T', B', C, u, v, fun s e m l k => w s e m l fun z => (k (f z)).trans (congrArg i (hf e z).symm)⟩
theorem XL_of_SF_NO_EX_XO_XS : OpenSubgroupCriterionThirdCase.SubPadicFinitelyGenerated → OpenSubgroupCriterionThirdCase.CoordinatesAndPoints → OpenSubgroupCriterionThirdCase.OpenSubgroupExtension → OpenImageMainStatement → SurfaceActionLimitTower.OneFibreCriterionSubPadic → SurfaceActionLimitTower.OneFibreOrOpenImageCriterion := by
  rintro sf no ex xo xs p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π rfl rfl hs hpro hj hi hπ ho hk hu (o | ⟨hc, N, hN⟩)
  · exact xs p K hp hK Ω Q E _ A _ g a b j π rfl rfl hs hpro hj hi hπ ho hk hu o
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
  have hF : IsSubPadic p (adjoin K (A : Set Ω)) := sf p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have hΩ := (emb p Ω _ hF).1
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  obtain ⟨d, t, x, c, n1, n2, n3, -⟩ := no K Ω A m hm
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
  obtain ⟨U, B', C, u1, -, u2⟩ := xo p Y E j κ W hj hi hκ hK ⟨(inferInstance : IsAlgClosed Ω), fun e => (h2_action_iff_forall_om_comp_eq_mul a b (κ e) _).2 (hc e _ (hκ e)), N, fun u v h1 h2 => by
    obtain ⟨e, c, e1, e2, e3⟩ := hN u v (fun l m x y => h1 ⟨l, x⟩ ⟨m, y⟩) fun l x => h2 ⟨l, x⟩
    obtain rfl : c = κ e := funext fun q => hi (by rw [e2, hκ])
    exact ⟨e, (_root_.mem_fixingSubgroup_iff _).1 e1, fun l => e3 l.1 l.2⟩⟩ Ω (RingHom.id Ω)
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ U u1
    (ex p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ hF U C u1 fun e he => ?_)
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial he fun _ => rfl
  exact ⟨τ, v1, v2, by simp⟩
theorem cyclotomicSecondHomologyMembers_holds : SurfaceActionLimitTower.CyclotomicSecondHomologyMembers := by
  intro p _ r d h2 hr hd
  refine ⟨⟨ℚ_[p], _, inferInstance, ⟨∅, by simp [Subsingleton.elim (⊥ : IntermediateField ℚ_[p] ℚ_[p]) ⊤]⟩, ⟨.id _⟩⟩, fun H => ?_⟩
  classical
  have dx := actionPropertyDictionary_holds
  have df := puncturedLineTimesAffine_of_inputs m_cl m_no
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨t, ht⟩ : ∃ t : X.Ω, Transcendental (Qb p) t := ⟨_, c.tr⟩
  obtain ⟨Y, Z, π, T, Φ, hg, ta, rg, oq, ur⟩ := openImage_fm_holds p X h2 t r ht hr
  obtain ⟨Ω, _, _, _, i, A, F, ρ, hF, al, td, rr, ir, v, vv, hv⟩ := df p X h2 t (Finset.univ.image fun i : Fin (2 * r) => ((i : ℕ) + 1 : ℚ_[p])) d ht hd
  rw [show algebraMap ℚ_[p] (Qb p) '' (Finset.univ.image fun i : Fin (2 * r) => ((i : ℕ) + 1 : ℚ_[p]) : Finset _) = Set.range fun i : Fin (2 * r) => ((i : ℕ) + 1 : Qb p) by
    simp [← Set.range_comp, Function.comp_def]] at vv
  have : IsGalois F Ω := isGalois_of_isAlgClosed_charZero F Ω
  have cl : IsClosed {x : Z.E × (Ω ≃ₐ[F] Ω) | π x.1 = ρ x.2} := by
    have : {x : Z.E × (Ω ≃ₐ[F] Ω) | π x.1 = ρ x.2} = ⋂ z, (fun x => (π x.1 z, x.2 (i z))) ⁻¹' {y | i y.1 = y.2} := Set.ext fun x => by
      simp [AlgEquiv.ext_iff, ← ir, (show Function.Injective i from i.injective).eq_iff]
    rw [this]
    exact isClosed_iInter fun z => ⟨((isLocallyConstant_action_apply ta z).comp_continuous continuous_fst).prodMk ((isLocallyConstant_algEquiv_apply (i z)).comp_continuous continuous_snd) _ᶜ⟩
  obtain ⟨Z', f, π', cf, cπ, kπ, li, h⟩ := exists_fibre_product_pullback π ρ cl ta.2.2.2.2.1
  have h' := fun e => (h e).2
  have sf : Function.Surjective f := fun e => by
    obtain ⟨s, k⟩ := rr.ge (rg.le ⟨e, rfl⟩)
    exact (li e s k.symm).imp fun _ => And.left
  obtain ⟨V, pV, cV⟩ := exists_place_cf_comap_stabilizer ta ht (Set.finite_range fun i : Fin (2 * r) => ((i : ℕ) + 1 : Qb p))
  have lo := lo_comap_stabilizer_of_place ta rg pV.1 (ur V pV)
  obtain ⟨m, mm, rfl⟩ := vv.ge pV
  obtain ⟨S, hS⟩ := exists_subgroup_mem_iff_kq (F := F) (fun z k => hF ▸ IntermediateField.algebra_adjoin_le_adjoin _ _ k) m
  have mA : ∀ e ∈ S.comap π', f e ∈ (MulAction.stabilizer X.Au (v m)).comap π := fun e k => (congrArg (· • v m) (h e).1).trans ((hv m mm _).1 ((hS _).1 k))
  let _ : Algebra (Qb p) Ω := ((i : X.Ω →+* Ω).comp X.c).toAlgebra
  obtain ⟨d1, -, d3, d4, -⟩ := dx.1 p Y Z' (S.comap π') ℚ_[p] Ω F _ m π' (fun a => (i.commutes a).symm.trans (congrArg i (IsScalarTower.algebraMap_apply _ (Qb p) _ a)))
    (fun e a => by
      show π' e (i (X.c a)) = i (X.c (Z'.pr e a))
      rw [← ir, ← (h e).1, (h e).2.1, ta.2.2.2.2.2, ← c_res_eq_apply_c]; rfl) fun e => (hS _).symm
  refine H Ω Y.Q Z'.E F A _ Y.g Y.a Y.b Z'.j π' hF rfl Y.sf Y.pro Z'.con.1 Z'.con.2.1 cπ (fun s => ?_) kπ (fun n nm s k => ?_) hg td
    ⟨m, mm, d1.2 (pointGroup_cq_transfer h' mA ((dx.2 p Y Z _ lo).2 cV))⟩ (d3.2 fun e => ?_) (d4.2 (oq_of_surjective h' sf oq))
  · obtain ⟨e, k⟩ := rg.ge (rr.le ⟨s, rfl⟩)
    exact (li e s k).imp fun _ => And.right
  · obtain ⟨e, a, b⟩ := ur _ (vv.le ⟨n, nm, rfl⟩) (ρ s) (mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (rr.le ⟨s, rfl⟩), (hv n nm s).2 k⟩)
      ((hv n nm s).1 fun y z e => ⟨fun u => by simpa using sub_mem u (k y z e), fun u => by simpa using add_mem (k y z e) u⟩)
    obtain ⟨x, rfl, rfl⟩ := li e s a
    exact ⟨x, rfl, fun q => mul_inv_eq_iff_eq_mul.1 (by rw [← (Z'.inn x q).1, (h x).2.2, b]; rfl)⟩
  · have := openImage_hk_holds p Y Z X π T Φ ta (f e)
    rwa [Ac.H2, ← (h e).2.1, ← (h e).2.2] at this
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
