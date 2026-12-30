import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.FiniteIndexSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.PadicEmbeddingValuation

noncomputable section
namespace ProPGrothendieck.IR.J2
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem elementActsOnSecondHomologyBy_iff {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (e : Z.E) (u : ℤ_[p]ˣ) : ElementActsOnSecondHomologyBy p Z.j Y.a Y.b e u ↔ AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) u := by
  refine .trans ⟨fun ⟨c, a, b⟩ => ?_, fun h => ⟨_, fun q => (Z.inn e q).1, h⟩⟩ (h2_action_iff_forall_om_comp_eq_mul Y.a Y.b (Z.κ e) _).symm
  obtain rfl : c = Z.κ e := funext fun q => Z.con.2.1 ((a q).trans (Z.inn e q).1.symm)
  exact b
theorem exists_padicInertia_extending_inertial_embedding {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] (ι ι' : k →+* PadicAlgCl p) (h : ∀ v, ‖ι v‖ ≤ 1 → ‖ι' v - ι v‖ < 1) : ∃ σ ∈ padicInertiaSubgroup p, ∀ v, σ (ι v) = ι' v := by
  have := ι.charZero
  obtain ⟨σ, e⟩ := Birational₂.et_ext ι ι' fun v o => by simpa using (IsUltrametricDist.norm_add_le_max (ι' v - ι v) (ι v)).trans (max_le (h v o).le o)
  refine ⟨σ, (mem_padicInertiaSubgroup_iff σ).2 fun z hz => ?_, e⟩
  have hs : ∀ y : Qb p, ‖y‖ < 1 → ‖σ y - y‖ < 1 := fun y hy => (AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.padicAlgebraicClosure_norm_sub_le_max _ _).trans_lt (max_lt (by rwa [isom_bar]) hy)
  rcases hz.lt_or_eq with o | o
  · exact hs z o
  obtain ⟨a, ha, hza⟩ := AbsoluteGrothendieck.InertiaProjectiveLifting.Disc.exists_primeToPRootOfUnity_norm_sub_lt_one p z o
  have h1 := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.norm_eq_one_of_mem_primeToPRootsOfUnity₂ ha
  obtain ⟨m, -, hm, ham⟩ := ha
  let _ := ι.toAlgebra
  obtain ⟨v, rfl⟩ : a ∈ ι.range := minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible
    (.of_pow (n := m) (Nat.pos_of_ne_zero fun o => hm (o ▸ dvd_zero p)) (ham ▸ isIntegral_one))))
  convert norm_add_lt_one_padicClosure (hs _ hza) (h v h1.le) using 2
  rw [map_sub, e]; ring
theorem infiniteInertiaCriterion_of (og : ProPGrothendieck.IR.OneLayerGivesAllLayers) (g0 : ProPGrothendieck.IR.G0) (fi : ProPGrothendieck.IR.IrreducibleLayersFiniteIndex) (zc : ProPGrothendieck.IR.IrreducibleKernelCurveConditions) (ht : ProPGrothendieck.IR.J2.IrreducibleLayersExtensionStatement) : ProPGrothendieck.IR.J2.InfiniteInertiaCriterion := by
  rintro p _ K _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ⟨hf, ι, m, e₀, u, hm, fd, -, hc, bu, iu⟩ g1
  classical
  have hK : ProPGrothendieck.IsSubPadic p K := ⟨_, inferInstance, inferInstance, fg_top_iff.2 inferInstance, ⟨(ι.comp (algebraMap K _)).codRestrict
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
  let Z₀ : Ac Y := { E := E, j := j, κ := κ, pr := 1, con := ⟨hj, ij, continuous_const⟩, inn := fun e q => ⟨hκ e q, rfl⟩ }
  have gl : IrreducibleOnCofinalLayers p {k : Q → Q | ∃ e, π e ∈ Ge (adjoin K (A : Set Ω)) ∧ ∀ y, j (k y) = e * j y * e⁻¹} := by
    have := Ge_normal₃ (adjoin K (A : Set Ω))
    have : CompactSpace ((Ge (adjoin K (A : Set Ω))).comap π) := isCompact_iff_compactSpace.1 ((isClosed_Ge _).preimage hπ).isCompact
    have k2 : Continuous fun z : E × Q => κ z.1 z.2 := (hj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
    have H := og p Y ((Ge (adjoin K (A : Set Ω))).comap π) (κ.comp (Subgroup.subtype _)) (k2.comp (continuous_subtype_val.prodMap continuous_id))
    rw [MonoidHom.range_comp, Subgroup.range_subtype] at H
    rw [show {k : Q → Q | ∃ e, π e ∈ Ge (adjoin K (A : Set Ω)) ∧ ∀ y, j (k y) = e * j y * e⁻¹} = cs (((Ge (adjoin K (A : Set Ω))).comap π).map κ) from Set.ext fun c =>
      ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, a, rfl⟩, funext fun q => ij (by rw [b, hκ])⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, a, hκ e⟩⟩] at g1 ⊢
    refine (H (by
      rintro _ ⟨q, rfl⟩
      exact ⟨j q, Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩), MulEquiv.ext fun u => ij (by rw [hκ]; simp)⟩)).2 (κ e₀) (Subgroup.le_normalizer_map κ ⟨e₀, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) _
      (k2.comp (Continuous.prodMk_right e₀)) iu ((h2_action_iff_forall_om_comp_eq_mul a b (κ e₀) _).1 ((elementActsOnSecondHomologyBy_iff Z₀ e₀ u).1 bu)) g1
  have hF : ProPGrothendieck.IsSubPadic p (adjoin K (A : Set Ω)) := oneFibre_SF_holds p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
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
    have ic : ∀ c : algebraicClosure K Ω, i c.1 = algebraMap _ _ (ι c) := fun c => by
      obtain ⟨q, e⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ ((mem_algebraicClosure_iff.1 c.2).ringHom_of_comp_eq (ι.comp (algebraMap K _)) i (RingHom.injective _) (RingHom.ext fun c => (b1 c).symm))
      obtain ⟨z, z1, z2⟩ := n5 c
      exact e.symm.trans (congrArg _ ((y.commutes q).symm.trans ((b3 z (algebraMap _ _ q) (e.trans (congrArg i z1.symm))).trans (congrArg ι z2))))
    replace b4 : ∀ e, ∃ c : E, (∀ v w : algebraicClosure K Ω, ι w = Z.pr e (ι v) → π c v = w) ∧ ∀ u, ElementActsOnSecondHomologyBy p Z.j Y.a Y.b e u ↔ ElementActsOnSecondHomologyBy p j a b c u := fun e => (b4 e).imp fun c o =>
      ⟨fun v w h => i.injective ((o.1 _).symm.trans (by rw [ic, ic, V.pr, h])), fun u => (elementActsOnSecondHomologyBy_iff Z e u).trans (by rw [o.2]; exact (elementActsOnSecondHomologyBy_iff Z₀ c u).symm)⟩
    replace hf : ∀ c u, (∀ v : algebraicClosure K Ω, π c v = v) → ElementActsOnSecondHomologyBy p j a b c u → IsOfFinOrder u := fun c u h =>
      hf c u ((_root_.mem_fixingSubgroup_iff _).2 fun z o => h ⟨z, mem_algebraicClosure_iff.2 o⟩)
    refine ht p Y Z V oq (fun e o u h => ?_) ?_
    · obtain ⟨c, c1, c2⟩ := b4 e
      exact hf c u (fun v => c1 v v (by rw [MonoidHom.mem_ker.1 o]; rfl)) ((c2 u).1 h)
    let s : algebraicClosure K Ω →+* algebraicClosure K Ω := ((π e₀ : Ω →+* Ω).comp (SubringClass.subtype _)).codRestrict _ fun c =>
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom (Φ e₀).toAlgHom)
    obtain ⟨σ, s1, s2⟩ := exists_padicInertia_extending_inertial_embedding ι (ι.comp s) fun v => hc v (s v) rfl
    have it : ∀ (n : ℕ) (v : algebraicClosure K Ω), ∃ w : algebraicClosure K Ω, π (e₀ ^ n) v = w ∧ ι w = (σ ^ n) (ι v) := fun n v => by
      induction n with
      | zero => exact ⟨v, by simp, by simp⟩
      | succ n h =>
        obtain ⟨w, w1, w2⟩ := h
        exact ⟨s w, by rw [pow_succ', map_mul, AlgEquiv.mul_apply, w1]; rfl, by rw [pow_succ', AlgEquiv.mul_apply, ← w2, s2]; rfl⟩
    have := Subgroup.quotient_finite_of_isOpen _ (decompositionGroupConj_holds p Y Z V y).1.2.2.1
    obtain ⟨n, n0, -, e, e1, e2⟩ := ((V.De y).map Z.pr).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite σ
    obtain ⟨c, c1, c2⟩ := b4 e
    obtain ⟨χ, -, hχ⟩ := MarkedSurfaceGroups.hi_z Z₀
    replace hχ : ∀ (e : E) u, ElementActsOnSecondHomologyBy p j a b e u ↔ χ e = u := fun e u => (elementActsOnSecondHomologyBy_iff Z₀ e u).trans (hχ e u)
    refine ⟨y, e, e1, χ c, e2 ▸ pow_mem s1 n, (c2 _).2 ((hχ _ _).2 rfl), fun o => iu (.of_pow ?_ n0.ne')⟩
    have := o.mul (hf (c⁻¹ * e₀ ^ n) _ (fun v => by
      obtain ⟨w, w1, w2⟩ := it n v
      rw [map_mul, map_inv, AlgEquiv.mul_apply, w1, ← c1 v w (e2 ▸ w2)]
      exact (π c).symm_apply_apply _) ((hχ _ _).2 rfl))
    rwa [← map_mul, mul_inv_cancel_left, map_pow, (hχ _ _).1 bu] at this
  obtain ⟨gc, zd⟩ := zc p Y Z V h2 oq
  obtain ⟨U, B', C, u1, -, u2⟩ := DS_of_DF_D1_D2_UP fieldOfDefinition_holds pointLifting_D1 (D2_of_LX_GP oneFibre_LX_holds oneFibre_GP_holds) oneFibre_UP_holds p Y E j κ W hj ij hκ ι Z V i y bc (m_emb V)
    (rl_of_g2_m2 oneFibre_G2_holds (openImage_M2 oneFibre_MD_holds) p Y E j κ W hj ij hκ ι Z V i y bc gc zd) Ω (RingHom.id Ω)
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs hΩ hj ij hπ ho hk hκ U u1
    (openSubgroupExtension_holds p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj ij hπ ho hk hκ hF U C u1 fun e he => ?_)
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial he fun _ => rfl
  exact ⟨τ, v1, v2, by simp⟩
end ProPGrothendieck.IR.J2
