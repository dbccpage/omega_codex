import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem xi_no (K k Ω : Type) [Field K] [Field k] [IsAlgClosed k] [Field Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω] [Algebra.IsAlgebraic K k]
    (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] (m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)) (hm : m.IsMaximal) :
    ∃ (d : ℕ) (t : Fin d → Ω) (x : CoordinateIntegralClosure K t →ₐ[K] k), IsTranscendenceBasis K t ∧ (∀ l, t l ∈ adjoin K (A : Set Ω)) ∧
    (∀ z, z ∈ CoordinateIntegralClosure K t ↔ z ∈ integralClosure (Algebra.adjoin K (A : Set Ω)) Ω) ∧ (∀ y (a : CoordinateIntegralClosure K t), y.1 = a.1 → (y ∈ m ↔ x a = 0)) ∧ ∀ c, ∃ a : CoordinateIntegralClosure K t, a.1 = algebraMap k Ω c ∧ x a = c := by
  have tw : ∀ c : K, algebraMap K Ω (algebraMap K K c) = algebraMap k Ω (algebraMap K k c) := IsScalarTower.algebraMap_apply K k Ω
  obtain ⟨d, t, ht, hb, hA, hx⟩ := m_no K K k Ω A tw
  obtain ⟨x, hx⟩ := (hx m).1 hm
  have dn : ∀ {z : Ω}, IsIntegral (Algebra.adjoin k (Set.range t)) z → IsIntegral (Algebra.adjoin K (Set.range t)) z :=
    fun hz => isIntegral_adjoin_of_base_change (k₀ := K) (K := k) (k := K) (fun c => (tw c).symm) _ hz
  have up : ∀ {z : Ω}, z ∈ CoordinateIntegralClosure K t → z ∈ CoordinateIntegralClosure k t := fun hz => isIntegral_adjoin_of_base_change (k₀ := K) (K := K) (k := k) tw _ hz
  obtain ⟨x', hx'⟩ := exists_algHom_restrict_subalgebra (CoordinateIntegralClosure K t) (CoordinateIntegralClosure k t) up x
  exact ⟨d, t, x', isTranscendenceBasis_of_isIntegral_adjoin hb dn, fun l => algebra_adjoin_le_adjoin _ _ (ht l), fun z => ⟨fun h => (hA z).1 (up h), fun h => dn ((hA z).2 h)⟩,
    fun y a e => by rw [hx']; exact hx _ _ e, fun c => ⟨⟨_, dn ((CoordinateIntegralClosure k t).algebraMap_mem c)⟩, rfl, (hx' _).trans (x.commutes c)⟩⟩
theorem xi_of (hi : CyclotomicOfOpenImageAndInertia) : CurveOfOpenImageAndInertia := by
  rintro p _ K _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ⟨ι, m, C₀, hm, fd, hc⟩ ⟨N, hN⟩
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
  obtain ⟨d, t, x, n1, n2, n3, n4, n5⟩ := xi_no K (algebraicClosure K Ω) Ω A m hm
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
  have oq : Z.HasOpenImage₂ := by
    obtain ⟨-, G, H, mG, cG, cH, le, ix, hH⟩ := by_idx p Y E j κ W hj ij hκ ι Z V i y bc (inferInstance : IsAlgClosed Ω)
    obtain ⟨N', h⟩ := oq_holds p Y E κ G H (continuous_action_of_conj_embedding hj ij hκ) cG cH le ix ⟨N, fun u v h1 h2 => by
      obtain ⟨e, c, e1, e2, e3⟩ := hN u v (fun l m x y => h1 ⟨l, x⟩ ⟨m, y⟩) fun l x => h2 ⟨l, x⟩
      obtain rfl : c = κ e := funext fun q => ij (by rw [e2, hκ])
      exact ⟨e, (mG e).2 ((_root_.mem_fixingSubgroup_iff _).1 e1), fun l => e3 l.1 l.2⟩⟩
    refine ⟨N', fun u v h1 h3 => ?_⟩
    obtain ⟨c, o, ha⟩ := h u v h1 h3
    obtain ⟨e, e1, e2⟩ := hH c o
    exact ⟨e, e1, e2 ▸ ha⟩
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
  obtain ⟨gc, zd⟩ := zc_holds₂ p Y Z V h2 oq
  obtain ⟨U, B', C, u1, -, u2⟩ := DS_of_DF_D1_D2_UP fieldOfDefinition_holds pointLifting_D1 (D2_of_LX_GP oneFibre_LX_holds oneFibre_GP_holds) oneFibre_UP_holds p Y E j κ W hj ij hκ ι Z V i y bc (m_emb V)
    (rl_of_g2_m2 oneFibre_G2_holds (openImage_M2 oneFibre_MD_holds) p Y E j κ W hj ij hκ ι Z V i y bc gc zd) Ω (RingHom.id Ω)
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs hΩ hj ij hπ ho hk hκ U u1
    (openSubgroupExtension_holds p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj ij hπ ho hk hκ hF U C u1 fun e he => ?_)
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial he fun _ => rfl
  exact ⟨τ, v1, v2, by simp⟩
end ProPGrothendieck.MarkedSurfaceGroups
