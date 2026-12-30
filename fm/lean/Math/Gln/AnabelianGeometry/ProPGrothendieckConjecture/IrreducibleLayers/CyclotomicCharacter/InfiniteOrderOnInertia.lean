import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.PointWithPrescribedKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.OpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem exists_inertia_not_isOfFinOrder_cyclotomicChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {t : Set (padicAbsGaloisGroup p)} (h : t ∈ nhds 1) : ∃ σ ∈ t, σ ∈ padicInertiaSubgroup p ∧ ¬ IsOfFinOrder (padicCyclotomicChar σ) := by
  have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  have f : (Units.val '' ((rootsOfUnity (p - 1) ℤ_[p] : Set ℤ_[p]ˣ) \ {1})).Finite := (Set.Finite.sdiff (inferInstance : Finite (rootsOfUnity (p - 1) ℤ_[p]))).image _
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (Filter.inter_mem h ((f.isClosed.isOpen_compl.preimage padicCyclotomicChar_cont).mem_nhds
    fun ⟨u, a, b⟩ => a.2 ((Units.ext b).trans (map_one _))))
  obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 E.fixingSubgroup E.fixingSubgroup_isOpen
  obtain ⟨σ, m, f, ne⟩ := (ine_holds_inertia (p := p)).2 c
  refine ⟨σ, (hE (hc σ f)).1, m, fun o => (hE (hc σ f)).2 ⟨_, ⟨?_, ne⟩, rfl⟩⟩
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  exact by_contra fun h' => (FinitelyGeneratedFields.ab p ℂ _ hp h').1 n n0.ne' hn
theorem inertiaCharacterOneLayer_of (og : ProPGrothendieck.IR.OneLayerGivesAllLayers) (jf : ProPGrothendieck.IR.InertiaCharacterCriterion) : ProPGrothendieck.IR.InertiaCharacterOneLayer := by
  rintro p _ K _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro hi g1
  refine jf p K hp Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro hi ?_
  obtain ⟨ι, m, C₀, hm, fd, hc⟩ := hi
  classical
  have : CharZero K := (ι.comp (algebraMap K _)).charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := ι.charZero
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj ij hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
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
  obtain ⟨b1, b2, b3, b4⟩ := bc
  have iA : ∀ z : CoordinateIntegralClosure K t, i z ∈ CoordinateIntegralClosure (Qb p) V.t := fun z => map_mem_integralElements_of_mem_range i (fun a => ⟨_, b1 a⟩) (fun n => b2.ge ⟨_, ⟨n, rfl⟩, rfl⟩) z.2
  have ic : ∀ c : algebraicClosure K Ω, i c.1 = algebraMap _ _ (ι c) := fun c => by
    obtain ⟨q, e⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ ((mem_algebraicClosure_iff.1 c.2).ringHom_of_comp_eq (ι.comp (algebraMap K _)) i (RingHom.injective _) (RingHom.ext fun c => (b1 c).symm))
    obtain ⟨z, z1, z2⟩ := n5 c
    exact e.symm.trans (congrArg _ ((y.commutes q).symm.trans ((b3 z (algebraMap _ _ q) (e.trans (congrArg i z1.symm))).trans (congrArg ι z2))))
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (C₀.image ι : Set (Qb p))) := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  obtain ⟨_, ⟨⟨e, he, rfl⟩, o⟩, ine, inf⟩ := exists_inertia_not_isOfFinOrder_cyclotomicChar hp (Filter.inter_mem ((decompositionGroupConj_holds p Y Z V y).1.2.2.1.mem_nhds (one_mem _))
    ((adjoin ℚ_[p] (C₀.image ι : Set (Qb p))).fixingSubgroup_isOpen.mem_nhds (one_mem _)))
  obtain ⟨c, a1, -⟩ := b4 e
  replace a1 : ∀ z : Ω, V.π e (i z) = i (π c z) := a1
  have c1 := CurvesBelowTowersStatements.chi_eq p i (π c).toRingEquiv (V.π e).toRingEquiv fun c => (a1 c).symm
  have c2 : cyclotomicCharacter V.Ω p (V.π e).toRingEquiv = padicCyclotomicChar (Z.pr e) :=
    CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) V.Ω) (Z.pr e).toRingEquiv _ fun c => (V.pr e c).symm
  have := Ge_normal₃ (adjoin K (A : Set Ω))
  have : CompactSpace ((Ge (adjoin K (A : Set Ω))).comap π) := isCompact_iff_compactSpace.1 ((isClosed_Ge _).preimage hπ).isCompact
  have k2 : Continuous fun z : E × Q => κ z.1 z.2 := (hj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have H := og p Y ((Ge (adjoin K (A : Set Ω))).comap π) (κ.comp (Subgroup.subtype _)) (k2.comp (continuous_subtype_val.prodMap continuous_id))
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at H
  rw [show {k : Q → Q | ∃ e, π e ∈ Ge (adjoin K (A : Set Ω)) ∧ ∀ y, j (k y) = e * j y * e⁻¹} = cs (((Ge (adjoin K (A : Set Ω))).comap π).map κ) from Set.ext fun c =>
    ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, a, rfl⟩, funext fun q => ij (by rw [b, hκ])⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, a, hκ e⟩⟩] at g1 ⊢
  refine (H (by
    rintro _ ⟨q, rfl⟩
    exact ⟨j q, Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩), MulEquiv.ext fun u => ij (by rw [hκ]; simp)⟩)).2 (κ c) (Subgroup.le_normalizer_map κ ⟨c, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) _
    (k2.comp (Continuous.prodMk_right c)) (by rwa [← c1, c2]) (hc c _ (fun u v h => ?_) (fun u h => i.injective ?_) (fun u v h l => ?_) (hκ c)) g1
  · have k := (V.de y e).1 he ⟨_, iA ⟨u, (n3 _).2 u.2⟩⟩ ⟨_, iA ⟨v, (n3 _).2 v.2⟩⟩ ((congrArg i h).trans (a1 _).symm)
    replace k : ι (x ⟨v, (n3 _).2 v.2⟩) = Z.pr e (ι (x ⟨u, (n3 _).2 u.2⟩)) := (b3 _ _ rfl).symm.trans (k.trans (congrArg _ (b3 _ _ rfl)))
    rw [n4 u ⟨u, (n3 _).2 u.2⟩ rfl, n4 v ⟨v, (n3 _).2 v.2⟩ rfl, ← map_eq_zero_iff ι ι.injective, k, map_eq_zero_iff _ (Z.pr e).injective, map_eq_zero_iff ι ι.injective]
  · rw [← a1, ic, V.pr]
    exact congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 o _ (subset_adjoin _ _ (Finset.mem_image_of_mem _ h)))
  · rw [show ι v = Z.pr e (ι u) from (algebraMap (Qb p) V.Ω).injective (by rw [← V.pr, ← ic, ← ic, a1, h])]
    exact (ProPGrothendieck.mem_padicInertiaSubgroup_iff _).1 ine _ l
end ProPGrothendieck.IR
