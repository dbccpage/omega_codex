import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.CompleteCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M

theorem exists_full_tower_lifts_fixing_finset {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {K k : Type} [Field K] [CharZero K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    (η : k →+* Qb p) (F : IntermediateField K k) [FiniteDimensional K F] (R : (k → k) → (Y.Q → Y.Q) → Prop) (hR : SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : k ≃ₐ[F] k) c => R σ c) :
    ∃ (T : BranchedGaloisCover k Y.Q) (B : Finset T.KK), T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin k B = fx k T.af ⊤ ∧
      ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ a ∈ c, σ a = a) → ∀ κ : MulAut Y.Q, R σ κ → ∃ τ, T.LiesOverWithActionFixing σ τ κ B := by
  classical
  obtain ⟨T, B, t1, t2, c, t3⟩ := exists_completeCurve_tower_lifts Y η hR
  obtain ⟨c', t4⟩ : F.FG := essFiniteType_iff.1 inferInstance
  refine ⟨T, B, t1, t2, c ∪ c', fun σ hσ κ h => ?_⟩
  have a1 : σ ∈ F.fixingSubgroup := by
    rw [← t4, IntermediateField.mem_fixingSubgroup_iff]
    exact fun z hz => (adjoin_le_iff (T := fixedField (Subgroup.zpowers σ))).2 (fun y hy => (mem_fixedField_iff _ _).2 fun f hf =>
      (Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer _ y from hσ y (Finset.mem_union_right _ hy)) hf :)) hz ⟨σ, Subgroup.mem_zpowers σ⟩
  exact t3 (F.fixingSubgroupEquiv ⟨σ, a1⟩) (fun y hy => hσ y (Finset.mem_union_left _ hy)) κ h

theorem exists_isMaximal_sub_mem_of_ne_top {Ω X X' : Type} [CommRing Ω] [SetLike X Ω] [SubringClass X Ω] [SetLike X' Ω] [SubringClass X' Ω] {S : X} {S' : X'} (h : ∀ z, z ∈ S ↔ z ∈ S') (s : Ω → Ω)
    (n : Ideal S) (hn : n ≠ ⊤) (hs : ∀ y z : S, z.1 = s y → z - y ∈ n) : ∃ m : Ideal S', m.IsMaximal ∧ ∀ y z : S', z.1 = s y → z - y ∈ m := by
  let φ : S' →+* S := (SubringClass.subtype S').codRestrict S fun z => (h _).2 z.2
  have hφ : Function.Surjective φ := fun z => ⟨⟨z.1, (h _).1 z.2⟩, rfl⟩
  obtain ⟨n', h1, h2⟩ := n.exists_le_maximal hn
  refine ⟨n'.comap φ, Ideal.comap_isMaximal_of_surjective φ hφ, fun y z hz => ?_⟩
  rw [Ideal.mem_comap, map_sub]
  exact h2 (hs _ _ hz)

theorem XS_of_SF_NO_EX_XN : SubPadicFinitelyGenerated → CoordinatesAndPoints → OpenSubgroupExtension → FibreMainStatement → SurfaceActionLimitTower.OneFibreCriterionSubPadic := by
  rintro sf no ex xn p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π rfl rfl hs hpro hj hi hπ ho hk hu ⟨m, hm, k', _, hcu⟩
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
  obtain ⟨η⟩ := (emb p (algebraicClosure K Ω) K hK).1
  obtain ⟨d, t, x, c, n1, n2, n3, n4⟩ := no K Ω A m hm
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
  obtain ⟨T, B, t1, t2, c', t3⟩ := exists_full_tower_lifts_fixing_finset Y η k' (fun σ c => ∃ e, (∀ y z : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧
    (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹) hcu
  have hW : W.IsFibreAtPoint T B := ⟨t1, t2, c ∪ c', fun σ hσ => by
    obtain ⟨s, s1, s2, s3⟩ := n4 σ fun y hy => hσ y (Finset.mem_union_left _ hy)
    obtain ⟨e, rfl⟩ := ho s
    obtain ⟨τ, hτ⟩ := t3 σ (fun y hy => hσ y (Finset.mem_union_right _ hy)) (κ e) ⟨e, s1, s2, hκ e⟩
    exact ⟨e, τ, s3, hτ⟩⟩
  obtain ⟨U, B', C, u1, -, u2⟩ := xn p Y E j κ W hj hi hκ hK T B hW Ω (RingHom.id Ω)
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ U u1
    (ex p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ hF U C u1 fun e he => ?_)
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial he fun _ => rfl
  exact ⟨τ, v1, v2, by simp⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
