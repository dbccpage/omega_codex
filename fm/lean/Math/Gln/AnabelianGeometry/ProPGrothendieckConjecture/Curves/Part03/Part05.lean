import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FieldOfDefinition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedFieldGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.SmallLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower

noncomputable section
namespace ProPGrothendieck.CurveTowers
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.SurfaceActionLimitTower.M
section
variable {p : ℕ} [Fact p.Prime] {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group E] {M : IntermediateField (PadicAlgCl p) Ω}
theorem e3_tw (Y : ClosedProPSurfaceGroup p) {h : Ge M →* Y.Q} (G : HyperbolicCurves.IsProPCurveGroup p ∅ h) : ∃ (T : BranchedGaloisCover (PadicAlgCl p) Y.Q) (ε : T.KK →+* Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ c : PadicAlgCl p, ε (algebraMap _ _ c) = algebraMap _ _ c) ∧
    (∀ u z, ε (T.af (h u) z) = u.1 (ε z)) ∧ ∀ x, x ∈ Set.range ε ↔ ∀ s ∈ h.ker, s.1 x = x := by
  obtain ⟨hC, c, s, hk⟩ := G
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨c, s, hk.ge, hk ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨ι', hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom (Algebra.ofId (PadicAlgCl p) Ω)
  let ι := ι'.toRingEquiv
  have : IsAlgClosed (algebraicClosure (PadicAlgCl p) Ω) := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  obtain ⟨⟨T0, e, hR⟩, -⟩ := br1_holds p _ Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq
  have h2 := (gk_holds p _ Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq ⟨ι.symm⟩ T0 e hR).2 hk
  obtain ⟨T, J, t1, t2, t3⟩ : ∃ (U : BranchedGaloisCover (PadicAlgCl p) Y.Q) (J : T0.KK ≃+* U.KK), U.IsFreeOnPlacesWithGenus Y.g ∧ (∀ c, J (algebraMap _ _ (ι c)) = algebraMap _ _ c) ∧ ∀ d z, J (T0.af d z) = U.af d (J z) := by
    obtain ⟨T, J, hJ⟩ := bcx_holds _ (PadicAlgCl p) Y.Q (ι.symm : _ →+* _) T0
    have h3 : ∀ c, J (algebraMap _ _ (ι c)) = algebraMap _ _ c := fun c => (hJ.cst _).trans (congrArg _ (ι.symm_apply_apply c))
    refine ⟨T, RingEquiv.ofBijective J ⟨J.injective, fun z => ?_⟩, ((glu_holds₂ _ _ Y.Q _ T0 T0 T T J J hJ hJ).2.2.2.2 _).1 h2, h3, hJ.eqv⟩
    have : adjoin (PadicAlgCl p) (Set.range J) ≤ J.fieldRange.toIntermediateField fun c => ⟨_, h3 c⟩ := adjoin_le_iff.2 fun _ h => h
    exact this (hJ.gen ▸ mem_top)
  refine ⟨T, e.toRingHom.comp J.symm.toRingHom, t1, fun c => ?_, fun u z => ?_, fun x => ?_⟩
  · show e (J.symm _) = _
    rw [← t2, J.symm_apply_apply, e.commutes]
    exact hι c
  · obtain ⟨z, rfl⟩ := J.surjective z
    show e (J.symm _) = u.1 (e (J.symm _))
    rw [← t3, J.symm_apply_apply, J.symm_apply_apply, hR.2]
  · rw [← hR.1]
    exact ⟨fun ⟨z, a⟩ => ⟨_, a⟩, fun ⟨z, a⟩ => ⟨J z, (congrArg e (J.symm_apply_apply z)).trans a⟩⟩
theorem e3_ext (hC : Cv M ∅) (S : Finset Ω) : ∃ c : Finset (PadicAlgCl p), ∀ σ : RingAut (PadicAlgCl p), (∀ a ∈ c, σ a = a) →
    ∃ s : RingAut Ω, (∀ a, s (algebraMap _ Ω a) = algebraMap _ Ω (σ a)) ∧ ∀ z ∈ S, s z = z := by
  obtain ⟨⟨G, rfl⟩, -, -, al, -⟩ := hC
  have : Algebra.IsAlgebraic (Algebra.adjoin (PadicAlgCl p) (G : Set Ω)) Ω := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨t, ts, tb⟩ := exists_isTranscendenceBasis_subset (R := PadicAlgCl p) (G : Set Ω)
  have := (G.finite_toSet.subset ts).fintype
  have tb' := tb.comp_equiv (Fintype.equivFin t).symm
  have := tb'.isAlgebraic_field
  obtain ⟨C, h⟩ := exists_extension_of_constants_fixing_finset tb'.1 S
  exact ⟨C, fun σ c => (h σ c).imp fun s a => ⟨a.1, fun z m => a.2 z (.inr m)⟩⟩
theorem base_field_isSubPadic {Q : Type} [Group Q] {ι : κ →+* PadicAlgCl p} {h : Ge M →* Q} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (hC : Cv M ∅) (lo : Lo ι h j π) : IsSubPadic p K := by
  classical
  obtain ⟨⟨G, hG⟩, -, -, al, -⟩ := hC
  obtain ⟨S, hS⟩ := lo
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F := adjoin ℚ_[p] ((S ∪ G : Finset Ω) : Set Ω)
  let A := algebraicClosure F Ω
  have le : ∀ z ∈ M, z ∈ A := hG.ge.trans ((adjoin_le_iff (T := A.toSubfield.toIntermediateField fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algebraMap (A := Ω)).tower_top F))).2 fun z m =>
      A.algebraMap_mem ⟨z, subset_adjoin _ _ (Finset.mem_union_right _ m)⟩)
  have : Algebra.IsAlgebraic F Ω := ⟨fun x => ((al.1 x).ringHom_of_comp_eq ((algebraMap M Ω).codRestrict A fun z => le z z.2) (RingHom.id Ω) (RingHom.injective _) rfl).restrictScalars F⟩
  have := isGalois_of_isAlgebraic_intermediateField F
  refine ⟨F, inferInstance, inferInstance, fg_top_iff.2 (essFiniteType_iff.2 ⟨_, rfl⟩), ⟨((algebraMap (PadicAlgCl p) Ω).comp (ι.comp (algebraMap K κ))).codRestrict F fun c => ?_⟩⟩
  obtain ⟨w, hw⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F) (algebraMap _ Ω (ι (algebraMap K κ c)))).2 fun s => by
    obtain ⟨e, ⟨g, g1, g2⟩, -⟩ := hS s.toRingEquiv (fun z m => s.commutes ⟨z, subset_adjoin _ _ (Finset.mem_union_left _ m)⟩) fun c => s.commutes (algebraMap ℚ_[p] F c)
    exact (g1 _).trans (by rw [← g2, AlgEquiv.commutes]))
  exact hw ▸ w.2
theorem constants_near_one_act_on_tower (Y : ClosedProPSurfaceGroup p) {ι : κ →+* PadicAlgCl p} {h : Ge M →* Y.Q} {j : Y.Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (G : HyperbolicCurves.IsProPCurveGroup p ∅ h) (lf : GeometricExtensionCompatibility ι h j π) (ji : Function.Injective j)
    (c : E →* MulAut Y.Q) (hc : ∀ e q, j (c e q) = e * j q * e⁻¹) : ∃ (T : BranchedGaloisCover (PadicAlgCl p) Y.Q) (B : Finset T.KK) (C : Finset (PadicAlgCl p)), T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin (PadicAlgCl p) B = fx (PadicAlgCl p) T.af ⊤ ∧
      ∀ (s : RingAut (PadicAlgCl p)) e, (∀ z ∈ C, s z = z) → (∀ z, s (ι z) = ι (π e z)) → ∃ τ, T.LiesOverWithActionFixing s τ (c e) B := by
  classical
  obtain ⟨T, ε, t1, t2, t3, t4⟩ := e3_tw Y G
  obtain ⟨S, hS⟩ := lf
  obtain ⟨B, hB, -⟩ := liftsDifferByInner_holds p _ Y.Q (tp Y.a) (tp Y.b) T
  obtain ⟨C, hC⟩ := e3_ext G.1 (S ∪ B.image ε)
  refine ⟨T, B, C, t1, hB, fun s e s1 s2 => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hC s s1
  have kp : ∀ (γ : RingAut Ω) e, (∀ z ∈ S, γ z = z) → ExtendsImageOnConstants ι π γ e → ∀ z, γ z ∈ Set.range ε → z ∈ Set.range ε := fun γ e a b z m => (t4 z).2 fun u n => by
    obtain ⟨q, x⟩ := hS γ a e b
    obtain ⟨v, v1, v2⟩ := x u
    rw [MonoidHom.mem_ker.1 n, map_one, mul_one, mul_inv_cancel, ← map_one j, ji.eq_iff, conj_eq_one_iff] at v2
    exact γ.injective ((v1 z).symm.trans ((t4 _).1 m v v2))
  have a : ∀ z ∈ S, γ z = z := fun z m => g2 z (Finset.mem_union_left _ m)
  have b : ExtendsImageOnConstants ι π γ e := ⟨s, g1, fun y => (s2 y).symm⟩
  obtain ⟨τ, hτ⟩ := th_res γ ε fun z => ⟨kp γ e a b z, fun m => kp γ.symm e⁻¹ (fun z m => γ.symm_apply_eq.2 (a z m).symm)
    ⟨s.symm, fun x => γ.symm_apply_eq.2 (by rw [g1, s.apply_symm_apply]), fun y => s.eq_symm_apply.2 (by
      rw [s2, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply])⟩ _ (by rwa [γ.symm_apply_apply])⟩
  obtain ⟨q, x⟩ := hS γ a e b
  refine ⟨T.af q * τ, fun y => ?_, fun d z => ?_, fun z m => ?_⟩
  · rw [RingAut.mul_apply, show τ (algebraMap _ _ y) = algebraMap _ _ (s y) from ε.injective (by rw [hτ, t2, t2, g1]), T.lin.1]
  · obtain ⟨u, rfl⟩ := G.2.2.1 d
    obtain ⟨v, v1, v2⟩ := x u
    rw [RingAut.mul_apply, RingAut.mul_apply, show τ (T.af (h u) z) = T.af (h v) (τ z) from ε.injective (by rw [hτ, t3, t3, hτ, v1]), ← ji (v2.trans (hc _ _).symm),
      ← RingAut.mul_apply, ← RingAut.mul_apply (T.af _) (T.af q), ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rw [RingAut.mul_apply, show τ z = z from ε.injective (by rw [hτ, g2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))])]
    exact (tower_mem_fixedField_top_iff T z).1 (hB ▸ subset_adjoin _ _ m) q
end
theorem e3_holds : ProPGrothendieck.CurveTowers.E3 := by
  intro p _ g K κ Ω Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M ι h j π a b hp hs G hj hi hπ ho hk lo lf
  classical
  have : CharZero κ := ι.charZero
  have : CharZero K := (algebraMap K κ).charZero
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  have : IsGalois K κ := {}
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have := G.1.2.2.2.1
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨c, hc⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p :=
    { Q := Q, g := g, a := a, b := b, odd := hp, sf := hs
      pro := fun U => by
        obtain ⟨N, -, -, ⟨e, he⟩, hN⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M hq U U.isOpen U.one_mem
        exact exists_eq_pow_of_dvd_prime_pow Fact.out (he ▸ Subgroup.index_dvd_of_le hN) }
  have mA : ∀ z : κ, z ∈ CoordinateIntegralClosure K (Fin.elim0 : Fin 0 → κ) := fun z => (Algebra.IsIntegral.isIntegral (R := K) z).tower_top
  let W : Ba Y E j c :=
    { K := K, k := κ, N := κ, Φ := π, d := 0, t := Fin.elim0, S := ∅, x := Subalgebra.val _
      tb := (algebraicIndependent_empty_type (K := K)).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => (mA z).isAlgebraic⟩
      fix := fun z => by
        rw [Set.range_eq_empty, Finset.coe_empty, Set.empty_union, adjoin_empty, InfiniteGalois.mem_bot_iff_fixed]
        exact (ho.forall (p := fun f => f z = z)).symm
      opn := fun z => (stabilizer_isOpen_of_isIntegral (K := K) z).preimage hπ
      trivialOnSurfaceGroup := fun q => hk.ge ⟨q, rfl⟩
      un := fun n hn e H => by
        obtain ⟨q, rfl⟩ := hk.le (show e ∈ π.ker from AlgEquiv.ext fun y => by_contra fun ne => hn ((Ideal.eq_top_iff_one _).2 (by
          have := n.mul_mem_left ⟨(π e y - y)⁻¹, mA _⟩ (H ⟨y, mA y⟩ ⟨_, mA _⟩ rfl)
          convert this using 1
          exact Subtype.ext (inv_mul_cancel₀ (sub_ne_zero.2 ne)).symm)))
        exact ⟨q, MulEquiv.ext fun u => hi (by rw [hc]; simp)⟩ }
  obtain ⟨T, B, C, hT, hB, hF⟩ := constants_near_one_act_on_tower Y G lf hi c hc
  obtain ⟨C', hC'⟩ := fieldOfDefinition_holds p Y _ T hT ⟨RingHom.id _⟩ B
  let _ := ι.toAlgebra
  obtain ⟨w, hw⟩ := exists_isTranscendenceBasis κ (PadicAlgCl p)
  obtain ⟨n, L, u, _, hu, hC, hL⟩ := exists_subfield_extend_ringAut_fix_basis hw (C ∪ C')
  obtain ⟨U, B', D, u1, -, u2⟩ := D2_of_LX_GP oneFibre_LX_holds oneFibre_GP_holds p Y E j c W hj hi hc κ L (RingHom.id κ) n u hu (by
    obtain ⟨T₁, J, hE, hT₁, hJ, hr⟩ := hC' L (algebraMap L _) fun a ha => ⟨⟨a, hC a (Finset.mem_union_right _ ha)⟩, rfl⟩
    obtain ⟨A, hA, hA'⟩ := exists_finset_adjoin_eq_fixedField _ T₁ T J hE B hB hJ
    refine ⟨T₁, A, C.preimage Subtype.val Subtype.val_injective.injOn ∪ Finset.univ.image u, hT₁, hA', fun s₁ e _ h1 h2 => ?_⟩
    obtain ⟨s, e1, -⟩ := hL s₁ fun l => h1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
    obtain ⟨τ, hτ⟩ := hF s e (fun z hz => (e1 ⟨z, hC z (Finset.mem_union_left _ hz)⟩).trans (congrArg Subtype.val (h1 _ (Finset.mem_union_left _ (Finset.mem_preimage.2 hz)))))
      fun z => (e1 (algebraMap κ L z)).trans (congrArg Subtype.val (h2 z))
    obtain ⟨τ₀, h5, h6⟩ := hr s₁ s τ (c e) (fun a => (e1 a).symm) ⟨hτ.1, hτ.2.1, by simp⟩
    exact ⟨τ₀, h5.1, h5.2.1, fun z hz => J.injective ((h6 z).trans (hτ.2.2 _ (hA z hz)))⟩)
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p κ Q (tp a) (tp b) K E j π c (sg_tp_generators Y) hs ⟨ι⟩ hj hi hπ ho hk hc U u1
    (openSubgroupExtension_holds p Y κ K E j π c (sg_tp_generators Y) hs ⟨ι⟩ hj hi hπ ho hk hc (base_field_isSubPadic G.1 lo) U D u1 fun e he => ?_)
  obtain ⟨τ, v1, v2, -⟩ := u2 (π e).toRingEquiv e trivial he fun _ => rfl
  exact ⟨τ, v1, v2, by simp⟩
end ProPGrothendieck.CurveTowers
