import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FunctionFieldGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.FiniteIndexSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.ClosedCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
theorem exists_algEquiv_adjoin_of_fixes₃ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A : Set Ω} (s : Ω ≃+* Ω) (a : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω c) (b : ∀ z ∈ A, s z = z) :
    ∃ t : Ω ≃ₐ[adjoin K A] Ω, ⇑t = s ∧ t.toRingEquiv = s :=
  ⟨.ofRingEquiv (f := s) fun x => (adjoin_le_iff (T := (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField a)).2 b x.2, rfl, rfl⟩
theorem mem_integralClosure_adjoin_iff_of_isAlgebraic {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (K : Subfield k) [Algebra.IsAlgebraic K k] (A : Set Ω) (z : Ω) :
    z ∈ integralClosure (Algebra.adjoin K A) Ω ↔ z ∈ integralClosure (Algebra.adjoin k A) Ω := by
  have up : ∀ {R S : Subring Ω}, R ≤ S → ∀ {x : Ω}, IsIntegral R x → IsIntegral S x := fun l _ h => IsIntegral.map_of_comp_eq (Subring.inclusion l) (RingHom.id Ω) rfl h
  refine ⟨up (R := (Algebra.adjoin K A).toSubring) (S := (Algebra.adjoin k A).toSubring) (Algebra.adjoin_le (S := (Algebra.adjoin k A).restrictScalars K) Algebra.subset_adjoin),
    fun h => isIntegral_trans (A := integralClosure (Algebra.adjoin K A) Ω) z (up (R := (Algebra.adjoin k A).toSubring) (S := (integralClosure _ Ω).toSubring) (fun x o => ?_) h)⟩
  induction o using Algebra.adjoin_induction with
  | mem x h => exact (integralClosure (Algebra.adjoin K A) Ω).algebraMap_mem ⟨x, Algebra.subset_adjoin h⟩
  | algebraMap x => exact (Algebra.IsIntegral.isIntegral (R := K) x).algebraMap.tower_top
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
theorem f4_ge {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {R : Subalgebra K Ω} (s : Ω ≃ₐ[L] Ω) (n : Ideal (integralClosure R Ω)) (hn : n ≠ ⊤)
    (h : ∀ y z : integralClosure R Ω, z.1 = s y.1 → z - y ∈ n) : s ∈ Ge L := (mem_Ge_iff_fixes_algebraic _ _).2 fun x m => by_contra fun z => by
  have f : ∀ {y}, IsAlgebraic K y → y ∈ integralClosure R Ω := fun m => m.isIntegral.tower_top
  have m' := isAlgebraic_algEquiv_apply _ s m
  exact hn (n.eq_top_of_unit_mem _ ⟨_, f (m'.sub m).inv⟩ (h ⟨x, f m⟩ ⟨_, f m'⟩ rfl) (Subtype.ext (inv_mul_cancel₀ (sub_ne_zero.2 z))))
theorem exists_isMaximal_inertia_of_ne_top {Ω R S : Type} [Field Ω] [CommRing R] [CommRing S] [Algebra R Ω] [Algebra S Ω] {U : Subalgebra R Ω} {V : Subalgebra S Ω} (h : ∀ z, z ∈ U ↔ z ∈ V) (s : Ω → Ω)
    (n : Ideal U) (hn : n ≠ ⊤) (hs : ∀ y z : U, z.1 = s y → z - y ∈ n) : ∃ m : Ideal V, m.IsMaximal ∧ ∀ y z : V, z.1 = s y → z - y ∈ m := OpenSubgroupCriterionThirdCase.exists_isMaximal_sub_mem_of_ne_top h s n hn hs
theorem f4_of (hif : ProPGrothendieck.IR.IrreducibleLayersCriterion) : ProPGrothendieck.IR.F4 := by
  rintro p _ hp k _ _ K _ sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro
  classical
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  have e1 : j.range ⊔ Subgroup.centralizer (j.range : Set E) = MulAut.conj.range.comap κ := le_antisymm (sup_le (by rintro _ ⟨q, rfl⟩; exact ⟨q, (kj q).symm⟩) fun e a =>
    ⟨1, MulEquiv.ext fun y => ij (by rw [hκ, ← a _ ⟨y, rfl⟩]; simp)⟩) fun e ⟨q, a⟩ => by
      rw [← mul_inv_cancel_left (j q) e]
      refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← hκ, map_mul, map_inv, kj, a, inv_mul_cancel, MulAut.one_apply]
  have e2 : {c : Q → Q | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} = (↑) '' (κ.range : Set (MulAut Q)) := Set.ext fun c =>
    ⟨fun ⟨e, b⟩ => ⟨_, ⟨e, rfl⟩, funext fun y => ij ((hκ e y).trans (b y).symm)⟩, by rintro ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨e, hκ e⟩⟩
  rw [e1, e2, Subgroup.index_comap]
  refine ⟨fun gl => by_contra fun z => ?_, fun gc => ?_⟩
  · have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds
    refine inner_group_not_irreducible_on_layer foxVectorStatement_holds p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs le_rfl ?_ (Gl_of_relIndex_ne_zero_of_conj_range_le g0_holds (irreducibleLayersFiniteIndex_of_gram universalStatement_holds foxVectorStatement_holds jm (gi_of foxVectorStatement_holds jm seriesVanishingAtTorsionPoints_holds)) Y κ.range _ ?_ ?_ le_rfl z gl)
    · rintro _ ⟨q, rfl⟩
      exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
    · rintro _ ⟨e, rfl⟩
      exact (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ).comp (Continuous.prodMk_right e)
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, kj q⟩
  have ak : ∀ c, IsAlgebraic K (algebraMap k Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω := isAlgebraic_of_mem_algebraicClosure (adjoin k (A : Set Ω)) fun x =>
    (adjoin_le_iff (T := (algebraicClosure (adjoin K (A : Set Ω)) Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((ak c).tower_top _))).2
      (fun y o => (algebraicClosure (adjoin K (A : Set Ω)) Ω).algebraMap_mem ⟨y, subset_adjoin _ _ o⟩) x.2
  have ι := (emb p Ω _ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K (adjoin K (A : Set Ω)) sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, B, t1, t2, t3⟩ := curve_group_fixes_function_field_generators p Y Ω _ E j π κ (sg_tp_generators Y) hs ι hj ij hπ ho hk hκ gc
  obtain ⟨C, hC⟩ := OpenSubgroupCriterionThirdCase.oneFibre_MD_holds p Y Ω T t1 ι B fun z o => t2 ▸ subset_adjoin _ _ o
  obtain ⟨D, _, _, _, _, _, i, ρ, μ, Φ, ic, ii, ρc, ρk, hμ, ov, -, sj⟩ := SurfaceZariskiDensity.tower_isAlgebraic_and_exists_lift_of_Ov T (adjoin K (A : Set Ω)) B t2
  have ex : TowerLevels₃.IsGaloisExtensionBy i ρ μ := ⟨ic, ii, ρc, Subgroup.isOpen_of_mem_nhds _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨C, fun s o => by
    obtain ⟨τ, c, v⟩ := hC s.toRingEquiv o
    obtain ⟨u, w, -⟩ := sj s τ c v
    exact ⟨u, w⟩⟩), ρk, hμ⟩
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p Ω
  have h2 := fun u => (h2_action_iff_forall_om_comp_eq_mul a b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ι T t1 hζ (σ := (ρ u).toRingEquiv) (τ := Φ u) ⟨(ov u).1, (ov u).2.1, by simp⟩)
  have dn : ∀ e, ∃ u, ρ u ∈ Ge _ ∧ ⇑(ρ u) = π e ∧ μ u = κ e := fun e => by
    obtain ⟨s, o, -⟩ := exists_algEquiv_adjoin_of_fixes₃ (K := K) (A := A) (π e).toRingEquiv (fun c => (π e).commutes (algebraMap k _ c.1)) fun z o => (π e).commutes ⟨z, subset_adjoin _ _ o⟩
    obtain ⟨τ, v⟩ := t3 e
    obtain ⟨u, rfl, w⟩ := sj s τ _ (o ▸ v)
    refine ⟨u, (mem_Ge_iff_fixes_algebraic _ _).2 fun x m => ?_, o, w⟩
    obtain ⟨c, rfl⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (m.tower_top k)
    exact (congrFun o _).trans ((π e).commutes (algebraMap k _ c))
  have u0 : ∀ s ∈ Ge (adjoin K (A : Set Ω)), ∃ t : Ω ≃ₐ[adjoin k (A : Set Ω)] Ω, ⇑t = s := fun s m =>
    (exists_algEquiv_adjoin_of_fixes₃ s.toRingEquiv (fun c => (mem_Ge_iff_fixes_algebraic _ _).1 m _ (ak c)) fun z o => s.commutes ⟨z, subset_adjoin _ _ o⟩).imp fun _ h => h.1
  have up : ∀ u, ρ u ∈ Ge _ → ∃ e, ⇑(π e) = ρ u ∧ κ e = μ u := fun u m => by
    obtain ⟨t, o⟩ := u0 _ m
    obtain ⟨e, rfl⟩ := ho t
    obtain ⟨v, -, x, y⟩ := dn e
    obtain ⟨q, w⟩ := ρk.le (show u * v⁻¹ ∈ ρ.ker by simp [show ρ u = ρ v from DFunLike.coe_injective (x.trans o).symm])
    refine ⟨j q * e, by rw [map_mul, show π (j q) = 1 from hk.ge ⟨q, rfl⟩, one_mul, o], ?_⟩
    rw [map_mul, kj, ← y, ← inv_mul_cancel_right u v, ← w, map_mul]
    exact congrArg (· * _) (MulEquiv.ext fun x => ii (by rw [hμ]; simp))
  refine ⟨⟨A ∪ C, fun s o m => ?_⟩, (irreducibleOnCofinalLayers_of_relIndex_eq_zero hif sK A ι Y ex ?_ (fun u c o => ?_) κ.range (le_antisymm ?_ ?_)).2 T t1 fun u => ⟨Φ u, (ov u).1, (ov u).2.1, by simp⟩⟩
  · obtain ⟨t, -, rfl⟩ := exists_algEquiv_adjoin_of_fixes₃ (K := K) (A := A) s (fun c => m c c.2) fun z h => o z (Finset.mem_union_left _ h)
    obtain ⟨τ, c, v⟩ := hC _ fun z h => o z (Finset.mem_union_right _ h)
    obtain ⟨u, rfl, -⟩ := sj t τ c v
    refine ⟨μ u, TowerLevels₃.continuous_action_of_isGaloisExtensionBy ex u, h2 u, fun e => ?_⟩
    obtain ⟨w, x, y, z⟩ := dn e
    obtain ⟨e', x', y'⟩ := up (u * w * u⁻¹) (by simpa only [map_mul, map_inv] using (Ge_normal₃ _).conj_mem _ x (ρ u))
    refine ⟨e', fun c => by simp [x', ← y], fun c d h => ?_⟩
    rw [← hκ, ij.eq_iff] at h ⊢
    simp [h, y', z]
  · rintro s ⟨n, hn, h⟩ -
    obtain ⟨t, o⟩ := u0 s (f4_ge s n hn.ne_top h)
    obtain ⟨n', h1, h3⟩ := exists_isMaximal_inertia_of_ne_top (U := integralClosure (Algebra.adjoin K (A : Set Ω)) Ω) (V := integralClosure (Algebra.adjoin k (A : Set Ω)) Ω) (mem_integralClosure_adjoin_iff_of_isAlgebraic K _) s n hn.ne_top h
    obtain ⟨e, rfl, h4⟩ := hu n' h1 t (o ▸ h3)
    obtain ⟨u, -, x, y⟩ := dn e
    exact ⟨u, DFunLike.coe_injective (x.trans o), y.trans (MulEquiv.ext fun q => ij (by rw [hκ, h4, mul_inv_cancel_right]; rfl))⟩
  · rw [show c = μ u from funext fun y => ii ((o y).trans (hμ u y).symm)]
    exact h2 u
  · rintro _ ⟨e, rfl⟩
    obtain ⟨u, x, -, y⟩ := dn e
    exact ⟨u, x, y⟩
  · rintro _ ⟨u, m, rfl⟩
    exact (up u m).imp fun _ h => h.2
end ProPGrothendieck.IR
