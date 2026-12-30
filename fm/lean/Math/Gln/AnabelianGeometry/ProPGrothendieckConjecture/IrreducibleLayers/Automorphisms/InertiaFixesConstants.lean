import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.CompactAutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CommonInertia.SmallLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenSubgroupIntegralElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem exists_continuous_hom_algEquiv_of_fixes {F L Ω E : Type} [Field F] [Field L] [Field Ω] [Algebra F Ω] [Algebra L Ω] [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic L Ω] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* (Ω ≃ₐ[F] Ω)) (c : Continuous π) (h : ∀ e x, π e (algebraMap L Ω x) = algebraMap L Ω x) : ∃ ρ : E →* (Ω ≃ₐ[L] Ω), Continuous ρ ∧ ∀ e, (ρ e).toRingEquiv = (π e).toRingEquiv := by
  refine ⟨.mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) (h e)) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x, ?_, fun _ => rfl⟩
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  have : {t : Ω ≃ₐ[F] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
  exact Filter.mem_of_superset (c.continuousAt this) fun e h => hS _ h
section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] [Algebra.IsAlgebraic K k] (A : Set Ω)
theorem f1_int (c : k) : IsIntegral K (algebraMap k Ω c) := (Algebra.IsIntegral.isIntegral c).algebraMap
theorem f1_alg [Algebra.IsAlgebraic (adjoin k A) Ω] : Algebra.IsAlgebraic (adjoin K A) Ω := by
  have h : adjoin k A ≤ (algebraicClosure (adjoin K A) Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff'.2 (f1_int (K := K) c).tower_top :=
    adjoin_le_iff.2 fun x m => (algebraicClosure (adjoin K A) Ω).algebraMap_mem ⟨x, subset_adjoin _ _ m⟩
  have : Algebra.IsAlgebraic (algebraicClosure (adjoin K A) Ω) Ω := (hs_alg h :)
  exact .trans _ (algebraicClosure (adjoin K A) Ω) _
theorem mem_integralClosure_adjoin_iff (x : Ω) : x ∈ integralClosure (Algebra.adjoin K A) Ω ↔ x ∈ integralClosure (Algebra.adjoin k A) Ω := by
  have up : ∀ {R S : Subring Ω}, R ≤ S → ∀ {x : Ω}, IsIntegral R x → IsIntegral S x := fun l _ h => IsIntegral.map_of_comp_eq (Subring.inclusion l) (RingHom.id Ω) rfl h
  refine ⟨up (R := (Algebra.adjoin K A).toSubring) (S := (Algebra.adjoin k A).toSubring) (Algebra.adjoin_le (S := (Algebra.adjoin k A).restrictScalars K) Algebra.subset_adjoin), fun h => ?_⟩
  have l : Algebra.adjoin k A ≤ { (integralClosure (Algebra.adjoin K A) Ω).toSubsemiring with algebraMap_mem' := fun c => (f1_int (K := K) c).tower_top } :=
    Algebra.adjoin_le fun y hy => (integralClosure (Algebra.adjoin K A) Ω).algebraMap_mem ⟨y, Algebra.subset_adjoin hy⟩
  exact isIntegral_trans (A := integralClosure (Algebra.adjoin K A) Ω) x (up (R := (Algebra.adjoin k A).toSubring) (S := (integralClosure _ Ω).toSubring) l h)
theorem f1_fix (R : Subalgebra K Ω) (m : Ideal (integralClosure R Ω)) (hm : m ≠ ⊤) (s : Ω ≃ₐ[K] Ω) (h : ∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) (hA : ∀ x ∈ A, s x = x) :
    ∃ t : Ω ≃ₐ[adjoin k A] Ω, ∀ x, t x = s x := by
  have c : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω c := fun c => by_contra fun n => by
    have i := f1_int (K := K) (Ω := Ω) c
    have i' := i.map s
    exact hm (m.eq_top_of_unit_mem _ ⟨_, (i'.sub i).inv.tower_top⟩ (h ⟨_, i.tower_top⟩ ⟨_, i'.tower_top⟩ rfl) (Subtype.ext (inv_mul_cancel₀ (sub_ne_zero.2 n))))
  exact ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => (adjoin_le_iff.2 hA : _ ≤ (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField c) x.2, fun _ => rfl⟩
omit [Algebra.IsAlgebraic K k] in
theorem f1_cst [IsAlgClosed k] (x : Ω) (h : IsAlgebraic K x) : ∃ c, algebraMap k Ω c = x :=
  minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (h.tower_top k).isIntegral))
end
theorem f1_of (z1 : ProPGrothendieck.IR.Z1) (hif : ProPGrothendieck.IR.IrreducibleLayersCriterion) : ProPGrothendieck.IR.F1 := by
  rintro p _ hp k _ _ K _ sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ⟨S, ar⟩ gl
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij hj
  have := f1_alg (K := K) (k := k) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨ϖ, w1, w2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin K (A : Set Ω)) π hπ fun e x =>
    (π e).commutes ⟨x, (adjoin_le_iff.2 (subset_adjoin k _) : _ ≤ (adjoin k (A : Set Ω)).restrictScalars K) x.2⟩
  replace w2 : ∀ e x, ϖ e x = π e x := fun e => DFunLike.congr_fun (w2 e)
  obtain ⟨H, _, _, _, _, μ, ρ, δ, N, _, i, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3⟩ := f1_grp z1 (irreducibleLayersFiniteIndex_of_gram universalStatement_holds foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds)) Y j κ ϖ _ hj
    (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ) w1 (cyclotomicCharacter.continuous p _ Ω) (hk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans ((forall_congr' fun x => by rw [w2]; rfl).trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm))
    (fun d => MulEquiv.ext fun u => ij (by rw [hκ]; simp)) (f1_mono (by exact fun c ⟨e, h⟩ => ⟨_, ⟨e, rfl⟩, funext fun q => ij (by rw [h, hκ])⟩) gl)
    ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun s m => by
      obtain ⟨c, u, v, w⟩ := ar s.toRingEquiv m fun z o => (s.restrictScalars K).commutes ⟨z, o⟩
      refine ⟨c, u, v, fun e => (w e).imp fun e' r => ⟨eq_mul_inv_of_mul_eq (MulEquiv.ext fun y => ij ((hκ _ _).trans (r.2 y _ (hκ e y)).symm)), eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => ?_)⟩⟩
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, w2, w2]
      exact r.1 z⟩)
  obtain ⟨B, AB, hB, ic⟩ := exists_integral_element_cutting_open_subgroup A _ a5
  have le : adjoin K (A : Set Ω) ≤ adjoin K (B : Set Ω) := adjoin.mono _ _ _ AB
  have := hs_alg le
  obtain ⟨σ, s1, s2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin K (B : Set Ω)) (ρ.comp N.subtype) (a3.comp continuous_subtype_val) fun n x => (hB _).1 ⟨n, n.2, rfl⟩ x x.2
  have s3 : ∀ n x, σ n x = ρ n x := fun n => DFunLike.congr_fun (s2 n)
  have su : Function.Surjective σ := fun s => by
    obtain ⟨n, m, e⟩ := (hB (.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩)).2 fun x u => s.commutes ⟨x, u⟩
    exact ⟨⟨n, m⟩, AlgEquiv.ext fun x => (s3 _ x).trans (DFunLike.congr_fun e x)⟩
  have kr : σ.ker = i.range := SetLike.ext fun n : N => (AlgEquiv.ext_iff.trans ((forall_congr' fun x => by rw [s3]; rfl).trans (AlgEquiv.ext_iff (f := ρ n) (g := 1)).symm)).trans (a8 n)
  have sL : IsSubPadic p (adjoin K (B : Set Ω)) := vs_holds₂ p K _ (fg_top_iff.2 (essFiniteType_iff.2 ⟨B, rfl⟩)) sK
  have ι := (emb p Ω _ sL).1
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (B : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 :=
    exists_ringEquiv_of_mem_iff_subalgebra fun x => ((ic x).trans (mem_integralClosure_adjoin_iff _ x)).symm
  have gc : SurfaceActionLimitTower.IsCompleteCurveGroup₂ p σ := ((hif p K hp sK Ω Q N _ B _ i σ rfl rfl a6 a7 s1 su kr (fun m hm s h => by
      obtain ⟨t, ht⟩ := f1_fix (k := k) A _ m hm.ne_top (s.restrictScalars K) h fun x o => s.commutes ⟨x, subset_adjoin _ _ (AB o)⟩
      replace ht : ∀ x, t x = s x := ht
      obtain ⟨e, rfl, c⟩ := hu (m.comap φ) (Ideal.comap_isMaximal_of_equiv φ) t fun y z o => by
        rw [Ideal.mem_comap, map_sub]
        exact h _ _ (by rw [hφ, hφ, o, ht])
      have k1 : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, c, mul_inv_cancel_right]; rfl)
      refine ⟨⟨δ e, b2 e k1 ((hB _).2 fun x o => by rw [w2, ht]; exact s.commutes ⟨x, o⟩)⟩, AlgEquiv.ext fun x => by rw [s3, (a1 e).2, w2, ht], fun q => mul_inv_eq_iff_eq_mul.1 ?_⟩
      rw [← a9, (a1 e).1, k1]
      rfl) g a b hs hpro (fun n c h => by
      obtain rfl : c = μ n := funext fun q => a7 ((h q).trans (a9 n q).symm)
      rw [s2]
      exact b1 n n.2)).1 (f1_mono (by
      rintro _ ⟨_, ⟨e, m, rfl⟩, rfl⟩
      refine ⟨⟨δ e, m⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => ?_, fun y => by rw [← a9, (a1 e).1]⟩
      obtain ⟨c, rfl⟩ := f1_cst (k := k) x o
      rw [s3, (a1 e).2, w2]
      exact ((π e).restrictScalars k).commutes c) b3)).1
  obtain ⟨T, hT, ev⟩ := familyTower_holds p Y Ω _ N i σ (μ.comp N.subtype) ι ⟨a6, a7, s1, by rw [σ.range_eq_top.2 su]; exact isOpen_univ, kr, a9⟩ gc
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs ι hj ij hπ ho hk hκ T hT fun e => ?_
  obtain ⟨τ, o⟩ := MarkedSurfaceGroups.exists_tower_lift (sg_tp_generators Y) ι sL T hT ρ μ a2 N a4 σ su s1 s3 (fun C => by
    obtain ⟨U, hU⟩ := ev C
    filter_upwards [U.isOpen.mem_nhds U.one_mem] with n m
    exact (hU n m).imp fun τ o => ⟨fun c => by rw [← s3]; exact o.1 c, o.2⟩) (δ e)
  rw [(a1 e).1, (a1 e).2] at o
  exact ⟨τ, fun c => by rw [← w2]; exact o.1 c, o.2⟩
end ProPGrothendieck.IR
