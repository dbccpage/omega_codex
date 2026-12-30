import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Normalizer.OpenPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InertiaFixesConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.FrattiniOpen

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem f0_one {p g : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin g → Q} (hs : IsProPSurfaceGroup p a b) {G : Set (Q → Q)} (gl : IrreducibleOnCofinalLayers p G) : G1 p G := by
  obtain ⟨V, o, ph⟩ := exists_isOpen_frattini hs
  obtain ⟨O, le, cr, ir⟩ := exists_irreducible_layer_le gl V o
  exact ⟨O, cr, fun f c => le.trans (ph f c), ir⟩
theorem f0_main (z1 : ProPGrothendieck.IR.Z1) (bp : SingleIrreducibleLayerTheorem) : F0 := by
  rintro p _ k _ _ _ T hp hc hT Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ⟨S, ar⟩ gl -
  obtain ⟨K, _, sK, pK, tK, -⟩ := f0_fld p hc hT
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij hj
  have := f1_alg (K := K) (k := k) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨ϖ, w1, w2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin K (A : Set Ω)) π hπ fun e x =>
    (π e).commutes ⟨x, (adjoin_le_iff.2 (subset_adjoin k _) : _ ≤ (adjoin k (A : Set Ω)).restrictScalars K) x.2⟩
  replace w2 : ∀ e x, ϖ e x = π e x := fun e => DFunLike.congr_fun (w2 e)
  obtain ⟨H, _, _, _, _, μ, ρ, δ, N, _, i, a1, a2, a3, a4, a5, a6, a7, a8, a9, b2, b3⟩ := f0_grp z1 (irreducibleLayersFiniteIndex_of_gram universalStatement_holds foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds)) Y j κ ϖ hj
    (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ) w1 (hk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans ((forall_congr' fun x => by rw [w2]; rfl).trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm))
    (fun d => MulEquiv.ext fun u => ij (by rw [hκ]; simp)) (f1_mono (by exact fun c ⟨e, h⟩ => ⟨_, ⟨e, rfl⟩, funext fun q => ij (by rw [h, hκ])⟩) gl)
    ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun s m => by
      obtain ⟨c, u, w⟩ := ar s.toRingEquiv m fun z o => (s.restrictScalars K).commutes ⟨z, tK o⟩
      refine ⟨c, u, fun e => (w e).imp fun e' r => ⟨eq_mul_inv_of_mul_eq (MulEquiv.ext fun y => ij ((hκ _ _).trans (r.2 y _ (hκ e y)).symm)), eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => ?_)⟩⟩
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
  have gc : SurfaceActionLimitTower.IsCompleteCurveGroup₂ p σ := bp p K hp pK Ω Q N _ B _ i σ rfl rfl a6 a7 s1 su kr (fun m hm s h => by
      obtain ⟨t, ht⟩ := f1_fix (k := k) A _ m hm.ne_top (s.restrictScalars K) h fun x o => s.commutes ⟨x, subset_adjoin _ _ (AB o)⟩
      replace ht : ∀ x, t x = s x := ht
      obtain ⟨e, rfl, c⟩ := hu (m.comap φ) (Ideal.comap_isMaximal_of_equiv φ) t fun y z o => by
        rw [Ideal.mem_comap, map_sub]
        exact h _ _ (by rw [hφ, hφ, o, ht])
      have k1 : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, c, mul_inv_cancel_right]; rfl)
      refine ⟨⟨δ e, b2 e k1 ((hB _).2 fun x o => by rw [w2, ht]; exact s.commutes ⟨x, o⟩)⟩, AlgEquiv.ext fun x => by rw [s3, (a1 e).2, w2, ht], fun q => mul_inv_eq_iff_eq_mul.1 ?_⟩
      rw [← a9, (a1 e).1, k1]
      rfl) g a b hs hpro (f0_one hs (f1_mono (by
      rintro _ ⟨_, ⟨e, m, rfl⟩, rfl⟩
      refine ⟨⟨δ e, m⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => ?_, fun y => by rw [← a9, (a1 e).1]⟩
      obtain ⟨c, rfl⟩ := f1_cst (k := k) x o
      rw [s3, (a1 e).2, w2]
      exact ((π e).restrictScalars k).commutes c) b3))
  obtain ⟨T, hT, ev⟩ := familyTower_holds p Y Ω _ N i σ (μ.comp N.subtype) ι ⟨a6, a7, s1, by rw [σ.range_eq_top.2 su]; exact isOpen_univ, kr, a9⟩ gc
  refine SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ E j π κ (sg_tp_generators Y) hs ι hj ij hπ ho hk hκ T hT fun e => ?_
  obtain ⟨τ, o⟩ := MarkedSurfaceGroups.exists_tower_lift (sg_tp_generators Y) ι sL T hT ρ μ a2 N a4 σ su s1 s3 (fun C => by
    obtain ⟨U, hU⟩ := ev C
    filter_upwards [U.isOpen.mem_nhds U.one_mem] with n m
    exact (hU n m).imp fun τ o => ⟨fun c => by rw [← s3]; exact o.1 c, o.2⟩) (δ e)
  rw [(a1 e).1, (a1 e).2] at o
  exact ⟨τ, fun c => by rw [← w2]; exact o.1 c, o.2⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
