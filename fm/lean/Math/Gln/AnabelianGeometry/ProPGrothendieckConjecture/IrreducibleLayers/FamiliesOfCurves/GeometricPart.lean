import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FinitelyFixedStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.IntegralClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InertiaFixesConstants

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionThirdCase Cardinal
theorem family_geometric_part {p : ℕ} [Fact p.Prime] {r d : ℕ} (hp : p ≠ 2) (K k : Type) [Field K] [CharZero K] [Field k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k] (hK : IsSubPadic p K)
    (H : IR.ForallAlgClosedBaseSetting p k fun g t _ _ c i => g = r → t = d → c → ¬ i) : IR.ForallClosedSurfaceGroupSetting p K fun g t _ c i => g = r → t = d → c → ¬ i := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu g a b hs hP hh hg ht gc ix
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let θ : k →ₐ[K] Ω := IsAlgClosed.lift
  let _ := θ.toRingHom.toAlgebra
  have : IsScalarTower K k Ω := .of_algebraMap_eq fun c => (θ.commutes c).symm
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hP, sf := hs }
  have hΩ := (emb p Ω _ (oneFibre_SF_holds p _ (adjoin K (A : Set Ω)) hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, t1, t2⟩ := oneFibre_G2_holds p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ gc
  have le : adjoin K (A : Set Ω) ≤ (adjoin k (A : Set Ω)).restrictScalars K := adjoin_le_iff.2 (subset_adjoin k _)
  have : Algebra.IsAlgebraic (adjoin k (A : Set Ω)) Ω := (hs_alg le :)
  have up : ∀ s : Ω ≃ₐ[adjoin k (A : Set Ω)] Ω, ∃ t ∈ Ge (adjoin K (A : Set Ω)), ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun x u => by
      obtain ⟨c, rfl⟩ := f1_cst (k := k) x u
      exact (s.restrictScalars k).commutes c, fun _ => rfl⟩
  have : CompactSpace ((Ge _).comap π) := isCompact_iff_compactSpace.1 ((isClosed_Ge _).preimage hπ).isCompact
  obtain ⟨j', jj⟩ : ∃ j' : Q →* (Ge _).comap π, ∀ q, (j' q).1 = j q := ⟨j.codRestrict _ fun q => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)]; exact one_mem _, fun _ => rfl⟩
  obtain ⟨π', pp⟩ := exists_subgroup_hom_algEquiv_of_fixes (L := adjoin k (A : Set Ω)) π ((Ge _).comap π) fun e he =>
    algEquiv_fixes_adjoin_of_fixes_generators _ _ (fun c => (mem_Ge_iff_fixes_algebraic _ _).1 (Subgroup.mem_comap.1 he) _ (f1_int c).isAlgebraic) fun y hy => (π e).commutes ⟨y, subset_adjoin _ _ hy⟩
  have su : Function.Surjective π' := fun s => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl⟩ := ho t
    exact ⟨⟨e, v⟩, AlgEquiv.ext fun x => (pp _ x).trans (u x)⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 ((hπ.comp continuous_subtype_val).continuousAt (x := (1 : (Ge _).comap π)) this)) fun e h => hS _ fun x m => (pp e x).trans (h x m))
  have kr : π'.ker = j'.range := by
    ext e
    rw [MonoidHom.mem_ker, MonoidHom.mem_range, AlgEquiv.ext_iff]
    simp only [pp, Subtype.ext_iff, jj]
    rw [← MonoidHom.mem_range, ← hk, MonoidHom.mem_ker, AlgEquiv.ext_iff]
    simp only [AlgEquiv.one_apply]
  have jc : Continuous j' := continuous_induced_rng.2 (hj.congr fun q => (jj q).symm)
  have ji : Function.Injective j' := fun _ _ h => hi (by rw [← jj, h, jj])
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_of_mem_iff fun x => (mem_integralClosure_adjoin_iff (K := K) (k := k) (A : Set Ω) x).symm
  refine H Ω Q _ _ A _ j' π' rfl rfl jc ji ct su kr (fun n hn s h => ?_) g a b hs hP hg ?_
    (SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ _ j' π' (κ.comp (Subgroup.subtype _)) (sg_tp_generators Y) hs hΩ jc ji ct su kr (fun e q => Subtype.ext (by simp [jj, hκ])) T t1 fun e => by
      rw [funext (pp e)]; exact t2 e) (index_sup_centralizer_eq_zero_of_relIndex j _ j' jj ix)
  · obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := hu (n.comap φ.symm) (Ideal.comap_isMaximal_of_equiv φ.symm) t (φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _)))
    exact ⟨⟨e, v⟩, AlgEquiv.ext fun x => (pp _ x).trans (u x), fun q => Subtype.ext (by simp [jj, z])⟩
  · rw [← ht, hs_tr, hs_tr, ← trdeg_add_eq K k, trdeg_eq_zero (R := K), zero_add]
theorem finitelyFixedExample_of_irreducible (hif : ProPGrothendieck.IR.IrreducibleLayersCriterion) (im : ProPGrothendieck.IR.IrreducibleLayersExample) (fc : ProPGrothendieck.IR.FinitelyFixedComplexBases) : ProPGrothendieck.IR.FinitelyFixedExample := by
  intro p _ r d hp hr hd H
  obtain ⟨ε⟩ : Nonempty (PadicAlgCl p ≃+* ℂ) := IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
  let _ : Algebra ℚ_[p] ℂ := (ε.toRingHom.comp (algebraMap ℚ_[p] _)).toAlgebra
  have : Algebra.IsAlgebraic ℚ_[p] ℂ := (AlgEquiv.ofRingEquiv (R := ℚ_[p]) (f := ε) fun _ => rfl).isAlgebraic
  refine im p r d hp hr hd ?_
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj hi hπ ho hk hu g a b hs hP hh hg ht gl
  have hK : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, fg_of_noetherian ⊤, ⟨.id _⟩⟩
  obtain ⟨gc, ix⟩ := (hif p _ hp hK Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hP hh).1 gl
  refine family_geometric_part hp _ ℂ hK ?_ Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hP hh hg ht gc ix
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj hi hπ ho hk hu g a b hs hP hg ht gc ix
  obtain ⟨u, v⟩ := (fc p ℂ hp mk_complex.le Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hP).2 ⟨gc, ix⟩
  exact H Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hP hg ht u v
end ProPGrothendieck.IR
