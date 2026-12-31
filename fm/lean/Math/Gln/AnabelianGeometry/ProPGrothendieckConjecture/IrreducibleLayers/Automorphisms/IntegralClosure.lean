import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionThirdCase
theorem mem_integralClosure_adjoin_algebraicClosure_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : Set Ω) (x : Ω) :
    x ∈ integralClosure (Algebra.adjoin (algebraicClosure K Ω) A) Ω ↔ x ∈ integralClosure (Algebra.adjoin K A) Ω := by
  have up : ∀ {R S : Subring Ω}, R ≤ S → ∀ {x : Ω}, IsIntegral R x → IsIntegral S x := fun l _ h => IsIntegral.map_of_comp_eq (Subring.inclusion l) (RingHom.id Ω) rfl h
  have l0 : Algebra.adjoin K A ≤ (Algebra.adjoin (algebraicClosure K Ω) A).restrictScalars K := Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ?_, up (R := (Algebra.adjoin K A).toSubring) (S := (Algebra.adjoin (algebraicClosure K Ω) A).toSubring) l0⟩
  let S : Subalgebra (algebraicClosure K Ω) Ω := { (integralClosure (Algebra.adjoin K A) Ω).toSubring with
    algebraMap_mem' := fun c => (mem_algebraicClosure_iff.1 c.2).isIntegral.tower_top (A := Algebra.adjoin K A) }
  have l : Algebra.adjoin (algebraicClosure K Ω) A ≤ S := Algebra.adjoin_le fun y hy => (integralClosure (Algebra.adjoin K A) Ω).algebraMap_mem ⟨y, Algebra.subset_adjoin hy⟩
  exact isIntegral_trans (A := integralClosure (Algebra.adjoin K A) Ω) x (up (R := (Algebra.adjoin _ A).toSubring) (S := (integralClosure _ Ω).toSubring) l h)
section
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] (A : Set Ω)
theorem adjoin_le_adjoin_algebraicClosure : adjoin K A ≤ (adjoin (algebraicClosure K Ω) A).restrictScalars K := adjoin_le_iff.2 (subset_adjoin (algebraicClosure K Ω) _)
theorem isAlgebraic_adjoin_algebraicClosure [Algebra.IsAlgebraic (adjoin K A) Ω] : Algebra.IsAlgebraic (adjoin (algebraicClosure K Ω) A) Ω := hs_alg (K := K) (adjoin_le_adjoin_algebraicClosure A)
theorem exists_galoisSubgroup_lift (s : Ω ≃ₐ[adjoin (algebraicClosure K Ω) A] Ω) : ∃ t ∈ Ge (adjoin K A), ∀ x, t x = s x :=
  ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, adjoin_le_adjoin_algebraicClosure A x.2⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun x u =>
    s.commutes ⟨x, IntermediateField.algebraMap_mem _ (⟨x, mem_algebraicClosure_iff.2 u⟩ : algebraicClosure K Ω)⟩, fun _ => rfl⟩
theorem exists_subgroup_hom_algEquiv_of_fixes {F L : Type} [Field F] [Field L] [Algebra F Ω] [Algebra L Ω] [Group E] (π : E →* (Ω ≃ₐ[F] Ω)) (G : Subgroup E) (h : ∀ e ∈ G, ∀ x, π e (algebraMap L Ω x) = algebraMap L Ω x) :
    ∃ π' : G →* (Ω ≃ₐ[L] Ω), ∀ e x, π' e x = π e x :=
  ⟨.mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) (h e e.2)) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a.1 b.1) x, fun _ _ => rfl⟩
theorem algEquiv_fixes_adjoin_of_fixes_generators {F : Type} [Field F] [Algebra F Ω] (s : Ω ≃ₐ[F] Ω) (h : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω c) (u : ∀ y ∈ A, s y = y) (x : adjoin K A) :
    s (algebraMap _ Ω x) = algebraMap _ Ω x :=
  (adjoin_le_iff.2 u : _ ≤ (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField h) x.2
theorem exists_hom_algEquiv_adjoin_algebraicClosure [Group E] (π : E →* (Ω ≃ₐ[adjoin K A] Ω)) : ∃ π' : (Ge _).comap π →* (Ω ≃ₐ[adjoin (algebraicClosure K Ω) A] Ω), ∀ e x, π' e x = π e x :=
  exists_subgroup_hom_algEquiv_of_fixes π _ fun e he => algEquiv_fixes_adjoin_of_fixes_generators A _ (fun c => (mem_Ge_iff_fixes_algebraic _ _).1 (Subgroup.mem_comap.1 he) _ (mem_algebraicClosure_iff.1 c.2)) fun y hy => (π e).commutes ⟨y, subset_adjoin _ _ hy⟩
theorem exists_ringEquiv_of_mem_iff {R S : Type} [CommRing R] [CommRing S] [Algebra R Ω] [Algebra S Ω] {U : Subalgebra R Ω} {V : Subalgebra S Ω} (h : ∀ x, x ∈ U ↔ x ∈ V) : ∃ φ : U ≃+* V, ∀ y, (φ y).1 = y.1 :=
  ⟨RingEquiv.subringCongr (s := U.toSubring) (t := V.toSubring) (SetLike.ext h), fun _ => rfl⟩
theorem index_sup_centralizer_eq_zero_of_relIndex {Q : Type} [Group Q] [Group E] (j : Q →* E) (G : Subgroup E) (j' : Q →* G) (h : ∀ q, (j' q).1 = j q)
    (ix : (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex G = 0) : (j'.range ⊔ Subgroup.centralizer (j'.range : Set G)).index = 0 := by
  refine Nat.eq_zero_of_zero_dvd (ix ▸ Subgroup.index_dvd_of_le (sup_le ?_ fun e c => ?_))
  · rintro _ ⟨q, rfl⟩
    exact Subgroup.mem_sup_left (S := j.range) ⟨q, (h q).symm⟩
  · refine Subgroup.mem_sup_right (S := j.range) ?_
    rintro _ ⟨q, rfl⟩
    exact h q ▸ congrArg Subtype.val (c _ ⟨q, rfl⟩)
theorem exists_subPadic_subfield_isAlgebraic {p : ℕ} [Fact p.Prime] (hK : IsSubPadic p K) [Algebra.IsAlgebraic K Ω] : ∃ L : Subfield Ω, Algebra.IsAlgebraic L Ω ∧ IsSubPadic p L :=
  ⟨(⊥ : IntermediateField K Ω).toSubfield, inferInstanceAs (Algebra.IsAlgebraic (⊥ : IntermediateField K Ω) Ω),
    let ⟨L, _, _, u, ⟨f⟩⟩ := hK; ⟨L, _, _, u, ⟨f.comp (botEquiv K Ω).toRingEquiv.toRingHom⟩⟩⟩
end
theorem closedSurfaceSetting_of_outerActionSetting {p : ℕ} [Fact p.Prime] {r d : ℕ} (hp : p ≠ 2) (H : ForallOuterActionSetting p fun g t _ _ c i => g = r → t = d → c → ¬ i) (K : Type) [Field K] [CharZero K] (hK : IsSubPadic p K) :
    ForallClosedSurfaceGroupSetting p K fun g t _ c i => g = r → t = d → c → ¬ i := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu g a b hs hP hh hg ht gc ix
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hP, sf := hs }
  have hΩ := (emb p Ω _ (oneFibre_SF_holds p _ (adjoin K (A : Set Ω)) hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, t1, t2⟩ := oneFibre_G2_holds p Y Ω _ E j π κ (sg_tp_generators Y) hs hΩ hj hi hπ ho hk hκ gc
  have := isAlgebraic_adjoin_algebraicClosure (K := K) (A : Set Ω)
  have : CompactSpace ((Ge _).comap π) := isCompact_iff_compactSpace.1 ((isClosed_Ge _).preimage hπ).isCompact
  obtain ⟨j', jj⟩ : ∃ j' : Q →* (Ge _).comap π, ∀ q, (j' q).1 = j q := ⟨j.codRestrict _ fun q => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)]; exact one_mem _, fun _ => rfl⟩
  obtain ⟨π', pp⟩ := exists_hom_algEquiv_adjoin_algebraicClosure _ π
  have su : Function.Surjective π' := fun s => by
    obtain ⟨t, v, u⟩ := exists_galoisSubgroup_lift _ s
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
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_of_mem_iff (mem_integralClosure_adjoin_algebraicClosure_iff (K := K) (A : Set Ω))
  obtain ⟨L, _, sL⟩ := exists_subPadic_subfield_isAlgebraic (Ω := algebraicClosure K Ω) hK
  refine H _ L sL Ω Q _ _ A _ j' π' rfl rfl jc ji ct su kr (fun n hn s h => ?_) g a b hs hP hg ?_
    (SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Q (tp a) (tp b) _ _ j' π' (κ.comp (Subgroup.subtype _)) (sg_tp_generators Y) hs hΩ jc ji ct su kr (fun e q => Subtype.ext (by simp [jj, hκ])) T t1 fun e => by
      rw [funext (pp e)]; exact t2 e) (index_sup_centralizer_eq_zero_of_relIndex j _ j' jj ix)
  · obtain ⟨t, v, u⟩ := exists_galoisSubgroup_lift _ s
    obtain ⟨e, rfl, z⟩ := hu (n.comap φ.symm) (Ideal.comap_isMaximal_of_equiv φ.symm) t (φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _)))
    exact ⟨⟨e, v⟩, AlgEquiv.ext fun x => (pp _ x).trans (u x), fun q => Subtype.ext (by simp [jj, z])⟩
  · rw [← ht, hs_tr, hs_tr, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add]
theorem outerActionExample_of (hif : ProPGrothendieck.IR.IrreducibleLayersCriterion) (im : ProPGrothendieck.IR.IrreducibleLayersExample) : ProPGrothendieck.IR.OuterActionExample := by
  intro p _ r d hp hr hd H
  refine im p r d hp hr hd ?_
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj hi hπ ho hk hu g a b hs hP hh hg ht gl
  have hK : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, fg_of_noetherian ⊤, ⟨.id _⟩⟩
  obtain ⟨gc, ix⟩ := (hif p _ hp hK Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hP hh).1 gl
  exact closedSurfaceSetting_of_outerActionSetting hp H _ hK Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hP hh hg ht gc ix
end ProPGrothendieck.IR
