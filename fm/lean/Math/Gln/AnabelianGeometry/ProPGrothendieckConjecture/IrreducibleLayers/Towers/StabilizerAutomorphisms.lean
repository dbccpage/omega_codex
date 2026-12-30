import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.CurveTower

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem irreducible_layer_of_index_comap_conj_eq_zero (fc : FinitelyFixedComplexBases) {K Ω E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (hc : Cardinal.mk K ≤ Cardinal.continuum) (A : Finset Ω)
    [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] (ι : Nonempty (Ω →+* Qb p)) (Y : ClosedProPSurfaceGroup p) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E}
    {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : IsGaloisExtensionBy j π κ)
    (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n})
    (T : BranchedGaloisCover Ω Y.Q) (a : T.IsFreeOnPlacesWithGenus Y.g) (b : ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) (c : (MulAut.conj.range.comap κ).index = 0) : G1 p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} := by
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  obtain ⟨B, AB, hs, ic⟩ := exists_integral_element_cutting_open_subgroup A _ πo
  have le : adjoin K (A : Set Ω) ≤ adjoin K (B : Set Ω) := adjoin.mono _ _ _ AB
  have := hs_alg le
  let π' : E →* (Ω ≃ₐ[adjoin K (B : Set Ω)] Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have up : ∀ s : Ω ≃ₐ[adjoin K (B : Set Ω)] Ω, ∃ t ∈ π.range, ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (hs _).2 fun x u => s.commutes ⟨x, u⟩, fun _ => rfl⟩
  have su : Function.Surjective π' := fun s => let ⟨_, ⟨e, rfl⟩, u⟩ := up s; ⟨e, AlgEquiv.ext u⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin K (B : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra ic
  have H := fc p K Y.odd hc Ω Y.Q E _ B _ j π' rfl rfl jc ji ct su kr (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm) Y.g Y.a Y.b Y.sf Y.pro
  refine (H.2 ⟨SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Y.Q (tp Y.a) (tp Y.b) _ E j π' κ (sg_tp_generators Y) Y.sf ι jc ji ct su kr hκ T a b, Nat.eq_zero_of_zero_dvd (c ▸ Subgroup.index_dvd_of_le (sup_le ?_ fun e a =>
    ⟨1, MulEquiv.ext fun y => ji (by rw [hκ, ← a _ ⟨y, rfl⟩]; simp)⟩))⟩).2
  rintro _ ⟨q, rfl⟩
  exact ⟨q, MulEquiv.ext fun x => ji (by rw [hκ]; simp)⟩
def continuousStabilizerAut {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (J : Set Q) : Subgroup (MulAut Q) where
  carrier := {c | Continuous c ∧ ∀ x, c x ∈ J ↔ x ∈ J}
  one_mem' := ⟨continuous_id, fun _ => .rfl⟩
  mul_mem' a b := ⟨a.1.comp b.1, fun _ => (a.2 _).trans (b.2 _)⟩
  inv_mem' {c} a := ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) a.1, fun x => (a.2 _).symm.trans (by simp)⟩
theorem k6_of (sk : ProPGrothendieck.IR.SubPadicSubfieldExists) (fc : ProPGrothendieck.IR.FinitelyFixedComplexBases) : ProPGrothendieck.IR.K6 := by
  rintro p _ P k _ _ _ hp hP hc Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 - - gm
  classical
  obtain ⟨K, _, sK⟩ := sk p k hc
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have ak : ∀ c, IsAlgebraic K (algebraMap k Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω := isAlgebraic_of_mem_algebraicClosure (adjoin k (A : Set Ω)) fun x =>
    (adjoin_le_iff (T := (algebraicClosure (adjoin K (A : Set Ω)) Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((ak c).tower_top _))).2
      (fun y o => (algebraicClosure (adjoin K (A : Set Ω)) Ω).algebraMap_mem ⟨y, subset_adjoin _ _ o⟩) x.2
  have ι := (emb p Ω _ (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K (adjoin K (A : Set Ω)) sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩)))).1
  obtain ⟨T, ty, rfl, te, S, hS⟩ := exists_tower_of_curve hp hP ι ij hκ gm
  obtain ⟨⟨N, hN⟩, lv⟩ := lv_of_f0 curveTower_F0 p Ω Q hp ι P T ty
  have act : ∀ l : ProPLevel p (⋃₀ PlaceStabilizers Ω T.af), MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → ∃ T1 : BranchedGaloisCover Ω l.Y.Q, T1.IsFreeOnPlacesWithGenus l.Y.g ∧ ∀ (s : Ω ≃+* Ω) τ c, T.LiesOverWithActionFixing s τ c ∅ → ∀ c', l.In c c' →
      ∃ (τ1 : _) (c1 : MulAut l.Y.Q), c' = c1 ∧ T1.LiesOverWithActionFixing s τ1 c1 ∅ := fun l cr => by
    obtain ⟨T1, i, q, f⟩ := lv l
    obtain ⟨α, a⟩ := exists_action_on_level₂ l (κ := (continuousStabilizerAut _).subtype) (fun c => c.2.1) (fun c x => (c.2.2 x).2) fun c => cr.2 _ c.2.1
    refine ⟨T1, f, fun s τ c o c' n => ?_⟩
    obtain rfl := ((a ⟨c, continuous_and_preserves_marks o⟩).2 c').1 n
    obtain ⟨τ1, w⟩ := exists_action_on_tower_of_preserved_level o l q (fun x => ⟨fun m => show x ∈ l.O.toOpenSubgroup by simpa using cr.2 _ ((continuousStabilizerAut _).inv_mem (continuous_and_preserves_marks o)).1 _ m, cr.2 _ (continuous_and_preserves_marks o).1 x⟩) n
    exact ⟨τ1, _, rfl, w⟩
  refine ⟨⟨A ∪ S, fun s σ o m => ?_⟩, fun ⟨l₀, iv⟩ U => ?_⟩
  · have kp : ∀ (s : Ω ≃+* Ω) (σ : k → k), (∀ z ∈ A, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∀ z ∈ adjoin k (A : Set Ω), s z ∈ adjoin k (A : Set Ω) := fun s σ o m =>
      (adjoin_le_iff (F := k) (T := ((adjoin k (A : Set Ω)).toSubfield.comap (s : Ω →+* Ω)).toIntermediateField fun c => show s _ ∈ adjoin k (A : Set Ω) from
        (m c).symm ▸ IntermediateField.algebraMap_mem _ _)).2 fun y u => show s y ∈ adjoin k (A : Set Ω) from (o y u).symm ▸ subset_adjoin _ _ u
    have oA := fun z u => o z (Finset.mem_union_left _ u)
    obtain ⟨τ, c, v, w⟩ := hS s (fun z u => o z (Finset.mem_union_right _ u)) fun z => ⟨fun ⟨y, e⟩ => ⟨⟨_, kp s.symm σ.symm (fun z u => s.symm_apply_eq.2 (oA z u).symm)
      (fun z => s.symm_apply_eq.2 (by simp [m])) y y.2⟩, s.symm_apply_eq.2 e⟩, fun ⟨y, e⟩ => ⟨⟨_, kp s σ oA m y y.2⟩, congrArg s e⟩⟩
    obtain ⟨ζ, hζ⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p Ω
    refine ⟨c, (continuous_and_preserves_marks v).1, (continuous_and_preserves_marks v).2, fun l c' cr n => ?_, fun e => (w e).imp fun e' h => ⟨h.1, fun y y' a => ?_⟩⟩
    · obtain ⟨T1, f, a⟩ := act l cr
      obtain ⟨τ1, c1, rfl, b⟩ := a s τ c v c' n
      exact (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ι T1 f hζ b)
    · rw [← hκ, ij.eq_iff] at a ⊢
      rw [a, h.2]
  have ex : IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kc := continuous_action_of_isGaloisExtensionBy ex
  have kp : IsStableUnderAction κ (⋃₀ PlaceStabilizers Ω T.af) := fun e x => let ⟨_, o⟩ := te e; ((continuous_and_preserves_marks (s := (π e).toRingEquiv) o).2 x).2
  obtain ⟨C, -, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis (tg_top_and_center_trivial_of_ty ty).1
  obtain ⟨n, hn⟩ := c3 (U ⊓ (N.toOpenSubgroup ⊓ l₀.O.toOpenSubgroup))
  obtain ⟨l, e⟩ := hN (C n) fun x hx => (hn hx).2.1
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup := ⟨l.O.isOpen, e ▸ c2 n⟩
  rw [← e] at hn
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α₀, a₀⟩ := exists_action_on_level₂ l₀ kc kp fun e => iv.1.2 _ (kc e)
  obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kp ko
  have ai := fun e => ((a e).2 _).2 rfl
  have z := ((hasInfiniteOuterImageOnLevel_iff π fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a₀ e).2 d)).1 iv).2
  rw [← Subgroup.relIndex_comap] at z
  obtain ⟨R, E₁, _, _, _, _, _, m, j1, π1, κ1, -, ms, ex1, hm, ce⟩ := exists_marked_extension_of_level l ex (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 kp ko
  have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective (((a _).2 _).1 (hm e).2)
  obtain ⟨T1, f, t⟩ := act l cr
  obtain ⟨O, o1, o2, ψ, o3, o4, o5⟩ := irreducible_layer_of_index_comap_conj_eq_zero fc hc A ι l.Y ex1 (by
    rintro s ⟨n, a, b⟩ -
    obtain ⟨e, c, d⟩ := ur n a s b
    have o : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)
    exact ⟨m ⟨e, ce e o⟩, (hm _).1.trans c, (km _).trans (MulEquiv.ext (l.sur.forall.2 fun u => (ai e u u (by rw [o]; rfl)).symm))⟩) T1 f (ms.forall.2 fun e => by
    obtain ⟨τ, o⟩ := te e
    obtain ⟨τ1, c1, u, v⟩ := t (π e).toRingEquiv τ _ o _ (hm e).2
    rw [(hm e).1, DFunLike.coe_injective u]
    exact ⟨τ1, v⟩) (by
    have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
    have y := Nat.eq_zero_of_zero_dvd (Subgroup.index_eq_zero_of_relIndex_eq_zero z ▸ Subgroup.index_dvd_of_le ((inf_le_left (b := R.toSubgroup)).trans
      (comap_conj_range_le_of_deeper_level l₀ l (fun x hx => (hn hx).2.2) ko (fun e => ((a₀ e).2 _).2 rfl) ai)))
    rw [← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right, mul_eq_zero_iff_right this.1] at y
    rw [← Subgroup.index_comap_of_surjective _ ms, ← y]
    exact congrArg Subgroup.index (SetLike.ext fun e => iff_of_eq (congrArg (· ∈ MulAut.conj.range) (km e))))
  refine ⟨l, fun x hx => (hn hx).1, cr, O, o1, o2, ψ, o3, o4, fun W u v w => o5 W u v fun g ⟨⟨x, ⟨e, y⟩, z⟩, t⟩ => w g ⟨⟨x, ?_, z⟩, t⟩⟩
  obtain ⟨e, rfl⟩ := ms e
  exact ⟨e, (inducesOnLevel_iff ij hκ _ _).2 (((a _).2 _).2 (funext fun q => ex1.2.1 (by rw [y, ← km, ex1.2.2.2.2.2])))⟩
end ProPGrothendieck.IR
