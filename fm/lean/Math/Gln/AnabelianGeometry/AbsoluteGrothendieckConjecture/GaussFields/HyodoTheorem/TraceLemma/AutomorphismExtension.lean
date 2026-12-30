import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.RootStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IsometryExtension

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂ AbsoluteGrothendieck.GaussFields.KummerTowerAverages Polynomial

theorem exists_isometric_extension_topologicalClosure {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] (L : Subfield CC) (ρ : L ≃+* L)
    (hρ : ∀ z : L, ‖((ρ z : L) : CC)‖ = ‖(z : CC)‖) :
    ∃ τ : L.topologicalClosure ≃+* L.topologicalClosure,
      (∀ b, ‖((τ b : L.topologicalClosure) : CC)‖ = ‖(b : CC)‖) ∧
      ∀ z : L, ((τ ⟨z, L.le_topologicalClosure z.2⟩ : L.topologicalClosure) : CC) =
        ((ρ z : L) : CC) := by
  set M := L.topologicalClosure
  have : CompleteSpace M := (Subfield.isClosed_topologicalClosure L).completeSpace_coe
  let i : L →+* M := Subfield.inclusion L.le_topologicalClosure
  have hi : ∀ a : L, ((i a : M) : CC) = (a : CC) := fun a => rfl
  have ue : IsUniformInducing i :=
    (AddMonoidHomClass.isometry_of_norm i (fun a => rfl)).isUniformInducing
  have dr : DenseRange i := by
    rw [Metric.denseRange_iff]
    intro x e he
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp x.2 e he
    exact ⟨⟨y, hy⟩, hxy⟩
  have hρ' : ∀ b : L, ‖((ρ.symm b : L) : CC)‖ = ‖(b : CC)‖ := fun b => by
    rw [← hρ (ρ.symm b), RingEquiv.apply_symm_apply]
  have iso : ∀ ψ : L ≃+* L, (∀ b : L, ‖((ψ b : L) : CC)‖ = ‖(b : CC)‖) →
      UniformContinuous (i.comp ψ.toRingHom) := by
    intro ψ hψ
    exact (AddMonoidHomClass.isometry_of_norm (i.comp ψ.toRingHom) (fun a => hψ a)).uniformContinuous
  have u0 := iso ρ hρ
  have u1 := iso ρ.symm hρ'
  let σ0 : M →+* M := IsDenseInducing.extendRingHom ue dr u0
  let σ1 : M →+* M := IsDenseInducing.extendRingHom ue dr u1
  have e0 : ∀ a : L, σ0 (i a) = i (ρ a) := fun a =>
    (ue.isDenseInducing dr).extend_eq u0.continuous a
  have e1 : ∀ a : L, σ1 (i a) = i (ρ.symm a) := fun a =>
    (ue.isDenseInducing dr).extend_eq u1.continuous a
  have c0 : Continuous σ0 := (uniformContinuous_uniformly_extend ue dr u0).continuous
  have c1 : Continuous σ1 := (uniformContinuous_uniformly_extend ue dr u1).continuous
  have l10 : ∀ c, σ1 (σ0 c) = c := by
    intro c
    refine DenseRange.induction_on dr c (isClosed_eq (c1.comp c0) continuous_id) ?_
    intro a
    rw [e0, e1, RingEquiv.symm_apply_apply]
  have l01 : ∀ c, σ0 (σ1 c) = c := by
    intro c
    refine DenseRange.induction_on dr c (isClosed_eq (c0.comp c1) continuous_id) ?_
    intro a
    rw [e1, e0, RingEquiv.apply_symm_apply]
  let τ : M ≃+* M :=
    { toFun := σ0
      invFun := σ1
      left_inv := l10
      right_inv := l01
      map_mul' := σ0.map_mul
      map_add' := σ0.map_add }
  refine ⟨τ, ?_, ?_⟩
  · intro c
    change ‖((σ0 c : M) : CC)‖ = ‖(c : CC)‖
    have hcn : Continuous fun c : M => ‖(c : CC)‖ := continuous_norm.comp continuous_subtype_val
    refine DenseRange.induction_on dr c (isClosed_eq (hcn.comp c0) hcn) ?_
    intro a
    change ‖((σ0 (i a) : M) : CC)‖ = ‖((i a : M) : CC)‖
    rw [e0, hi, hi, hρ]
  · intro z
    exact congrArg Subtype.val (e0 z)

theorem rootFieldAutExtends_thm : rootFieldAutExtends := by
  intro p _ CC _ _ _ _ _ S ε r κ hK L hfin hx ρ hρx hiso
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hFFL : ∀ a ∈ S.FF, a ∈ L := fun a ha =>
    (IntermediateField.adjoin_simple_le_iff.mpr hx) (FF_le_adjoin_baseAdjoinAllRoots S r ha)
  obtain ⟨τ, hτn, hτρ⟩ := exists_isometric_extension_topologicalClosure L.toSubfield ρ.toRingEquiv hiso
  have hLM : ∀ a ∈ L, a ∈ L.toSubfield.topologicalClosure := fun a ha => L.toSubfield.le_topologicalClosure ha
  have hnt : ∃ k : L.toSubfield.topologicalClosure, 1 < ‖(k : CC)‖ := by
    refine ⟨(p : L.toSubfield.topologicalClosure)⁻¹, ?_⟩
    push_cast
    rw [norm_inv, S.norm_p, inv_inv]
    exact hp1
  have hd : Dense {s : CC | IsAlgebraic L.toSubfield.topologicalClosure s} := by
    have hsub : {s : CC | isAlgebraicOverSubfield S.FF s} ⊆ {s : CC | IsAlgebraic L.toSubfield.topologicalClosure s} := by
      rintro s ⟨q, hq0, hqc, hqs⟩
      have hl : q ∈ Polynomial.lifts (algebraMap L.toSubfield.topologicalClosure CC) := by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro n
        exact ⟨⟨_, hLM _ (hFFL _ (hqc n))⟩, rfl⟩
      obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
      refine ⟨q', ?_, ?_⟩
      · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
      · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']; exact hqs
    rw [dense_iff_closure_eq]
    exact Set.eq_univ_of_univ_subset (S.dense ▸ closure_mono hsub)
  obtain ⟨σ, hσn, hστ⟩ := exists_isometric_ringEquiv_extension L.toSubfield.topologicalClosure (Subfield.isClosed_topologicalClosure _) hnt hd τ hτn
  have hσL : ∀ z : L, σ (z : CC) = ((ρ z : L) : CC) := by
    intro z
    rw [show (z : CC) = ((⟨(z : CC), hLM _ z.2⟩ : L.toSubfield.topologicalClosure) : CC) from rfl, hστ]
    exact hτρ z
  have hσK : ∀ a ∈ baseAdjoinAllRoots S r, σ a = a := by
    intro a ha
    have h1 := hσL (algebraMap (baseAdjoinAllRoots S r) L ⟨a, ha⟩)
    rw [ρ.commutes] at h1
    exact h1
  have hσx : σ S.x = S.x := by
    have h1 := hσL ⟨S.x, hx⟩
    rw [hρx] at h1
    exact h1
  have hσFF : ∀ a ∈ S.FF, σ a = a := by
    have hle : S.FF ≤ RingHom.eqLocusField σ.toRingHom (RingHom.id CC) := by
      rw [S.FF_eq, Subfield.closure_le]
      rintro a (ha | ha)
      · exact hσK a (FF0_le_K S r ha)
      · rw [Set.mem_singleton_iff.mp ha]; exact hσx
    exact fun a ha => hle ha
  let σG : isometricAutFixing S.FF := ⟨σ, hσn, hσFF⟩
  refine ⟨σG, ?_, hσL⟩
  exact (kummerKernelEqRootStabilizer_thm p CC S ε r κ hK σG).mpr
    (fun i n => hσK _ (r_mem_K S r i n))

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
