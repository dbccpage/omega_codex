import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part09

noncomputable section
namespace ProPGrothendieck.SO.W.T
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open MulAut (conj)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] (A : Finset Ω) [Group E] [TopologicalSpace E] (ϖ : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (D : Subgroup E)
def IsInertiaAtMaximalIdeal (s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) : Prop := ∃ m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), m.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ m
def HasOpenImageClosedNormal : Prop := Continuous ϖ ∧ IsOpen (ϖ.range : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) ∧ IsClosed (D : Set E) ∧ D.Normal ∧ D.map ϖ ≤ Ge _ ∧ (D.map ϖ).relIndex (Ge _) ≠ 0
end
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (j : Q →* E) (κ : E →* MulAut Q) (Γ : Subgroup E)
def ExistsGaloisExtensionModel : Prop := ∃ (K Ω : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (A : Finset Ω) (_ : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω) (π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)), IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∧ TowerLevels₃.IsGaloisExtensionBy j π κ ∧
  TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, z.1 = s y.1 → z - y ∈ n} ∧ Γ = (Ge _).comap π
def HasInfiniteOuterImageOf : Prop := (conj : Q →* _).range.relIndex (Γ.map κ) = 0
end
abbrev Fr := ∀ (Q E : Type) [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop
section
variable (𝒜 : Fr)
def ForallFrames₂ (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ Γ, p ≠ 2 → 𝒜 Q E j κ Γ → T p Q E j κ Γ
def FrameMultipliersFinite : Prop := ForallFrames₂ 𝒜 fun p _ _ E _ _ _ _ _ j κ Γ => ∀ v : E →* ℤ_[p]ˣ, Continuous v → j.range ⊔ κ.ker ≤ v.ker → ∀ e ∈ Γ, IsOfFinOrder (v e)
def SurfaceFrameCriterion : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Y.Q →* E) κ Γ, 𝒜 _ _ j κ Γ → HasInfiniteOuterImageOf κ Γ → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j →
  (∃ e u, HasMultiplier₂ (κ e) u ∧ ¬ IsOfFinOrder u) ∧ ∀ f : Y.Q →* Multiplicative ℤ_[p], Continuous f → (∀ᶠ e in nhds 1, ∀ y, f (κ e y) = f y) → f = 1
end
def UnramifiedExtensionNormalizer : Fr := fun Q E _ _ _ _ j κ Γ => ∃ (K Ω : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (A : Finset Ω) (_ : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω) (π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)),
  IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∧ HasOpenImageClosedNormal A π Γ ∧ Continuous j ∧ Function.Injective j ∧ π.ker ⊓ Γ = j.range ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ ∀ d ∈ Γ, IsInertiaAtMaximalIdeal A (π d) → κ d ∈ (conj : Q →* _).range
def PairsStatementVariant : Prop := M.ForallAlgClosedBases fun p _ k _ => ∀ P : Set ℕ, p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => IR.IsHyperbolicCurveGroup (Q := Q) p P {{1}} → IR.SingleIrreducibleLayer.FiniteSetStabilizerKeepsAction j π →
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : T2Space H) (δ : E →* H) (κ : _), Continuous δ ∧ Function.Injective δ ∧ UnramifiedExtensionNormalizer Q H (δ.comp j) κ δ.range
def FiniteOrbitNormalizerVariant : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (α : E →* MulAut Y.Q) (Γ : Subgroup E), (Continuous fun z : E × Y.Q => α z.1 z.2) → Γ.Normal → IsClosed (Γ : Set E) → In Y ≤ Γ.map α → HasInfiniteOuterImageOf α Γ →
  (∀ v : E →* ℤ_[p]ˣ, Continuous v → (∀ e, ∀ n ≠ 0, α e ^ (n : ℕ) ∈ In Y → v e = 1) → ∀ e ∈ Γ, IsOfFinOrder (v e)) → ∀ x ≠ (1 : Y.Q), ∀ V : OpenSubgroup Γ, (∀ e ∈ V, ∃ q : Y.Q, α e x ∈ Cyc (q * x * q⁻¹)) → ∃ y ≠ (1 : Y.Q), ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ q : Y.Q, α e y ∈ Cyc (q * y * q⁻¹)
def NotSolubleVariant : Prop := M.ForallAlgClosedBases fun p _ k _ => ∀ [CharZero k] (T : Set k), IsTranscendenceBasis ℚ ((↑) : T → k) → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → IR.SingleIrreducibleLayer.FixingSetKeepsAction j π T → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j → ∃ O, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O
theorem exists_nhds_one_mem_map_of_isClosed {E Γ : Type} [Group E] [TopologicalSpace E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (ϖ : E →* Γ) (c : Continuous ϖ) [IsTopologicalGroup Γ] {X Y : Subgroup E} (R : Subgroup Γ) (cX : IsClosed (X : Set E)) (i : X.relIndex Y ≠ 0) (j : (Y.map ϖ).relIndex R ≠ 0) :
    ∃ O ∈ 𝓝 (1 : Γ), ∀ s ∈ O, s ∈ R → s ∈ X.map ϖ := by
  have a : (X.map ϖ).relIndex (Y.map ϖ) ≠ 0 := by
    rw [← Subgroup.relIndex_comap]
    exact ne_zero_of_dvd_ne_zero i (Subgroup.relIndex_dvd_of_le_left Y (Subgroup.le_comap_map ϖ X))
  have : ((X.map ϖ).subgroupOf R).FiniteIndex := ⟨Subgroup.relIndex_ne_zero_trans a j⟩
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex ((X.map ϖ).subgroupOf R) ((cX.isCompact.image c).isClosed.preimage continuous_subtype_val)
  obtain ⟨O, o1, o2⟩ := (mem_nhds_subtype _ _ _).1 (o.mem_nhds (one_mem _))
  exact ⟨O, o1, fun s m n => o2 (show (⟨s, n⟩ : R) ∈ Subtype.val ⁻¹' O from m)⟩
theorem exists_fixing_set_fixes_algebraMap {K : Type} (k Ω : Type) [Field K] [CharZero K] [Field k] [CharZero k] [Field Ω] [Algebra K Ω] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (pt : IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) : ∃ (U : Set k) (B : Finset Ω), IsTranscendenceBasis ℚ ((↑) : U → k) ∧
    ∀ s : Ω ≃+* Ω, (∀ z ∈ U, s (algebraMap k Ω z) = algebraMap k Ω z) → (∀ x ∈ B, s x = x) → ∀ y, s (algebraMap K Ω y) = algebraMap K Ω y := by
  classical
  obtain ⟨-, T, hi, hf⟩ := pt
  let ι := algebraMap K Ω
  have hi' : AlgebraicIndependent ℚ ((algebraMap K k).toRatAlgHom ∘ ((↑) : T → K)) := hi.map' (algebraMap K k).injective
  obtain ⟨U, u1, u2⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range ((algebraMap K k).toRatAlgHom ∘ ((↑) : T → K))) hi'.to_subtype_range
  obtain ⟨B, hB⟩ : (⊤ : IntermediateField (adjoin ℚ T) K).FG := fg_top_iff.2 inferInstance
  have g0 : ∀ M : Subfield K, (∀ x ∈ T, x ∈ M) → ∀ y ∈ adjoin ℚ T, y ∈ M := fun M a =>
    (adjoin_le_iff (T := M.toIntermediateField fun c : ℚ => SubfieldClass.ratCast_mem _ c)).2 a
  have g1 : ∀ M : Subfield K, (∀ x ∈ T, x ∈ M) → (∀ x ∈ B, x ∈ M) → ∀ y, y ∈ M := fun M a b y =>
    (adjoin_le_iff (T := M.toIntermediateField fun c : adjoin ℚ T => g0 M a c c.2)).2 b (hB.ge trivial)
  refine ⟨U, B.image ι, u2, fun s a b => g1 ((RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).comap ι) (fun x o => ?_) fun x o => b _ (Finset.mem_image_of_mem ι o)⟩
  have := a (algebraMap K k x) (u1 ⟨⟨x, o⟩, rfl⟩)
  rwa [← IsScalarTower.algebraMap_apply] at this
theorem auxiliary_result_holds : PairsStatementVariant := by
  rintro p _ k _ _ _ hp hc P hP Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu rf ⟨S₀, ar⟩
  obtain ⟨T₁, hT⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨K, _, -, pt, -, -⟩ := SingleIrreducibleLayer.f0_fld p hc hT
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : T2Space Q := .of_injective_continuous ij hj
  have := f1_alg (K := K) (k := k) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  obtain ⟨tg, zc⟩ : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) ∧ ∀ d : Q, (∀ v, d * v = v * d) → d = 1 := by
    obtain ⟨Ω₀, _, _, _, M, C, h, mc⟩ := rf
    obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
    exact tg_top_and_center_trivial_of_ty ty
  obtain ⟨ϖ, w1, w2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin K (A : Set Ω)) π hπ fun e x =>
    (π e).commutes ⟨x, (adjoin_le_iff.2 (subset_adjoin k _) : _ ≤ (adjoin k (A : Set Ω)).restrictScalars K) x.2⟩
  replace w2 : ∀ e x, ϖ e x = π e x := fun e => DFunLike.congr_fun (w2 e)
  have w3 : ϖ.ker = j.range := hk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans ((forall_congr' fun x => by rw [w2]; rfl).trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm)
  obtain ⟨H, _, _, _, _, _, μ, ρ, δ, cμ, cρ, cδ, a1, a2, -, nm, a5⟩ := exists_normalizer_preserving_marks (endomorphismsEquicontinuous_of_top tg) isClosed_univ κ ϖ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ) w1 fun _ _ _ => trivial
  have mj : ∀ q, μ (δ.comp j q) = MulAut.conj q := fun q => (a1 _).1.trans (kj q)
  have hD : δ.range ⊓ ρ.ker = (δ.comp j).range := le_antisymm (by
    rintro _ ⟨⟨e, rfl⟩, a⟩
    exact (w3.le ((a1 e).2.symm.trans a)).imp fun q b => congrArg δ b) (by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨_, rfl⟩, (a1 _).2.trans (w3.ge ⟨q, rfl⟩)⟩)
  have ar' : ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω), ∃ h, ρ h = s := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S₀, fun s m => by
    obtain ⟨σ, hσ⟩ := exists_restrict_to_algebraicClosure K s.toRingEquiv fun z o => (s.restrictScalars K).commutes ⟨z, o⟩
    obtain ⟨c, u, w⟩ := ar s.toRingEquiv σ m hσ
    obtain ⟨h, rfl, rfl⟩ := a5 c s u (fun _ => .rfl) fun e => (w e).imp fun e' r => ⟨eq_mul_inv_of_mul_eq (MulEquiv.ext fun y => ij ((hκ _ _).trans (r.2 y _ (hκ e y)).symm)), eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, w2, w2]
      exact r.1 z)⟩
    exact ⟨h, rfl⟩⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra fun x => (mem_integralClosure_adjoin_iff _ x).symm
  have iδ : Function.Injective δ := (injective_iff_map_eq_one _).2 fun e o => by
    obtain ⟨q, rfl⟩ := w3.le ((a1 e).2.symm.trans (by rw [o, map_one]))
    rw [zc q fun v => mul_inv_eq_iff_eq_mul.1 (by rw [← MulAut.conj_apply, ← mj, MonoidHom.comp_apply, o, map_one]; rfl), map_one]
  have ge : δ.range.map ρ = Ge _ := le_antisymm (by
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    refine (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => ?_
    obtain ⟨c, rfl⟩ := f1_cst (k := k) x o
    rw [(a1 e).2, w2]
    exact ((π e).restrictScalars k).commutes c) fun s m => by
    obtain ⟨e, o⟩ := ho (.ofRingEquiv (f := s.toRingEquiv) fun x => (adjoin_le_iff (T := (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : k => (mem_Ge_iff_fixes_algebraic _ _).1 m _ (f1_int c).isAlgebraic)).2 (fun z h => s.commutes ⟨z, subset_adjoin _ _ h⟩) x.2)
    exact ⟨_, ⟨e, rfl⟩, AlgEquiv.ext fun x => by rw [(a1 e).2, w2, o]; rfl⟩
  refine ⟨H, _, _, ‹_›, ‹_›, ‹_›, δ, μ, cδ, iδ, K, Ω, _, inferInstance, _, _, ‹_›, A, ‹_›, ρ, pt, ⟨cρ, ρ.range.isOpen_of_mem_nhds (g := 1) ar', (isCompact_range cδ).isClosed, nm, ge.le, by rw [ge, Subgroup.relIndex_self]; exact one_ne_zero⟩, cδ.comp hj, iδ.comp ij,
    (inf_comm ..).trans hD, fun h q => a2 _ _ (MulEquiv.ext fun x => by rw [map_mul, map_mul, mj, mj]; simp) (by rw [map_mul, map_mul, (hD.ge ⟨_, rfl⟩).2, (hD.ge ⟨_, rfl⟩).2]; simp), ?_⟩
  rintro _ ⟨d, rfl⟩ ⟨m, hm, h⟩
  obtain ⟨e, u, c⟩ := hu (m.comap φ) (Ideal.comap_isMaximal_of_equiv φ) (π d) fun y z o => by
    rw [Ideal.mem_comap, map_sub]
    exact h _ _ (by rw [hφ, hφ, o, (a1 d).2, w2])
  obtain ⟨q, t⟩ := hk.le (show π (d * e⁻¹) = 1 by simp [u])
  exact ⟨q, by rw [(a1 d).1, ← kj, t, map_mul, map_inv, show κ e = 1 from MulEquiv.ext fun q => ij (by rw [hκ, c, mul_inv_cancel_right]; rfl), inv_one, mul_one]⟩
set_option maxHeartbeats 800000 in
theorem kw_ax_of_kw_ar (nt : FiniteOrbitNormalizerVariant) (nb : NotSolubleVariant) (eq : IrreducibleLayersAnyField) (z1 : Z1) (ka : FrameMultipliersFinite UnramifiedExtensionNormalizer) (kw : SurfaceFrameCriterion @ExistsGaloisExtensionModel) : SurfaceFrameCriterion UnramifiedExtensionNormalizer := by
  intro p _ Y H _ _ _ _ _ i α D ax inf nf
  classical
  replace ka := ka p Y.Q H i α D Y.odd ax
  obtain ⟨K, Ω, _, _, _, _, _, A, _, ρ, pt, ⟨cρ, oρ, cD, nD, le, ix⟩, ci, ii, kr, hα, ie⟩ := ax
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have cα := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding ci ii hα
  have aj : ∀ q, α (i q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ii (by rw [hα]; simp)
  have iD := fun q => (kr.ge ⟨q, rfl⟩).2
  have inn : MulAut.conj.range ≤ D.map α := by rintro _ ⟨q, rfl⟩; exact ⟨_, iD q, aj q⟩
  have lift : ∀ d ∈ D, IsInertiaAtMaximalIdeal A (ρ d) → ∃ q, ρ ((i q)⁻¹ * d) = ρ d ∧ α ((i q)⁻¹ * d) = 1 := fun d m o => (ie d m o).imp fun q a => ⟨by simp [show ρ (i q) = 1 from (kr.ge ⟨q, rfl⟩).1], by rw [map_mul, map_inv, aj, a, inv_mul_cancel]⟩
  obtain ⟨k, _, _, _, _, _, _, -⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra K k) (_ : Algebra k Ω) (_ : IsScalarTower K k Ω) (_ : IsAlgClosed k) (_ : Algebra.IsAlgebraic K k), True :=
    ⟨algebraicClosure K Ω, _, _, _, inferInstance, IsAlgClosure.isAlgClosed K, inferInstance, trivial⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have dn : ∀ s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω, (∀ c, s (algebraMap k Ω c) = algebraMap k Ω c) → s ∈ Ge _ := fun s h => (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => (f1_cst (k := k) x o).elim fun c e => e ▸ h c
  have gl : IrreducibleOnCofinalLayers p (cs (D.map α)) := by
    have : CompactSpace D := isCompact_iff_compactSpace.1 cD.isCompact
    have l1 : adjoin K (A : Set Ω) ≤ (adjoin k (A : Set Ω)).restrictScalars K := adjoin_le_iff.2 (subset_adjoin k _)
    have : Algebra.IsAlgebraic (adjoin k (A : Set Ω)) Ω := (hs_alg l1 :)
    obtain ⟨ϖ, w1, w2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin k (A : Set Ω)) (ρ.comp D.subtype) (cρ.comp continuous_subtype_val) fun e x =>
      (adjoin_le_iff (T := (RingHom.eqLocusField (ρ e : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : k => (mem_Ge_iff_fixes_algebraic _ _).1 (le ⟨e, e.2, rfl⟩) _ (f1_int c).isAlgebraic)).2 (fun z o => (ρ e).commutes ⟨z, subset_adjoin _ _ o⟩) x.2
    replace w2 : ∀ e x, ϖ e x = ρ e.1 x := fun e => DFunLike.congr_fun (w2 e)
    obtain ⟨O, o1, o2⟩ := exists_nhds_one_mem_map_of_isClosed ρ cρ (Ge _) cD (Y := D) (by rw [Subgroup.relIndex_self]; exact one_ne_zero) ix
    obtain ⟨S₀, h0⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 o1
    obtain ⟨S₁, h1⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (oρ.mem_nhds (one_mem _))
    have hi : ∀ (e : D) q, i.codRestrict D iD (α.comp D.subtype e q) = e * i.codRestrict D iD q * e⁻¹ := fun e q => Subtype.ext (hα e q)
    have i1 : Function.Injective (i.codRestrict D iD) := fun x y h => ii (congrArg Subtype.val h)
    obtain ⟨B, _, π', e1, -, -, -, lc, AE⟩ := sup_centralizer_le_comap_and_ae (K := k) A Y (π := ϖ) ⟨ci.subtype_mk _, i1, w1, Subgroup.isOpen_of_mem_nhds (g := 1) _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S₀, fun s m => by
        obtain ⟨d, a, b⟩ := o2 (.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, l1 x.2⟩) (h0 _ m) (dn _ (s.restrictScalars k).commutes)
        exact ⟨⟨d, a⟩, AlgEquiv.ext fun x => (w2 _ x).trans (DFunLike.congr_fun b x)⟩⟩), SetLike.ext fun e => ⟨fun h => (kr.le ⟨AlgEquiv.ext fun x => (w2 e x).symm.trans (DFunLike.congr_fun (MonoidHom.mem_ker.1 h) x), e.2⟩).imp fun q o => Subtype.ext o, by
        rintro ⟨q, rfl⟩; exact AlgEquiv.ext fun x => (w2 _ x).trans (DFunLike.congr_fun (kr.ge ⟨q, rfl⟩).1 x)⟩, hi⟩ (by
      rintro _ ⟨n, hn, h⟩ ⟨d, rfl⟩
      obtain ⟨n', h1, h2⟩ := OpenSubgroupCriterionThirdCase.exists_isMaximal_sub_mem_of_ne_top (fun z => (mem_integralClosure_adjoin_iff (K := K) (k := k) (A : Set Ω) z).symm) _ n hn.ne_top h
      obtain ⟨q, a, b⟩ := lift d d.2 ⟨n', h1, fun y z u => h2 y z (u.trans (w2 ..).symm)⟩
      exact ⟨⟨_, mul_mem (inv_mem (iD q)) d.2⟩, AlgEquiv.ext fun x => by rw [w2, w2, a], b⟩)
    replace e1 : ∀ e z, π' e z = ρ e.1 z := fun e z => (DFunLike.congr_fun (e1 e) z).trans (w2 e z)
    obtain ⟨T, G, tb, fx⟩ := exists_fixing_set_fixes_algebraMap k Ω pt
    have i0 := Nat.eq_zero_of_zero_dvd ((show (MulAut.conj.range.comap (α.comp D.subtype)).index = 0 by rw [Subgroup.index_comap, MonoidHom.range_comp, D.range_subtype]; exact inf) ▸ Subgroup.index_dvd_of_le lc)
    have n1 : SurfaceActionLimitTower.HasNoFiniteCyclicOrbit (i.codRestrict D iD) := fun x x1 V => by_contra fun n => by
      obtain ⟨y, y1, U, u⟩ := nt p Y H α D cα nD cD inn inf (fun v c z => ka v c (sup_le (by rintro _ ⟨q, rfl⟩; exact z _ 1 one_ne_zero ⟨q, by rw [pow_one, aj]⟩) fun e m => z e 1 one_ne_zero ⟨1, by rw [pow_one, map_one, m]⟩)) x x1 V
        fun e m => by_contra fun o => n ⟨e, m, fun q w => o ⟨q, by rwa [← hi, Subgroup.mem_map_iff_mem i1] at w⟩⟩
      obtain ⟨e, m, w⟩ := nf y y1 U
      exact (u e m).elim fun q o => w q ⟨_, o, hα e y⟩
    refine f1_mono (by rintro c ⟨e, _, o⟩; exact ⟨_, ⟨e, e.2, rfl⟩, funext fun y => i1 ((hi e y).trans (o y).symm)⟩) ((AE (eq p k Y.odd) Y.g Y.a Y.b Y.sf Y.pro _ rfl).1 (by
      rwa [show (Ge _).comap π' = ⊤ from eq_top_iff.2 fun e _ => (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => (f1_cst (K := k) (k := k) x o).elim fun c t => t ▸ ((π' e).restrictScalars k).commutes c, Subgroup.relIndex_top_right]) n1
      (AE (nb p k Y.odd ((Algebra.IsAlgebraic.cardinalMk_le_max K k).trans (max_le pt.1 Cardinal.aleph0_le_continuum)) T tb) Y.g Y.a Y.b Y.sf Y.pro i0 ⟨A ∪ (S₁ ∪ G), fun s o m => ?_⟩ n1)).1
    obtain ⟨e, he⟩ := h1 (.ofRingEquiv (f := s) fun x => (adjoin_le_iff (T := (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField (fx s m fun x h => o x (by simp [h])))).2 (fun z h => o z (Finset.mem_union_left _ h)) x.2) fun x h => o x (by simp [h])
    replace he : ∀ x, ρ e x = s x := DFunLike.congr_fun he
    refine ⟨α e, cα.comp (.prodMk_right e), fun d => ⟨⟨e * d * e⁻¹, nD.conj_mem _ d.2 e⟩, fun z => by simp [e1, ← he], fun y y' h => Subtype.ext ?_⟩⟩
    replace h : i y' = d * i y * (d : H)⁻¹ := congrArg Subtype.val h
    show i (α e y') = e * d * e⁻¹ * i (α e y) * (e * d * e⁻¹)⁻¹
    rw [hα, hα, h]; group
  obtain ⟨N₀, h0⟩ := exists_open_subgroup_inner_of_centralizes Y α cα D cD z1 (irreducibleLayersFiniteIndex_of_gram universalStatement_holds foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds)) inn gl
  obtain ⟨N, oN, r1, r2, r3⟩ : ∃ N : Subgroup H, IsOpen (N : Set H) ∧ (∀ y, i y ∈ N) ∧ (∀ h ∈ N, ρ h = 1 → α h ∈ MulAut.conj.range) ∧ ∀ h ∈ N, ρ h ∈ Ge _ → ∃ d ∈ N, d ∈ D ∧ ρ d = ρ h := by
    obtain ⟨C, c1, c2⟩ := C.exists_Cr_subset_of_isOpen Y N₀.isOpen N₀.one_mem
    have kc := fun h => cα.comp (Continuous.prodMk_right h)
    let V : Subgroup H := ⟨⟨⟨{h | ∀ q, (α h q)⁻¹ * q ∈ C}, fun {a b} u v q => by simpa [mul_assoc] using mul_mem (u (α b q)) (v q)⟩, by simp⟩, fun {a} u q => by simpa using inv_mem (u (α a⁻¹ q))⟩
    have oV : IsOpen (V : Set H) := Subgroup.isOpen_of_mem_nhds (g := 1) _ ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : H)) (P := fun e q => (α e q)⁻¹ * q ∈ C)
      fun q _ => ((cα.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem (c1.1.mem_nhds C.one_mem)).mono fun e h q => h q trivial)
    have : i.range.Normal := kr ▸ inferInstance
    have oR := Subgroup.isOpen_mono (le_sup_right (a := i.range)) oV
    have := Subgroup.quotient_finite_of_isOpen _ oR
    have := (i.range ⊔ V).finiteIndex_of_finite_quotient
    obtain ⟨O, o1, o2⟩ := exists_nhds_one_mem_map_of_isClosed ρ cρ (Ge _) (X := (i.range ⊔ V) ⊓ D) ((Subgroup.isClosed_of_isOpen _ oR).inter cD) (Y := D) (by rw [Subgroup.inf_relIndex_right]; exact Subgroup.FiniteIndex.index_ne_zero) ix
    obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 o1)
    refine ⟨(i.range ⊔ V) ⊓ W.toSubgroup.comap ρ, oR.inter (W.isOpen.preimage cρ), fun y => ⟨Subgroup.mem_sup_left ⟨y, rfl⟩, Subgroup.ker_le_comap _ _ (kr.ge ⟨y, rfl⟩).1⟩, fun h m z => ?_,
      fun h m g => let ⟨d, a, b⟩ := o2 _ (interior_subset (w m.2)) g; ⟨d, ⟨a.1, show ρ d ∈ W.toSubgroup from b ▸ m.2⟩, a.2, b⟩⟩
    obtain ⟨_, ⟨q, rfl⟩, v, a, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m.1
    rw [map_mul, show ρ (i q) = 1 from (kr.ge ⟨q, rfl⟩).1, one_mul] at z
    rw [map_mul, aj]
    refine mul_mem ⟨q, rfl⟩ (h0 _ ⟨kc v, ?_⟩ fun q => c2 (a q))
    rintro _ ⟨d, b, rfl⟩
    exact (kr.le ⟨show ρ (v * d * v⁻¹ * d⁻¹) = 1 by simp [z], D.mul_mem (nD.conj_mem d b v) (D.inv_mem b)⟩).imp fun y t => by rw [← aj, t]; simp
  obtain ⟨G, _, _, _, _, _, L, ki, kc, -, into⟩ := exists_compact_continuous_aut_group (endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf)
  obtain ⟨J, cJ, hJ⟩ := into Y.Q MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)
  have o1 := top_inf_eq N ▸ isOpen_map_inf_of_isOpen_map ρ cρ ⊤ N isClosed_univ oN (MonoidHom.range_eq_map ρ ▸ oρ)
  replace dn : ∀ s, IsInertiaAtMaximalIdeal A s → s ∈ Ge _ := fun s ⟨n, a, b⟩ => (f1_fix (k := k) A _ n a.ne_top (s.restrictScalars K) b fun x o => s.commutes ⟨x, subset_adjoin _ _ o⟩).elim fun t u => dn s fun c => (u _).symm.trans ((t.restrictScalars k).commutes c)
  obtain ⟨k, ck, hk⟩ := into H α cα
  let M := N.map (k.prod ρ)
  have : CompactSpace M := isCompact_iff_compactSpace.1 ((N.isClosed_of_isOpen oN).isCompact.image (ck.prodMk cρ))
  let m : N →* M := ((k.prod ρ).comp N.subtype).codRestrict M fun n => ⟨n, n.2, rfl⟩
  have cm : Continuous m := ((ck.prodMk cρ).comp continuous_subtype_val).subtype_mk _
  have ms : Function.Surjective m := fun ⟨_, n, a, rfl⟩ => ⟨⟨n, a⟩, rfl⟩
  let j : Y.Q →* M := (J.prod 1).codRestrict M fun y => ⟨i y, r1 y, Prod.ext (ki ((hk _).trans ((aj y).trans (hJ y).symm))) (kr.ge ⟨y, rfl⟩).1⟩
  let π : M →* _ := (MonoidHom.snd _ _).comp M.subtype
  let κ : M →* _ := L.comp ((MonoidHom.fst _ _).comp M.subtype)
  have km : ∀ n, κ (m n) = α n := fun n => hk n
  have kj : ∀ y, κ (j y) = MulAut.conj y := hJ
  have ij : Function.Injective j := (injective_iff_map_eq_one _).2 fun y e => eq_one_of_centralizes_openSubgroup Y ⊤ y fun v _ => mul_inv_eq_iff_eq_mul.1 (by
    rw [← MulAut.conj_apply, ← kj, e, map_one]; rfl)
  have hκ : ∀ e y, j (κ e y) = e * j y * e⁻¹ := fun e y => Subtype.ext (Prod.ext (ki (MulEquiv.ext fun x => by
    show κ (j _) x = κ (e * j y * e⁻¹) x
    simp [kj])) (show 1 = π (e * j y * e⁻¹) by rw [map_mul, map_mul, show π (j y) = 1 from rfl]; simp))
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨(cJ.prodMk continuous_const).subtype_mk _, ij, continuous_snd.comp continuous_subtype_val,
    Subgroup.isOpen_mono (by rintro _ ⟨n, a, rfl⟩; exact ⟨m ⟨n, a⟩, rfl⟩) o1, le_antisymm (ms.forall.2 fun n a => (r2 n n.2 a).imp fun y b =>
      Subtype.ext (Prod.ext (ki ((hJ y).trans (b.trans (hk n).symm))) a.symm)) (by rintro _ ⟨y, rfl⟩; rfl), hκ⟩
  have ix : (((Ge _).comap π).map κ).relIndex (D.map α) ≠ 0 := (fun z => by
      rw [← Subgroup.relIndex_comap] at z
      have z' := Subgroup.relIndex_eq_zero_of_le_left (H := N ⊓ D) (fun e a => by exact ⟨m ⟨e, a.1⟩, le ⟨e, a.2, rfl⟩, km _⟩) z
      rw [Subgroup.inf_relIndex_right] at z'
      have := N.quotient_finite_of_isOpen oN
      exact N.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z'))
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen oN).isCompact
  obtain ⟨⟨e, u⟩, v⟩ := kw p Y M j κ _ ⟨K, Ω, _, ‹_›, _, _, ‹_›, A, ‹_›, π, pt, ex, by
      rintro _ a ⟨e, rfl⟩
      obtain ⟨e, rfl⟩ := ms e
      obtain ⟨d, b, c, t⟩ := r3 e e.2 (dn _ a)
      obtain ⟨q, u, w⟩ := lift d c (t ▸ a)
      exact ⟨m ⟨_, mul_mem (inv_mem (r1 q)) b⟩, u.trans t, (km _).trans w⟩, rfl⟩ (by_contra fun z => Subgroup.relIndex_ne_zero_trans z ix inf) fun x o V => by
    obtain ⟨_, ⟨e, he, rfl⟩, v⟩ := nf x o ⟨(V.toSubgroup.comap m).map N.subtype, oN.isOpenMap_subtype_val _ (V.isOpen.preimage cm)⟩
    exact ⟨_, he, fun q w => v q ⟨_, by rwa [← hκ, km, Subgroup.mem_map_iff_mem ij] at w, hα ..⟩⟩
  obtain ⟨e, rfl⟩ := ms e
  refine ⟨⟨e, km e ▸ u⟩, fun f c h => v f c (map_one m ▸ mem_of_superset ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (cm.isClosedMap.isQuotientMap cm ms)).isOpenMap.image_mem_nhds (continuous_subtype_val.tendsto' 1 1 rfl h)) ?_)⟩
  rintro _ ⟨e, a, rfl⟩
  exact fun y => (congrArg (fun c : MulAut Y.Q => f (c y)) (km e)).trans (a y)
end ProPGrothendieck.SO.W.T
