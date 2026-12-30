import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.HyperplanePoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.FormPullback

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pt_cntAlg_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)] (hc : OrbitCountBound (Qb p) (T.M M.V))
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHoms₂AtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsCrossedEmbeddingOverAlgClosureAtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) (L : Subfield z.G.CC)
    (hL : ∀ c : Qb p, z.G.io (algebraMap (Qb p) ℂ_[p] c) ∈ L) (hθ : ∀ j, z.G.θ j ∈ L) :
    ∀ a ∈ T.M M.V, isAlgebraicOverSubfield L (io a) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have hV : IsOpen (M.V : Set X.F) := (exists_pair_foxDerivationMatrix₂_atEveryPrime M).1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, mem_field_of_markedCuspVector_atEveryPrime hg ho T hV (hw l) (h l)⟩
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M M.V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g0)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g0)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g0))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · refine (hne (funext fun l => ?_)).elim
      have : g0 l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      have h1 : g0 l = 0 := by simpa using this
      have h2 := congrArg (fun y : T.M M.V => (y : T.KK)) h1
      simpa [g0] using h2
    · exact hpos
  let φ : T.M M.V →ₐ[Qb p] z.G.CC := { io.comp (algebraMap (T.M M.V) T.KK) with commutes' := hio }
  obtain ⟨-, -, halg⟩ := hc z.G.CC (M.d + 1) m g0 z.G.θ f (algebraicIndependent_theta_over_algClosure z.G) hf hm hsp
  have hφ : φ ∈ HyperplanePointSet (Qb p) g0 z.G.θ := h0
  intro a ha
  exact halg φ hφ L hL hθ ⟨a, ha⟩

theorem hyperplane_point_not_mem_constants₃_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)]
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHoms₂AtEveryPrime A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsCrossedEmbeddingOverAlgClosureAtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) : io T.toPre0AtEveryPrime.x ∉ z.G.C' := by
  classical
  intro hx
  have hV : IsOpen (M.V : Set X.F) := (exists_pair_foxDerivationMatrix₂_atEveryPrime M).1
  let E : IntermediateField (Qb p) T.KK := (z.G.C'.comap io).toIntermediateField fun s => by
    rw [Subfield.mem_comap, hio]
    exact (z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) T.KK RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr hx
  have hr : ∀ r : RatFunc (Qb p), io (algebraMap (RatFunc (Qb p)) T.KK r) ∈ z.G.C' := fun r =>
    hle (pt_rat r)
  have hmem : ∀ j, io (g j) ∈ z.G.C' := by
    intro j
    refine pt_mem_of_alg _ z.G.C'_alg ?_
    let g0 : T.M M.V := ⟨g j, mem_field_of_markedCuspVector_atEveryPrime hg ho T hV (hw j) (h j)⟩
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) g0
    let ψ : T.M M.V →+* z.G.CC := io.comp (algebraMap (T.M M.V) T.KK)
    refine ⟨Q.map (ψ.comp (algebraMap (RatFunc (Qb p)) (T.M M.V))), (hQm.map _).ne_zero, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hr _
    · rw [Polynomial.eval_map, show io (g j) = ψ g0 from rfl, ← Polynomial.hom_eval₂, hQ, map_zero]
  have hli := (algebraicIndependent_theta_over_constants z.G (k := z.G.C') fun c => c.2).linearIndependent
  have hz := Fintype.linearIndependent_iff.mp hli (fun j => ⟨io (g j), hmem j⟩) (by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl)
  refine hne (funext fun j => ?_)
  have := congrArg Subtype.val (hz j)
  exact io.injective (by simpa using this)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem pt_agree_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)}
    (hB : GensAtEveryPrime T V B U) {L : Type} [Field L] (f f' : T.KK →+* L)
    (hq : ∀ s : Qb p, f (algebraMap (Qb p) T.KK s) = f' (algebraMap (Qb p) T.KK s))
    (hb : ∀ b ∈ B, f b = f' b) : ∀ a ∈ T.M V, f a = f' a := by
  intro a ha
  let E : IntermediateField (Qb p) T.KK := (f.eqLocusField f').toIntermediateField hq
  have hle : IntermediateField.adjoin (Qb p) (B : Set T.KK) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun b hb' => hb b hb'
  exact hle (hB.2.2.1 a ha)

theorem pt_lift_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)} (hB : GensAtEveryPrime T V B U) {n : ℕ} (G : GaussField₂ p n)
    (io : T.KK →+* G.CC) (hio : IsCrossedEmbeddingOverAlgClosureAtEveryPrime T G io) (σ : RingAut G.CC) (u : padicInertiaSubgroup p) (hu : u ∈ U)
    (hσ : ∀ a, σ (G.io a) = G.io ((u : padicAbsGaloisGroup p) • a)) (hσB : ∀ b ∈ B, σ (io b) = io b) :
    ∃ e : T.E, (e : CrossedProductAtEveryPrime A).left ∈ V ∧ (((e : CrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
      ∀ a, σ (io a) = io (T.act e a) := by
  classical
  obtain ⟨hfd, hgal, hγ, -⟩ := hg X A T V hV
  obtain ⟨e0, he0V, he0u, he0B⟩ := hB.2.2.2 u hu
  have hinv : ∀ b ∈ B, T.act e0⁻¹ b = b := fun b hb => by
    conv_lhs => rw [← he0B b hb]
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  let ψ : T.KK →+* G.CC := (σ.toRingHom.comp (io.comp (T.act e0⁻¹ : T.KK ≃+* T.KK).toRingHom))
  have hψq : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = io (algebraMap (Qb p) T.KK s) := fun s => by
    show σ (io (T.act e0⁻¹ (algebraMap (Qb p) T.KK s))) = _
    rw [T.semi, hio, hσ, hio]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    have : (((e0⁻¹ : T.E) : CrossedProductAtEveryPrime A).right : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p)⁻¹ := by rw [← he0u]; simp
    rw [this]
    exact congrArg (algebraMap (Qb p) ℂ_[p]) ((u : padicAbsGaloisGroup p).apply_symm_apply s)
  have hψB : ∀ b ∈ B, ψ b = io b := fun b hb => by
    show σ (io (T.act e0⁻¹ b)) = _
    rw [hinv b hb, hσB b hb]
  have hMV := pt_agree_atEveryPrime T hB ψ io hψq hψB
  let _ : Algebra T.KK G.CC := io.toAlgebra
  have : Normal (T.M V) T.KK := IsGalois.to_normal
  let ι : T.KK →ₐ[T.M V] G.CC := { ψ with commutes' := fun r => hMV r r.2 }
  let γ0 : T.KK →ₐ[T.M V] T.KK := ι.restrictNormal T.KK
  have hγ0 : ∀ a, io (γ0 a) = ψ a := fun a => ι.restrictNormal_commutes T.KK a
  let γ : T.KK ≃ₐ[T.M V] T.KK := AlgEquiv.ofBijective γ0 (γ0.normal_bijective (T.M V) T.KK T.KK)
  obtain ⟨d, ⟨hdD, hdV⟩, hd⟩ := (hγ γ).exists
  let e : T.E := ⟨AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d, hdD⟩ * e0
  refine ⟨e, ?_, ?_, fun a => ?_⟩
  · show (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d * (e0 : CrossedProductAtEveryPrime A)).left ∈ V
    simpa using V.mul_mem hdV he0V
  · show (((AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d * (e0 : CrossedProductAtEveryPrime A)).right : A.G1) : padicAbsGaloisGroup p) = _
    simpa using he0u
  · have h1 : σ (io a) = ψ (T.act e0 a) := by
      show σ (io a) = σ (io (T.act e0⁻¹ (T.act e0 a)))
      rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [h1, ← hγ0, show γ0 (T.act e0 a) = γ (T.act e0 a) from rfl, hd, tower_action_eq_act_inl₂_atEveryPrime T hdD]
    show io (T.act ⟨AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d, hdD⟩ (T.act e0 a)) = io (T.act (⟨AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl d, hdD⟩ * e0) a)
    rw [map_mul]
    rfl

theorem pt_lift_uniq_atEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (e e' : T.E) (h : ∀ a, σ (io a) = io (T.act e a)) (h' : ∀ a, σ (io a) = io (T.act e' a)) : e = e' :=
  T.faith (RingEquiv.ext fun a => io.injective ((h a).symm.trans (h' a)))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem isAlgebraicOverSubfield_of_mem_tower_field_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (hio : IsCrossedEmbeddingOverAlgClosureAtEveryPrime T G io) (K : Subfield G.CC)
    (hx : isAlgebraicOverSubfield K (io T.x)) (hq : ∀ c : Qb p, isAlgebraicOverSubfield K (G.io (algebraMap (Qb p) ℂ_[p] c))) :
    ∀ b ∈ T.M V, isAlgebraicOverSubfield K (io b) := by
  classical
  intro b hb
  have := (hg X A T V hV).1
  let S : Set G.CC := insert (io T.x) (Set.range fun c : Qb p => G.io (algebraMap (Qb p) ℂ_[p] c))
  let L1 : Subfield G.CC := Subfield.closure ((K : Set G.CC) ∪ S)
  let E : IntermediateField (Qb p) T.KK := (L1.comap io).toIntermediateField fun s => by
    rw [Subfield.mem_comap, hio]
    exact Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) T.KK RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert _ _)))
  have hr : ∀ r : RatFunc (Qb p), io (algebraMap (RatFunc (Qb p)) T.KK r) ∈ L1 := fun r => hle (pt_rat r)
  refine pt_alg_trans K S ?_ ?_
  · rintro t (rfl | ⟨c, rfl⟩)
    · exact hx
    · exact hq c
  · let g0 : T.M V := ⟨b, hb⟩
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) g0
    let ψ : T.M V →+* G.CC := io.comp (algebraMap (T.M V) T.KK)
    refine ⟨Q.map (ψ.comp (algebraMap (RatFunc (Qb p)) (T.M V))), (hQm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hr _
    · rw [Polynomial.eval_map, show io b = ψ g0 from rfl, ← Polynomial.hom_eval₂, hQ, map_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem pt_unif_atEveryPrime (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (U : Subgroup (padicInertiaSubgroup p)) (hUo : IsOpen (U : Set (padicInertiaSubgroup p)))
    (hle : U ≤ X.H0) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∃ W' : Subgroup X.F, IsOpen (W' : Set X.F) ∧
      ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ U → ∀ f ∈ W', X.ρ u f ∈ W := by
  have hUc : IsCompact (U : Set (padicInertiaSubgroup p)) := (U.isClosed_of_isOpen hUo).isCompact
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  let j : U → A.G1 := fun u => ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp (hle u.2)⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hK : IsCompact (Set.range j) := isCompact_range hj
  let f : A.G1 × X.F → X.F := fun q => A.ρ1 q.1 q.2
  have hn : IsOpen (f ⁻¹' (W : Set X.F)) := hW.preimage A.cont
  have hsub : Set.range j ×ˢ ({1} : Set X.F) ⊆ f ⁻¹' (W : Set X.F) := by
    rintro ⟨g, y⟩ ⟨-, hy⟩
    have hy1 : y = 1 := hy
    subst hy1
    show A.ρ1 g 1 ∈ W
    rw [map_one]
    exact W.one_mem
  obtain ⟨u0, v, -, hv, hKu, h1v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hn hsub
  obtain ⟨c, hc, h1c, hcv⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (h1v (Set.mem_singleton 1)) hv
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hc h1c
  refine ⟨H.toSubgroup, H.isOpen, fun u hu y hy => ?_⟩
  let g : A.G1 := ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp u.2⟩
  have hg : g ∈ Set.range j := ⟨⟨_, hu⟩, rfl⟩
  have h := huv (Set.mk_mem_prod (hKu hg) (hcv (hH hy)))
  rw [← A.res u g rfl]
  exact h

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem pt_fact_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hGs : GeneratorsOpenStabiliserAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n)
    (io : T.KK →+* G.CC) (hio : IsCrossedEmbeddingOverAlgClosureAtEveryPrime T G io) (S : gaussFieldSetting p G.CC) (Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm S)
    (hAio : Ar.io = G.io) (res : isometricAutFixing Ar.H →* Ar.U) (hres : GaussFieldAbelConverse.IsRes Ar res)
    (h5 : ∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) → ∃ T1 : Finset G.CC,
      finsetAlgebraicOver Ar.H T1 ∧ ∀ σ : isometricAutFixing Ar.H, (∀ s ∈ T1, σ.1 s = s) → (res σ : padicInertiaSubgroup p) ∈ V)
    (hUle : Ar.U ≤ X.H0)
    (hMalg : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ b ∈ T.M V, isAlgebraicOverSubfield Ar.H (io b))
    (E : isometricAutFixing Ar.H → T.E)
    (hEu : ∀ σ, ((((E σ : T.E) : CrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) =
      (((res σ : Ar.U) : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (hEa : ∀ σ a, σ.1 (io a) = io (T.act (E σ) a)) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    factorsThroughFiniteQuotient Ar.H fun σ => (QuotientGroup.mk ((E σ : CrossedProductAtEveryPrime A).left) : X.F ⧸ W) := by
  classical
  obtain ⟨W', hW'o, hW'⟩ := pt_unif_atEveryPrime A Ar.U Ar.U_open hUle W hW
  obtain ⟨B2, U2, -, hB2⟩ := hGs X A T W' ∅ hW'o (by simp)
  obtain ⟨T1, hT1a, hT1⟩ := h5 U2 hB2.1
  refine ⟨T1 ∪ B2.image io, fun s hs => ?_, fun σ τ hστ => ?_⟩
  · rcases Finset.mem_union.mp hs with hs | hs
    · exact hT1a s hs
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hMalg W' hW'o b (hB2.2.1 b hb)
  · let ε : isometricAutFixing Ar.H := σ⁻¹ * τ
    have hε : ∀ s ∈ T1 ∪ B2.image io, ε.1 s = s := by
      intro s hs
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs]
      exact σ.1.symm_apply_apply s
    have hεU : (res ε : padicInertiaSubgroup p) ∈ U2 := hT1 ε fun s hs => hε s (Finset.mem_union_left _ hs)
    have hεres : ∀ a, ε.1 (G.io a) = G.io ((((res ε : Ar.U) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a) := by
      intro a
      have := hres ε a
      rw [hAio] at this
      exact this
    obtain ⟨e2, he2W, -, he2a⟩ := pt_lift_atEveryPrime hg T hW'o hB2 G io hio ε.1 (res ε) hεU hεres
      (fun b hb => hε _ (Finset.mem_union_right _ (Finset.mem_image_of_mem io hb)))
    have hEε : E ε = e2 := pt_lift_uniq_atEveryPrime T G io ε.1 _ _ (hEa ε) he2a
    have hEτ : E τ = E σ * E ε := by
      refine pt_lift_uniq_atEveryPrime T G io τ.1 _ _ (hEa τ) fun a => ?_
      have hτ : σ * ε = τ := mul_inv_cancel_left σ τ
      rw [← hτ]
      show σ.1 (ε.1 (io a)) = _
      rw [hEa ε, hEa σ, map_mul]
      rfl
    show (QuotientGroup.mk _ : X.F ⧸ W) = QuotientGroup.mk _
    rw [QuotientGroup.eq, hEτ]
    show ((E σ : CrossedProductAtEveryPrime A).left)⁻¹ * ((E σ : CrossedProductAtEveryPrime A) * (E ε : CrossedProductAtEveryPrime A)).left ∈ W
    rw [AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.mul_left, A.co_in _ _ (by rw [hEu σ]; exact (res σ : padicInertiaSubgroup p).2)
      (by rw [hEu ε]; exact (res ε : padicInertiaSubgroup p).2), mul_one, inv_mul_cancel_left]
    let u : X.H0 := ⟨(res σ : padicInertiaSubgroup p), hUle (res σ).2⟩
    rw [A.res u _ (hEu σ), hEε]
    exact hW' u (res σ).2 _ he2W

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints.PT

end
