import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FiniteRankTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.GoodReduction
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.CongruenceSubgroups
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral
open SimpleTraceFormula.Soft (component_localEmbedding₂ component_localInclusion_of_ne)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.FiniteRankTraceDecomposition
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)
scoped instance iB (w : Pl E) : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
scoped instance iL (w : Pl E) : LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
scoped instance iG : LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := Sf.locallyCompactGroup_finiteAdelicUnitaryGroup
def PP (w : Pl E) : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 →* GLv (Fin N) w := (cp w).comp ((FiniteAdelicUnitaryGroup₂ E N).subtype.comp (phi q).toMonoidHom)
theorem localProjection_eq (w : Pl E) (g) : PP q w g = cp w (q.e g.1) := rfl
theorem PP_conjugate_place_eq_Jm {w u : Pl E} (h : cP w = u) (g) : PP q u g = ConjugateTransposeInverse h (PP q w g) := mem_finiteAdelicUnitary_iff_localComponent.1 (phi q g).2 w u h
theorem ext_of_localProjection {g g' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅} (h : ∀ u, PP q u g = PP q u g') : g = g' := (phi q).injective (Subtype.ext (finiteAdelicGL_ext₂ h))
theorem eq_of_PP_eq_of_ne_cP (w : Pl E) (hw : cP w ≠ w) {g g' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅} (h : ∀ u, u ≠ cP w → PP q u g = PP q u g') : g = g' :=
  ext_of_localProjection q fun u => by
    by_cases e : u = cP w
    · rw [PP_conjugate_place_eq_Jm q e.symm, PP_conjugate_place_eq_Jm q e.symm, h w hw.symm]
    · exact h u e
theorem cp_star_jF_eq_one {w u : Pl E} (a : GLv (Fin N) w) (h : u ≠ cP w) : cp u (star (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2) = 1 := by
  rw [localComponent_star (AutomorphyLiftingStatement.cPl_cPl u), component_localInclusion_of_ne (fun e => h (by rw [← e]; exact (AutomorphyLiftingStatement.cPl_cPl u).symm)), map_one, inv_one]
def j0 (w : Pl E) (a : GLv (Fin N) w) : SimpleTraceFormula.GF E N := (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 * (star (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2)⁻¹
theorem component_embedding_of_ne_conjPlace {w u : Pl E} (a : GLv (Fin N) w) (h : u ≠ cP w) : cp u (j0 w a) = cp u (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 := by
  rw [j0, map_mul, map_inv, cp_star_jF_eq_one a h, inv_one, mul_one]
theorem j0_mem {w : Pl E} (hw : cP w ≠ w) (a : GLv (Fin N) w) : j0 w a ∈ FiniteAdelicUnitaryGroup₂ E N := by
  show star (j0 w a) * j0 w a = 1
  have c : star (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 = (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 * star (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 := finiteAdelicGL_ext₂ fun u => by
    by_cases e : u = w
    · subst e; rw [map_mul, map_mul, cp_star_jF_eq_one a hw.symm, mul_one, one_mul]
    · rw [map_mul, map_mul, component_localInclusion_of_ne e, mul_one, one_mul]
  calc _ = ((AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2)⁻¹ * (star (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2) * (star (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2)⁻¹ := by
        rw [j0, star_mul, star_inv, star_star]; group
    _ = 1 := by rw [c]; group
def j1 {w : Pl E} (hw : cP w ≠ w) (a : GLv (Fin N) w) : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 := (phi q).symm ⟨j0 w a, j0_mem hw a⟩
theorem PP_j1_eq_cp_jF {w u : Pl E} (hw : cP w ≠ w) (a : GLv (Fin N) w) (h : u ≠ cP w) : PP q u (j1 q hw a) = cp u (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 := by
  rw [← component_embedding_of_ne_conjPlace a h]
  exact congrArg (fun x : FiniteAdelicUnitaryGroup₂ E N => cp u x.1) ((phi q).apply_symm_apply _)
def jj {w : Pl E} (hw : cP w ≠ w) : GLv (Fin N) w →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 := MonoidHom.mk' (j1 q hw) fun a b =>
  eq_of_PP_eq_of_ne_cP q w hw fun u hu => by rw [map_mul, PP_j1_eq_cp_jF q hw _ hu, PP_j1_eq_cp_jF q hw _ hu, PP_j1_eq_cp_jF q hw _ hu, map_mul, Prod.snd_mul, map_mul]
theorem PP_jj_self {w : Pl E} (hw : cP w ≠ w) (a) : PP q w (jj q hw a) = a := (PP_j1_eq_cp_jF q hw a hw.symm).trans (component_localEmbedding₂ w a)
theorem PP_jj_eq_one_of_ne {w u : Pl E} (hw : cP w ≠ w) (a) (h : u ≠ w) (h' : u ≠ cP w) : PP q u (jj q hw a) = 1 :=
  (PP_j1_eq_cp_jF q hw a h').trans (component_localInclusion_of_ne h a)
theorem e_cont : Continuous fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => q.e g.1 := q.e.continuous.comp continuous_subtype_val
theorem continuous_splitPlaceEmbedding {w : Pl E} (hw : cP w ≠ w) : Continuous (jj q hw) := by
  have c : Continuous fun a : GLv (Fin N) w => q.e.symm (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w a).2 :=
    q.e.symm.continuous.comp (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w))
  refine Continuous.subtype_mk (f := fun a => q.e.symm (j0 w a)) ((c.mul (Sf.star_cont_HF.comp c).inv).congr fun a => ?_) _
  apply q.e.injective
  simp [j0, q.e_star]
theorem spl (hS : SimpleTraceFormula.Soft E N) {w : Pl E} (hw : cP w ≠ w) : LocA.Spl (jj q hw) (PP q w) where
  c1 := continuous_splitPlaceEmbedding q hw
  cp := (hS.continuousLocalComponent w).comp (e_cont q)
  pj := PP_jj_self q hw
  comm a b hb := eq_of_PP_eq_of_ne_cP q w hw fun u hu => by
    by_cases e : u = w
    · subst e; rw [map_mul, map_mul, hb, mul_one, one_mul]
    · rw [map_mul, map_mul, PP_jj_eq_one_of_ne q hw a e hu, mul_one, one_mul]
  lg := Sf.locallyProfinite_finAdelicUnitary
theorem loc_iff (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (Y : Submodule ℂ M.Y) {w : Pl E} (hw : cP w ≠ w) (ρ : Rp (GLv (Fin N) w)) :
    IsSplitLocalComponent q M Y w ρ ↔ LocA.OccursAlong (jj q hw) M Y ρ := by
  refine ⟨fun ⟨⟨s, i⟩, j, j0, jN, jh⟩ => ⟨s, i, j, j0, jN, fun a y => ?_⟩,
    fun ⟨s, i, j, j0, jN, jh⟩ => ⟨⟨s, i⟩, j, j0, jN, fun g hg y => ?_⟩⟩
  · have := jh (jj q hw a) (fun u h1 h2 => PP_jj_eq_one_of_ne q hw a h1 h2) y
    rwa [← localProjection_eq, PP_jj_self] at this
  · have e : jj q hw (PP q w g) = g := eq_of_PP_eq_of_ne_cP q w hw fun u hu => by
      by_cases e : u = w
      · subst e; rw [PP_jj_self]
      · rw [PP_jj_eq_one_of_ne q hw _ e hu]; exact (hg u e hu).symm
    have := jh (PP q w g) y
    rwa [e] at this
variable (W : UnitaryTraceComparison.Half E)
def InertIntegralSubgroup : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := ⨅ w, ⨅ (_ : cP w = w), (Kw w N).comap (PP q w)
theorem mem_CC {g} : g ∈ InertIntegralSubgroup q ↔ ∀ w, cP w = w → PP q w g ∈ Kw w N := by simp [InertIntegralSubgroup]
theorem cases3 (v : Pl E) : cP v = v ∨ v ∈ W.W ∨ ∃ u ∈ W.W, cP u = v := by
  by_cases h : IsInertOrChosenSplit W v
  · exact h.imp_right Or.inl
  · exact .inr (.inr ⟨_, conjPlace_mem_of_not_isInertOrChosenSplit W h, AutomorphyLiftingStatement.cPl_cPl v⟩)
theorem mem_K {g} : q.e g.1 ∈ EverywhereIntegralSet E N ↔ g ∈ InertIntegralSubgroup q ∧ ∀ i : W.W, PP q i.1 g ∈ Kw i.1 N :=
  ⟨fun h => ⟨(mem_CC q).2 fun w _ => h w, fun i => h i.1⟩, fun h v => by
    rcases cases3 W v with e | e | ⟨u, hu, e⟩
    · exact (mem_CC q).1 h.1 v e
    · exact h.2 ⟨v, e⟩
    · rw [← localProjection_eq, PP_conjugate_place_eq_Jm q e]; exact conjugateTransposeInverse_mem_maximalCompact e (h.2 ⟨u, hu⟩)⟩
def DD (S : Finset W.W) : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := InertIntegralSubgroup q ⊓ ⨅ i ∉ S, (Kw i.1 N).comap (PP q i.1)
theorem setOf_integral_outside_eq (S : Finset W.W) : {g | g ∈ InertIntegralSubgroup q ∧ ∀ i ∉ S, PP q i.1 g ∈ Kw i.1 N} = (DD q W S : Set _) := by
  ext g; simp [DD]
theorem isOpen_DD (hA : SoftAt A) (S : Finset W.W) : IsOpen (DD q W S : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) :=
  Subgroup.isOpen_mono (H₁ := U1 q) (fun g hg => by
    have := (mem_K q W).1 ((mem_U1 q).1 hg)
    rw [← SetLike.mem_coe, ← setOf_integral_outside_eq]; exact ⟨this.1, fun i _ => this.2 i⟩) (U1_open q hA)
theorem isCompact_setOf_PP_mem (hS : SimpleTraceFormula.Soft E N) (hA : SoftAt A) (S : Finset W.W) (Q : ∀ i : W.W, Set (GLv (Fin N) i.1)) (hQ : ∀ i, IsCompact (Q i)) :
    IsCompact {g | (g ∈ InertIntegralSubgroup q ∧ ∀ i ∉ S, PP q i.1 g ∈ Kw i.1 N) ∧ ∀ i ∈ S, PP q i.1 g ∈ Q i} := by
  let Q1 : ∀ i : W.W, Set (GLv (Fin N) i.1) := fun i => if i ∈ S then Q i else Kw i.1 N
  have c1 : ∀ i, IsCompact (Q1 i) := fun i => by simp only [Q1]; split_ifs; exacts [hQ i, SymplecticTransfer.integralGLSubgroup_compact]
  let Q2 : ∀ v : Pl E, Set (GLv (Fin N) v) := fun v => if h : v ∈ W.W then Q1 ⟨v, h⟩ else
    if h : cP v ∈ W.W then ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl v) '' Q1 ⟨cP v, h⟩ else Kw v N
  have c2 : ∀ v, IsCompact (Q2 v) := fun v => by
    simp only [Q2]; split_ifs; exacts [c1 ⟨v, _⟩, (c1 ⟨cP v, _⟩).image (continuous_conjugateTransposeInverse _), SymplecticTransfer.integralGLSubgroup_compact]
  have c3 := hS.cptS (S.image (fun i => i.1) ∪ S.image fun i => cP i.1) Q2 c2 fun v hv => by
    simp only [Q2]; split_ifs with h h'
    · simp only [Q1]
      rw [if_neg fun e => hv (Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, e, rfl⟩))]
    · simp only [Q1]
      rw [if_neg fun e => hv (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, e, AutomorphyLiftingStatement.cPl_cPl v⟩))]
      rintro _ ⟨x, hx, rfl⟩; exact conjugateTransposeInverse_mem_maximalCompact _ hx
    · exact subset_rfl
  have c4 := Sf.isClosed_unitarySubgroupOfUnits.isClosedEmbedding_subtypeVal.isCompact_preimage (q.e.toHomeomorph.isCompact_preimage.2 c3)
  refine c4.of_isClosed_subset ?_ ?_
  · have := ((DD q W S).isClosed_of_isOpen (isOpen_DD q W hA S)).inter (isClosed_biInter (s := (S : Set W.W)) fun i _ =>
      (hQ i).isClosed.preimage ((hS.continuousLocalComponent i.1).comp (e_cont q)))
    rw [← setOf_integral_outside_eq] at this
    convert this using 1
    ext g; simp only [Set.mem_inter_iff, Set.mem_iInter]; rfl
  · rintro g ⟨⟨h1, h2⟩, h3⟩ v
    have k : ∀ i, PP q i.1 g ∈ Q1 i := fun i => by simp only [Q1]; split_ifs with h; exacts [h3 i h, h2 i h]
    show PP q v g ∈ Q2 v
    simp only [Q2]; split_ifs with h h'
    · exact k ⟨v, h⟩
    · exact ⟨_, k ⟨_, h'⟩, (PP_conjugate_place_eq_Jm q _ g).symm⟩
    · exact (mem_CC q).1 h1 v (by_contra fun e => h' (conjPlace_mem_of_not_isInertOrChosenSplit W fun y => y.elim e h))
def ad (hS : SimpleTraceFormula.Soft E N) (hA : SoftAt A) : LocalFactorData (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) fun i : W.W => GLv (Fin N) i.1 where
  P i := PP q i.1
  j i := jj q (W_ne W i.2)
  C := InertIntegralSubgroup q
  K i := Kw i.1 N
  cP i := (spl q hS (W_ne W i.2)).cp
  cj i := continuous_splitPlaceEmbedding q _
  pj i := PP_jj_self q _
  pj' i k h a := PP_jj_eq_one_of_ne q _ a (fun e => h (Subtype.ext e)) fun e => W.disj _ i.2 (show cP i.1 ∈ W.W from e ▸ k.2)
  inclusionMem i a := (mem_CC q).2 fun w hw => by
    rw [PP_jj_eq_one_of_ne q _ a (fun e => W_ne W i.2 (e ▸ hw)) fun e => not_isInertOrChosenSplit_conjPlace W i.2 (.inl (e ▸ hw))]; exact one_mem _
  comm i := (spl q hS (W_ne W i.2)).comm
  op S := by rw [setOf_integral_outside_eq]; exact isOpen_DD q W hA S
  cpt := isCompact_setOf_PP_mem q W hS hA
  IsOpenLocalSubgroup₂ i := SymplecticTransfer.integralGLSubgroup_open
  Kc i := SymplecticTransfer.integralGLSubgroup_compact
  lg := Sf.locallyProfinite_finAdelicUnitary
  groupStructure₂ i := (spl q hS (W_ne W i.2)).lg1
variable (hS : SimpleTraceFormula.Soft E N) (hA : SoftAt A)
theorem D0 : ((ad q W hS hA).D ∅ : Set _) = {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 | q.e g.1 ∈ EverywhereIntegralSet E N} := Set.ext fun g =>
  (ad q W hS hA).mem_D.trans (((mem_K q W).trans ⟨fun h => ⟨h.1, fun i _ => h.2 i⟩, fun h => ⟨h.1, fun i => h.2 i (by simp)⟩⟩).symm)
theorem productTestFunction_comp_frame_eq (τ : ProductTestFunction₅ E N) (S : Finset W.W) (h : ∀ i ∉ S, τ.f i.1 = one i.1 N) :
    (fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => fG W τ (q.e g.1)) = (ad q W hS hA).F S fun i => τ.f i.1 := funext fun g => by
  rw [fG, LocalFactorData.F, ← finprod_set_coe_eq_finprod_mem]
  by_cases h1 : g ∈ (ad q W hS hA).D S
  · have h2 := (ad q W hS hA).mem_D.1 h1
    rw [if_pos h1, if_pos (show ∀ w, cP w = w → cp w (q.e g.1) ∈ Kw w N from (mem_CC q).1 h2.1)]
    exact finprod_eq_prod_of_mulSupport_subset _ fun i hi => by_contra fun e => hi (by
      show τ.f i.1 _ = 1
      rw [h i e]; exact if_pos (h2.2 i e))
  · rw [if_neg h1]
    split_ifs with h2
    · have : ¬ ∀ i ∉ S, PP q i.1 g ∈ Kw i.1 N := fun e => h1 ((ad q W hS hA).mem_D.2 ⟨(mem_CC q).2 h2, e⟩)
      simp only [not_forall] at this
      obtain ⟨i, hi, e⟩ := this
      refine finprod_eq_zero _ i (by rw [h i hi]; exact if_neg e) ?_
      exact (Filter.eventually_cofinite.1 (f_ae hS τ (q.e g.1))).preimage Subtype.val_injective.injOn
    · rfl
theorem near {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : SymplecticTransfer.Smooth M.π) {y : M.Y} (hy : ∀ g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅,
    (∀ w, if cP w = w then cp w (q.e g.1) ∈ Kw w N else cp w (q.e g.1) = 1) → M.π g y = y) :
    ∃ (S : Finset W.W) (J : ∀ i : W.W, Subgroup (GLv (Fin N) i.1)), (∀ i, IsOpen (J i : Set (GLv (Fin N) i.1)) ∧
      IsCompact (J i : Set (GLv (Fin N) i.1))) ∧ ∀ g ∈ (ad q W hS hA).U S J, M.π g y = y := by
  have ind : Topology.IsInducing fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => q.e g.1 :=
    q.e.toHomeomorph.isInducing.comp Topology.IsInducing.subtypeVal
  have := (hM y).mem_nhds (x := 1) (by simp)
  rw [ind.nhds_eq_comap, mem_comap] at this
  obtain ⟨V, hV, hV'⟩ := this
  obtain ⟨S', Vv, h1, h2⟩ := hS.nhd V (by rwa [OneMemClass.coe_one, map_one] at hV)
  have : ∀ i : W.W, ∃ J : Subgroup (GLv (Fin N) i.1), IsOpen (J : Set (GLv (Fin N) i.1)) ∧ IsCompact (J : Set (GLv (Fin N) i.1)) ∧
      (J : Set (GLv (Fin N) i.1)) ⊆ Kw i.1 N ∩ (Vv i.1 ∩ ConjugateTransposeInverse rfl ⁻¹' Vv (cP i.1)) := fun i =>
    (ad q W hS hA).groupStructure₂ i _ (inter_mem (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)) (inter_mem (h1 _)
      ((continuous_conjugateTransposeInverse rfl).continuousAt.preimage_mem_nhds (by rw [map_one]; exact h1 _))))
  choose J J1 J2 J3 using this
  have fin : {i : W.W | i.1 ∈ S' ∨ cP i.1 ∈ S'}.Finite := (S'.finite_toSet.preimage Subtype.val_injective.injOn).union
    (S'.finite_toSet.preimage (DefiniteUnitaryGroup.cPl_inj.comp Subtype.val_injective).injOn)
  refine ⟨fin.toFinset, J, fun i => ⟨J1 i, J2 i⟩, fun g hg => ?_⟩
  obtain ⟨g1, g2⟩ := (ad q W hS hA).mem_U.1 hg
  obtain ⟨g0, g1⟩ := (ad q W hS hA).mem_D.1 g1
  have gK : ∀ i : W.W, PP q i.1 g ∈ Kw i.1 N := fun i => (em _).elim (fun e => (J3 i (g2 i e)).1) (g1 i)
  obtain ⟨c, c1, c2⟩ := exists_unitary_localComponent_eq hS W (fun w => if cP w = w then PP q w g else 1)
    (fun w h => by rw [if_pos h]; exact (PP_conjugate_place_eq_Jm q h g).symm) (.of_forall fun w => by
      split_ifs with h; exacts [(mem_CC q).1 g0 w h, one_mem _])
  let c' := (phi q).symm ⟨c, c1⟩
  have c3 : ∀ w, PP q w c' = cp w c := fun w => congrArg (fun x : FiniteAdelicUnitaryGroup₂ E N => cp w x.1) ((phi q).apply_symm_apply _)
  have c4 : ∀ w, PP q w c' = if cP w = w then PP q w g else 1 := fun w => by
    by_cases h : IsInertOrChosenSplit W w
    · rw [c3, c2 w h]
    · rw [if_neg fun e => h (.inl e), PP_conjugate_place_eq_Jm q (AutomorphyLiftingStatement.cPl_cPl w), c3, c2 _ (.inr (conjPlace_mem_of_not_isInertOrChosenSplit W h)), if_neg (W_ne W (conjPlace_mem_of_not_isInertOrChosenSplit W h)), map_one]
  have c5 : ∀ w, PP q w (c'⁻¹ * g) = if cP w = w then 1 else PP q w g := fun w => by
    rw [map_mul, map_inv, c4]; split_ifs <;> simp
  have f1 := hy c' fun w => by
    rw [← localProjection_eq, c4]; split_ifs with h; exacts [(mem_CC q).1 g0 w h, rfl]
  have f2 : M.π (c'⁻¹ * g) y = y := hV' (h2 _ (fun v hv => ?_) fun v _ => ?_)
  · rw [← mul_inv_cancel_left c' g, map_mul, Module.End.mul_apply, f2, f1]
  · rw [← localProjection_eq, c5]
    split_ifs with h
    · exact mem_of_mem_nhds (h1 v)
    rcases cases3 W v with e | e | ⟨u, hu, rfl⟩
    · exact (h e).elim
    · exact (J3 ⟨v, e⟩ (g2 _ (fin.mem_toFinset.2 (.inl hv)))).2.1
    · rw [PP_conjugate_place_eq_Jm q rfl]; exact (J3 ⟨u, hu⟩ (g2 _ (fin.mem_toFinset.2 (.inr hv)))).2.2
  · rw [← localProjection_eq, c5]
    split_ifs with h
    exacts [one_mem _, (mem_K q W).2 ⟨g0, gK⟩ v]
end UnitaryTraceFormula.FiniteRankTraceDecomposition
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.UnitaryDescentAscent SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.FiniteRankTraceDecomposition
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)
abbrev nu (w : Pl E) (N : ℕ) : Measure (GLv (Fin N) w) := SymplecticTransfer.normalizedHaar _ (Kw w N)
theorem nu_spec (w : Pl E) : (nu w N).IsHaarMeasure ∧ nu w N (Kw w N) = 1 :=
  SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩
scoped instance iH (w : Pl E) : (nu w N).IsHaarMeasure := (nu_spec w).1
scoped instance iU (w : Pl E) : IsTwoSidedHaarMeasure (nu w N) := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear _
theorem doubleCoset_maximalCompact (w : Pl E) : doubleCosetIndicator₄ (Kw w N) 1 = one w N := funext fun g => by
  rw [doubleCosetFun_one_eq_indicator, one, Set.indicator_apply]; rfl
variable {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {Y Y' : Submodule ℂ M.Y} {w : Pl E} {ρ ρ' : Rp (GLv (Fin N) w)}
theorem uq (hS : SimpleTraceFormula.Soft E N) (hM : IsSmoothAdmissibleUnitarisable M) (hY : IsIrreducibleSubrepresentation M Y) (hw : cP w ≠ w) : (∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ SymplecticTransfer.Admis ρ.π) ∧
    ∀ ρ ρ', IsSplitLocalComponent q M Y w ρ → IsSplitLocalComponent q M Y w ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨⟨ρ, h1, h2⟩, h3⟩ := LocA.occ M Y hY (spl q hS hw) hM
  exact ⟨⟨ρ, (loc_iff q M Y hw ρ).2 h1, h2⟩, fun ρ ρ' a b => h3 ρ ρ' ((loc_iff q M Y hw ρ).1 a) ((loc_iff q M Y hw ρ').1 b)⟩
theorem unitz (hM : IsSmoothAdmissibleUnitarisable M) (hw : cP w ≠ w) (h : IsSplitLocalComponent q M Y w ρ) : IsUnitarizableSmooth ρ.π := by
  obtain ⟨-, i, j, j0, -, jh⟩ := (loc_iff q M Y hw ρ).1 h
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  have inj := LocalHarmonicAnalysis.inj_of i.2 j0 (ρ := fun g => M.π (jj q hw g)) jh
  refine ⟨(ip.comp j).compl₂ j, fun x hx => i1 (j x) fun e => hx (inj (e.trans (map_zero j).symm)), fun x y => i2 _ _,
    fun g x y => ?_⟩
  show ip (j _) (j _) = ip (j x) (j y)
  rw [jh, jh, i3]
theorem loc_iso (h : IsSplitLocalComponent q M Y w ρ) (g' : ρ'.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : IsSplitLocalComponent q M Y w ρ' := by
  obtain ⟨-, j, j0, jY, jh⟩ := h
  obtain ⟨e, he⟩ := e
  refine ⟨g', j ∘ₗ e.symm.toLinearMap, fun z => j0 (LinearMap.ext fun y => by simpa using LinearMap.congr_fun z (e y)),
    fun y => jY _, fun g hg y => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  simp [← he, jh g hg]
theorem loc_map (h : IsSplitLocalComponent q M Y w ρ) {p : Module.End ℂ M.Y} (a : Eqv M p) (hp : ∀ y, p y ∈ Y') (inj : ∀ y ∈ Y, p y = 0 → y = 0) :
    IsSplitLocalComponent q M Y' w ρ := by
  obtain ⟨g, j, j0, jY, jh⟩ := h
  exact ⟨g, p ∘ₗ j, fun z => j0 (LinearMap.ext fun y => inj _ (jY y) (LinearMap.congr_fun z y)), fun y => hp _,
    fun g hg y => by simp [jh g hg, a g]⟩
theorem cp_of_locW_of_admissible (W : UnitaryTraceComparison.Half E) (hS : SimpleTraceFormula.Soft E N) (hA : SoftAt A) (hM : IsSmoothAdmissibleUnitarisable M) (hY : IsIrreducibleSubrepresentation M Y) {σ : ∀ w : Pl E, Rp (GLv (Fin N) w)}
    (h : ∀ w ∈ W.W, IsSplitLocalComponent q M Y w (σ w) ∧ SymplecticTransfer.Admis (σ w).π) : (ad q W hS hA).IsCompatibleWithFactors (FiniteRankTraceDecomposition.sub M Y hY) fun i => σ i.1 where
  adm := LocA.sub_adm M Y hY hM
  irr := LocA.sub_irr M Y hY
  loc i := by
    obtain ⟨-, ir, j, j0, jY, jh⟩ := (loc_iff q M Y (W_ne W i.2) _).1 (h i.1 i.2).1
    exact ⟨(h i.1 i.2).2, ir, j.codRestrict Y jY, fun g u => Subtype.ext (jh g u), fun e => j0 (LinearMap.ext fun y =>
      congrArg Subtype.val (LinearMap.congr_fun e y))⟩
theorem sph_in (W : UnitaryTraceComparison.Half E) (hS : SimpleTraceFormula.Soft E N) (hA : SoftAt A) {S J} (hY : IsIrreducibleSubrepresentation M Y)
    (h : AutomorphicRepresentationsGL.Fixes (FiniteRankTraceDecomposition.sub M Y hY) ((ad q W hS hA).U S J)) : IsSphericalAtInertPlaces q M Y := by
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨y.1, y.2, fun e => y0 (Subtype.ext e), fun g hg => congrArg Subtype.val (hy g ?_)⟩
  have k : ∀ i : W.W, (ad q W hS hA).P i g = 1 := fun i => (if_neg (W_ne W i.2)).mp (hg i.1)
  exact (ad q W hS hA).mem_U.2 ⟨(ad q W hS hA).mem_D.2 ⟨(mem_CC q).2 fun w hw => (if_pos hw).mp (hg w),
    fun i _ => by rw [k]; exact one_mem _⟩, fun i _ => by rw [k]; exact one_mem _⟩
theorem fin_W (W : UnitaryTraceComparison.Half E) {p : Pl E → Prop} (h : ∀ᶠ w in cofinite, p w) : ∃ S : Finset W.W, ∀ i ∉ S, p i.1 :=
  ⟨((Filter.eventually_cofinite.1 h).preimage Subtype.val_injective.injOn).toFinset, fun i hi => by simpa using hi⟩
end UnitaryTraceFormula.FiniteRankTraceDecomposition
namespace UnitaryTraceFormula
open FiniteRankTraceDecomposition
set_option maxHeartbeats 400000 in
theorem gPK : UnitarySpectralExpansion := by
  intro h0 hH hL E _ _ N 𝔅 _ _ _ _ _ A q hN M hM W
  have hO := h0.2.2.1
  have hS := h0.2.2.2.1 E N
  have hA : SoftAt A := h0.2.2.2.2.1 E 𝔅 N A hN
  have hL := fun w => hL hO hH E N w hN
  obtain ⟨s, p, d⟩ := ex_dec (ss Sf.locallyProfinite_finAdelicUnitary hM)
  have : ∀ (i : s) (w : Pl E), ∃ ρ : Rp (GLv (Fin N) w), w ∈ W.W → IsSplitLocalComponent q M i.1 w ρ ∧ SymplecticTransfer.Admis ρ.π := fun i w => by
    by_cases h : w ∈ W.W
    · exact (uq q hS hM (d.irr i) (W_ne W h)).1.imp fun _ a _ => a
    · exact ⟨⟨ℂ, Representation.trivial ℂ _ ℂ⟩, fun e => (h e).elim⟩
  choose σ hσ using this
  have gd : ∀ i, ∀ w ∈ W.W, (σ i w).Good := fun i w hw => (hσ i w hw).1.1
  let a := ad q W hS hA
  have cp := fun i : s => cp_of_locW_of_admissible q W hS hA hM (d.irr i) (hσ i)
  have h1 : ∀ i : W.W, (nu i.1 N).real (a.K i) = 1 := fun i => by
    show (nu i.1 N (Kw i.1 N)).toReal = 1
    rw [(nu_spec _).2]; rfl
  have t1 : ∀ i, ∀ w ∈ W.W, (σ i w).Sph → trK (σ i w) (one w N) = 1 := fun i w hw h =>
    ((hL w _ (gd i w hw)).2.2.2.2.2.2.2 h).2.2.1
  have : ∀ i : {i : s // IsSphericalAtInertPlaces q M i.1}, ∃ (S₀ : Finset W.W) (J : ∀ i : W.W, Subgroup (GLv (Fin N) i.1)) (n : ℕ),
      AutomorphicRepresentationsGL.Fixes (FiniteRankTraceDecomposition.sub M i.1.1 (d.irr i.1)) (a.U S₀ J) ∧ (∀ k ∉ S₀, (σ i.1 k.1).Sph) ∧ 0 < n ∧ ∀ S, S₀ ⊆ S →
      ∀ (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) [IsTwoSidedHaarMeasure μ] (f : ∀ k : W.W, GLv (Fin N) k.1 → ℂ), (∀ k, IsLocallyConstantCompactSupport₂ (f k)) →
        trR μ (FiniteRankTraceDecomposition.sub M i.1.1 (d.irr i.1)) (a.F S f) = μ.real (a.D ∅) * n * ∏ k ∈ S, trK (σ i.1 k.1) (f k) := fun i => by
    obtain ⟨y, yY, y0, hy⟩ := i.2
    obtain ⟨S, J, hJ, h⟩ := near q W hS hA hM.1 hy
    have f : AutomorphicRepresentationsGL.Fixes (FiniteRankTraceDecomposition.sub M i.1.1 (d.irr i.1)) (a.U S J) :=
      ⟨⟨y, yY⟩, fun e => y0 (congrArg Subtype.val e), fun k hk => Subtype.ext (h k hk)⟩
    have hs : ∀ k : W.W, AutomorphicRepresentationsGL.Fixes (σ i.1 k.1) (Kw k.1 N) → trR (nu k.1 N) (σ i.1 k.1) (doubleCosetIndicator₄ (Kw k.1 N) 1) = 1 := fun k hk => by
      rw [doubleCoset_maximalCompact]; exact t1 _ _ k.2 hk
    obtain ⟨b, n, c⟩ := LocalFactorData.IsCompatibleWithFactors.sph (a := a) (σ := fun k => σ i.1 k.1) (fun k : W.W => nu k.1 N) (cp i.1) h1 hs hJ f
    exact ⟨S, J, n, f, b, c⟩
  choose S₀ J₀ c F₀ sp pos tr using this
  refine ⟨{i : s // IsSphericalAtInertPlaces q M i.1}, c, fun i => i.1.1, fun i => σ i.1, pos, fun i => ⟨d.irr _, i.2, fun w hw =>
    ⟨(hσ _ w hw).1, (hσ _ w hw).2, unitz q hM (W_ne W hw) (hσ _ w hw).1⟩⟩, fun Y hY ⟨y, yY, y0, hy⟩ => ?_,
    fun Y hY w hw => ⟨(uq q hS hM hY hw).1.imp fun _ h => h.1, (uq q hS hM hY hw).2⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨t, -, e⟩ := d.sum y
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.symm ▸ y0 : ∑ i ∈ t, p i y ≠ 0)
    have inj := irr_inj hY (d.eqv i) fun e => hi ((Submodule.eq_bot_iff _).1 e _ ⟨y, yY, rfl⟩)
    refine ⟨⟨i, p i y, d.mem i y, hi, fun g hg => by rw [← d.eqv i, hy g hg]⟩, fun w hw => ?_⟩
    obtain ⟨ρ, h, -⟩ := (uq q hS hM hY (W_ne W hw)).1
    have h2 : IsSplitLocalComponent q M i.1 w ρ := loc_map q h (d.eqv i) (d.mem i) inj
    have h3 : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (σ i w) := (uq q hS hM (d.irr i) (W_ne W hw)).2 ρ (σ i w) h2 (hσ i w hw).1
    exact loc_iso (ρ' := σ i w) q h (gd i w hw) h3
  · exact fun i w hw f f' z hf hf' => (hL w _ (gd i.1 w hw)).2.1 f f' z hf.1 hf'.1
  · intro i w hw _ hs f hf hb
    by_contra e
    have k := (hO E w N).2.2.2.2.1
    have := (hL w _ (gd i.1 w hw)).2.2.2.1 0 f hf.1 (k ▸ hb) e
    rw [k] at this
    have h : (σ i.1 w).Sph := this
    simp [auxiliaryDatum, h] at hs
  · intro i w hw _ α hs
    by_cases h : (σ i.1 w).Sph
    · obtain rfl : AutomorphicTensorProduct.sat (σ i.1 w) = α := by simpa [auxiliaryDatum, h] using hs
      have := (hL w _ (gd i.1 w hw)).2.2.2.2.2.2.2 h
      exact ⟨this.1, this.2.1, this.2.2.1, fun f hf hb => this.2.2.2.1 f hf.1 hb⟩
    · simp [auxiliaryDatum, h] at hs
  · intro i
    refine Filter.eventually_cofinite.2 (((S₀ i).image Subtype.val).finite_toSet.subset fun w hw => ?_)
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hw
    by_contra n
    have := sp i ⟨w, hw.1⟩ fun e => n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, e, rfl⟩))
    exact hw.2 (by simp [auxiliaryDatum, this])
  · intro m hm
    obtain ⟨S, hS'⟩ := fin_W W hm
    have := finiteDimensional_fx_of_admissible hM.2.1 (a.U_op S (J := fun k => PrincipalCongruenceSubgroup₆ k.1 N (m k.1)) fun k => ((hO E k.1 N).2.2.2.2.2.1 _).1)
    refine ((d.fin (UnitaryBaseChange.fx M (a.U S fun k => PrincipalCongruenceSubgroup₆ k.1 N (m k.1)))).preimage Subtype.val_injective.injOn).subset fun i hi => ?_
    obtain ⟨y, y0, hy⟩ := LocalFactorData.IsCompatibleWithFactors.fix (a := a) (σ := fun k => σ i.1 k.1) (fun k : W.W => nu k.1 N) (cp i.1) (S := S) (J := fun k => PrincipalCongruenceSubgroup₆ k.1 N (m k.1)) (F₀ i) (fun k => by
      obtain ⟨f, f1, f2, f3⟩ := hi.2 k.1 k.2
      exact (hL _ _ (gd i.1 _ k.2)).2.2.2.1 _ f f1.1 f2 f3) fun k hk => by rw [hS' k hk]; exact (hO E k.1 N).2.2.2.2.1
    refine ⟨y.1, mem_fx_iff₂.2 fun k hk => congrArg Subtype.val (hy k hk), ?_⟩
    rw [d.self _ _ y.2]
    exact fun e => y0 (Subtype.ext e)
  · intro μ m1 m2 τ
    have := Sf.unimodular_haar_finAdelicUnitary μ m1 m2
    obtain ⟨S, hS'⟩ := fin_W W τ.ae
    have lc : ∀ k : W.W, IsLocallyConstantCompactSupport₂ (τ.f k.1) := fun k => (τ.cj _).1
    have l := a.prodFun_locConstCompact S lc
    refine ⟨productTestFunction_comp_frame_eq q W hS hA τ S hS' ▸ l, ?_⟩
    have key : ∀ i : {i : s // IsSphericalAtInertPlaces q M i.1}, trR μ (FiniteRankTraceDecomposition.sub M i.1.1 (d.irr i.1)) (a.F S fun k => τ.f k.1) =
        μ.real {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 | q.e g.1 ∈ EverywhereIntegralSet E N} * (c i * ∏ᶠ w ∈ W.W, trK (σ i.1 w) (τ.f w)) := fun i => by
      rw [← a.F_mono (Finset.subset_union_left (s₂ := S₀ i)) fun k hk => (hS' k hk).trans (doubleCoset_maximalCompact _).symm,
        tr i _ Finset.subset_union_right μ _ lc, D0, mul_assoc, ← finprod_set_coe_eq_finprod_mem,
        finprod_eq_prod_of_mulSupport_subset (s := S ∪ S₀ i) _ fun k hk => by_contra fun e => hk (by
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at e
          show trK _ _ = 1
          rw [hS' k e.1]; exact t1 _ _ k.2 (sp i k e.2))]
    obtain ⟨J, hJ⟩ := a.lev lc
    have z : ∀ i : s, ¬ IsSphericalAtInertPlaces q M i.1 → trR μ (FiniteRankTraceDecomposition.sub M i.1 (d.irr i)) (a.F S fun k => τ.f k.1) = 0 := fun i hi => by
      rw [trR, show opR μ (FiniteRankTraceDecomposition.sub M i.1 (d.irr i)) (a.F S fun k => τ.f k.1) = 0 from LinearMap.ext fun y => by_contra fun e =>
        hi (sph_in q W hS hA (d.irr i) ⟨_, e, fun k hk =>
          (op_fix (cp i).adm.1 l (a.F_bi S fun k _ => (hJ k).2.2.2) hk y).1⟩), finiteRankTrace_zero]
    rw [productTestFunction_comp_frame_eq q W hS hA τ S hS', (d.tr Sf.locallyProfinite_finAdelicUnitary hM μ l).2, SpectralExpansionFamily.val, mul_finsum]
    refine Eq.trans ?_ (finsum_congr key)
    refine Eq.trans ?_ (finsum_subtype_eq_finsum_cond (f := fun i : s => trR μ (FiniteRankTraceDecomposition.sub M i.1 (d.irr i))
      (a.F S fun k => τ.f k.1)) fun i => IsSphericalAtInertPlaces q M i.1).symm
    refine finsum_congr fun i => ?_
    by_cases h : IsSphericalAtInertPlaces q M i.1
    · simp [h]
    · simp [h, z i h]
end UnitaryTraceFormula
end
end
