import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SmoothRestriction
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L}
theorem localComponent_baseChange₂ {v : Pl F} {u : Pl L} {f : Fv F v →+* Fv L u} (hf : Ex (algebraMap F L) f)
    (h : PlaceLiesOverAlong₂ (algebraMap F L) v u) (d : FiniteAdelicGL2 F) : SimpleTraceFormula.cp u (bc F L d) = GeneralLinearGroup.map f (SimpleTraceFormula.cp v d) :=
  Units.ext (Matrix.ext fun i j => Ph_apply_place hf h (d.val i j))
theorem localComponent_scalar {K : Type} [Field K] [NumberField K] (u : Pl K) (z : (FiniteAdeles₄ K)ˣ) :
    SimpleTraceFormula.cp u (sc z) = sc (Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom z) := Units.ext (Matrix.ext fun i j => by
  show AutomorphicRepresentationsGL.ev u ((sc z).val i j) = (sc _).val i j
  rw [sc_apply, sc_apply]
  split_ifs <;> simp)
theorem localComponent_localEmbedding (v : Pl F) (a : GLv (Fin 2) v) : SimpleTraceFormula.cp v (localToFiniteAdelicGL2 v a) = a := AutomorphicRepresentationsGL.Loc.cp_jF_snd v a
theorem localComponent_localEmbedding_of_ne₂ {v u : Pl F} (h : u ≠ v) (a : GLv (Fin 2) v) : SimpleTraceFormula.cp u (localToFiniteAdelicGL2 v a) = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h a
theorem det_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : GL (Fin 2) A) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f g) = Units.map f.toMonoidHom (GeneralLinearGroup.det g) :=
  Units.ext (RingHom.map_det f g.val).symm
theorem eval_localIdele_of_ne₃ {K : Type} [Field K] [NumberField K] {w u : Pl K} (h : u ≠ w) (z : (Fv K w)ˣ) :
    Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 = 1 := Units.ext (localIdele_apply_of_ne h z)
def aS {v : Pl F} {w : Pl L} (e : Fv F v ≃+* Fv L w) (h : GLv (Fin 2) w) : GLv (Fin 2) v :=
  GeneralLinearGroup.map e.symm.toRingHom h
def splitPlaceScalarPart (C : AdConj L) {w : Pl L} (h : GLv (Fin 2) w) : (FiniteAdeles₄ L)ˣ := (C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (GeneralLinearGroup.det h)).2)⁻¹
variable [IsTotallyReal F]
theorem extends_algebraMap_localConj_comp {v : Pl F} {w : Pl L} {f : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f) :
    Ex (algebraMap F L) ((cw C (rfl : conjPlace L w = _)).comp f) := by
  have e2 : Ex (starRingEnd L) (cw C (rfl : conjPlace L w = _)) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
  have e3 := e2.comp hf
  rwa [show (starRingEnd L).comp (algebraMap F L) = algebraMap F L from RingHom.ext QuaternionJacquetLanglands.AdelicConjugation₂.star_alg] at e3
theorem spl_key (hd : Module.finrank F L = 2) {v : Pl F} {w : Pl L} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    (hw : conjPlace L w ≠ w) {f : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f) (s : (Fv F v)ˣ) :
    bcI F L (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v s).2 = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.map f.toMonoidHom s)).2 * C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.map f.toMonoidHom s)).2 := by
  rw [adConj_unit_jI rfl]
  refine Units.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_)
  rw [Units.val_mul, ad_mul]
  by_cases h1 : u = w
  · subst h1
    rw [ideleBaseChange_localIdele_apply_of_over hf hv, localIdele_apply_self, localIdele_apply_of_ne (Ne.symm hw), mul_one]; rfl
  by_cases h2 : u = conjPlace L w
  · subst h2
    rw [ideleBaseChange_localIdele_apply_of_over (extends_algebraMap_localConj_comp (C := C) hf) (QuaternionJacquetLanglands.AdelicConjugation₂.liesOver_conjPlace hv), localIdele_apply_of_ne h1, localIdele_apply_self, one_mul]; rfl
  have h3 : und (algebraMap F L) u ≠ v := fun e3 => by
    rcases place_over_eq_or_eq_conj hd hv (e3 ▸ liesOver_placeBelow₂ _ u) with h4 | h4
    · exact h1 h4
    · exact h2 h4
  rw [ideleBaseChange_localIdele_apply_of_not_over h3, localIdele_apply_of_ne h1, localIdele_apply_of_ne h2, mul_one]
theorem spl_mem (hmem : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * sc z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1) (hd : Module.finrank F L = 2) {v : Pl F} {w : Pl L}
    (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) (hw : conjPlace L w ≠ w) (e : Fv F v ≃+* Fv L w) (he : Ex (algebraMap F L) e.toRingHom)
    (h : GLv (Fin 2) w) : bc F L (localToFiniteAdelicGL2 v (aS e h)) * sc (splitPlaceScalarPart C h) ∈ U2 C := by
  have hs : Units.map e.toRingHom.toMonoidHom (GeneralLinearGroup.det (aS e h)) = GeneralLinearGroup.det h := by
    rw [aS, det_map]; exact Units.ext (e.apply_symm_apply _)
  rw [hmem, QuaternionJacquetLanglands.OneDimensionalForms.det_localEmbeddingGL2, spl_key hd hv hw he, hs, splitPlaceScalarPart, map_inv, adConj_unit_involutive, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
theorem unitaryComponent_splitElement (hd : Module.finrank F L = 2) {v : Pl F} {w : Pl L}
    (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) (hw : conjPlace L w ≠ w) (e : Fv F v ≃+* Fv L w) (he : Ex (algebraMap F L) e.toRingHom)
    (h : GLv (Fin 2) w) (hg : bc F L (localToFiniteAdelicGL2 v (aS e h)) * sc (splitPlaceScalarPart C h) ∈ U2 C) :
    pw C w ⟨_, hg⟩ = h ∧ ∀ u, u ≠ w → u ≠ conjPlace L w → pw C u ⟨_, hg⟩ = 1 := by
  have hz : ∀ u, u ≠ conjPlace L w → Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (splitPlaceScalarPart C h) = 1 := fun u hu => by
    rw [splitPlaceScalarPart, map_inv, adConj_unit_jI rfl, eval_localIdele_of_ne₃ hu, inv_one]
  constructor
  · show SimpleTraceFormula.cp w (bc F L (localToFiniteAdelicGL2 v (aS e h)) * sc (splitPlaceScalarPart C h)) = h
    rw [map_mul, localComponent_baseChange₂ he hv, localComponent_localEmbedding, localComponent_scalar, hz w (Ne.symm hw), map_one, mul_one, aS]
    exact Units.ext (Matrix.ext fun i j => e.apply_symm_apply _)
  · intro u h1 h2
    show SimpleTraceFormula.cp u (bc F L (localToFiniteAdelicGL2 v (aS e h)) * sc (splitPlaceScalarPart C h)) = 1
    have h3 : und (algebraMap F L) u ≠ v := fun e3 => by
      rcases place_over_eq_or_eq_conj hd hv (e3 ▸ liesOver_placeBelow₂ _ u) with h4 | h4
      · exact h1 h4
      · exact h2 h4
    rw [map_mul, localComponent_baseChange₂ (ex_algebraMap_fu u) (liesOver_placeBelow₂ _ u), localComponent_localEmbedding_of_ne₂ h3, map_one, localComponent_scalar, hz u h2, map_one, mul_one]
theorem mem_localUnitarySubgroup_of_components_eq_one {w : Pl L} {g : U2 C} (h : ∀ u, u ≠ w → u ≠ conjPlace L w → pw C u g = 1) : g ∈ LocalUnitarySubgroup C w :=
  Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => (pw C u).mem_ker.2 (h u hu.1 hu.2)
end QuaternionJacquetLanglands.UnitaryRestriction
