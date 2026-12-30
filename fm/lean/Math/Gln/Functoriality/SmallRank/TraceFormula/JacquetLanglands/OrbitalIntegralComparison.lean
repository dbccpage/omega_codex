import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.RegularElements
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.CentralDivisionAlgebra
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ConjugacyFiniteness
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section loc
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {w : Pl E} {D : Type} [Ring D] [Algebra (Fv E w) D]
  [FiniteDimensional (Fv E w) D] [TopologicalSpace D] [IsModuleTopology (Fv E w) D]
theorem minpoly_eq {A : Type} [Ring A] [Nontrivial A] [Algebra (Fv E w) A] [FiniteDimensional (Fv E w) A] (x : A)
    {Q : (Fv E w)[X]} (hQ : Irreducible Q) (hm : Q.Monic) (h : aeval x Q = 0) : minpoly (Fv E w) x = Q :=
  (minpoly.eq_of_irreducible_of_monic hQ h hm).symm
theorem aeval_iff {A A' : Type} [Ring A] [Algebra (Fv E w) A] [Ring A'] [Algebra (Fv E w) A'] (x : A) (y : A')
    (h : minpoly (Fv E w) x = minpoly (Fv E w) y) (p : (Fv E w)[X]) : aeval x p = 0 ↔ aeval y p = 0 := by
  rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, h]
theorem ex_j (hn : 0 < n) (g : GLv (Fin n) w) (g' : Dˣ) [Nontrivial D] (hg : Irreducible g.val.charpoly)
    (hg' : aeval g'.val g.val.charpoly = 0) : ∃ j : ElementCentralizer g →* Dˣ, Topology.IsClosedEmbedding j ∧
      (∀ t (p : (Fv E w)[X]), aeval g.val p = t.1.val → (j t).val = aeval g'.val p) ∧ (∀ t, j t * g' = g' * j t) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing (Fv E w) D
  have : ContinuousSMul (Fv E w) D := IsModuleTopology.toContinuousSMul (Fv E w) D
  have : T2Space D := T2Space.of_injective_continuous (Module.finBasis (Fv E w) D).equivFun.injective
    (IsModuleTopology.continuous_of_linearMap _)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmo := Matrix.charpoly_monic g.val
  have e1 := minpoly_eq g.val hg hmo (Matrix.aeval_self_charpoly _)
  have e2 := minpoly_eq g'.val hg hmo hg'
  have h : ∀ p : (Fv E w)[X], aeval g.val p = 0 ↔ aeval g'.val p = 0 :=
    aeval_iff _ _ (e1.trans e2.symm)
  have hm : ∀ a : GLv (Fin n) w, a ∈ ElementCentralizer g ↔ a.val ∈ (aeval (R := Fv E w) g.val).range := fun a => by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← SimpleTraceFormula.EllipticCentraliserCocompact.mem_adj hn hg.separable a,
      Subgroup.mem_centralizer_singleton_iff]
  exact ⟨jt h hm, isClosedEmbedding_jt h hm, fun t p hp => jt_val_eq_aeval h hm t p hp, jt_mul_comm h hm⟩
end loc
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section loc
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {w : Pl E} {D : Type} [Ring D] [Algebra (Fv E w) D]
  [FiniteDimensional (Fv E w) D] [TopologicalSpace D] [IsModuleTopology (Fv E w) D]
theorem continuous_and_bounded_of_lcc {G : Type} [TopologicalSpace G] {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : Continuous f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C := by
  have hc := hf.1.continuous
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hf.2
  exact ⟨hc, C, hC⟩
set_option maxHeartbeats 400000 in
theorem local_orbital_integral_comparison (hQM : QuotientIntegralExistence) (hdiv : DivisionAlgebraUnitsProperties) (hprp : ConjugationProperFinitePlace) (hn : 0 < n) [LG (GLv (Fin n) w)]
    (m : Measure (GLv (Fin n) w)) [IsTwoSidedHaarMeasure m] [MeasurableSpace Dˣ] [LG Dˣ] (m' : Measure Dˣ) [IsTwoSidedHaarMeasure m']
    (hD : ∀ x : D, x ≠ 0 → IsUnit x) (hc : Algebra.IsCentral (Fv E w) D) (hr : Module.finrank (Fv E w) D = n ^ 2)
    (g : GLv (Fin n) w) (g' : Dˣ) (hg : Irreducible g.val.charpoly) (hg' : aeval g'.val g.val.charpoly = 0)
    (j : ElementCentralizer g →* Dˣ) (hj : Topology.IsClosedEmbedding j)
    (hjv : ∀ t (p : (Fv E w)[X]), aeval g.val p = t.1.val → (j t).val = aeval g'.val p)
    (hjc : ∀ t, j t * g' = g' * j t) [LG (ElementCentralizer g)] (ν : Measure (ElementCentralizer g)) [IsTwoSidedHaarMeasure ν]
    (f : GLv (Fin n) w → ℂ) (f' : Dˣ → ℂ) (hf : IsLocallyConstantCompactSupport₂ f) (hf' : IsLocallyConstantCompactSupport₂ f') (hM : AreMatchingFunctions m m' f f') :
    Integrable (fun x => f (x⁻¹ * g * x)) (qm (ElementCentralizer g).subtype ν m) ∧
    Integrable (fun x => f' (x⁻¹ * g' * x)) (qm j ν m') ∧
    TwistedOrbitalIntegral₂ (ElementCentralizer g).subtype ν m id g f = TwistedOrbitalIntegral₂ j ν m' id g' f' := by
  have : Nontrivial D := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Module.finrank_zero_of_subsingleton] at hr
    exact absurd hr.symm (pow_ne_zero 2 hn.ne')
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨-, -, -, -, -, hWc, hWo, hWu, -, -, -, -, hMi, -⟩ := hdiv E w n D hn hD hc hr
  obtain ⟨-, -, -, -, hWG, hWGu⟩ := hprp E w n hn
  let ϖ := SymplecticTransfer.unif w
  let l : ElementCentralizer g := ⟨GeneralLinearGroup.scalar _ ϖ, Subgroup.mem_centralizer_singleton_iff.2 (Units.ext (by
    rw [Units.val_mul, Units.val_mul]
    exact (scalar_commute (ϖ : Fv E w) (fun _ => Commute.all _ _) g.val)))⟩
  have hl : j l = Units.map (algebraMap (Fv E w) D).toMonoidHom ϖ := Units.ext (by
    rw [hjv l (C (ϖ : Fv E w)) (by simp [l, GeneralLinearGroup.scalar, Matrix.algebraMap_eq_diagonal])]
    simp)
  have e1 := minpoly_eq g.val hg (Matrix.charpoly_monic _) (Matrix.aeval_self_charpoly _)
  have e2 := minpoly_eq g'.val hg (Matrix.charpoly_monic _) hg'
  have hmt : Match g g' := (hMi g g').2 ⟨by
    show (minpoly _ _).natDegree = n
    rw [e2, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin], e2.symm⟩
  obtain ⟨fc, -⟩ := continuous_and_bounded_of_lcc hf
  obtain ⟨fc', C', hC'⟩ := continuous_and_bounded_of_lcc hf'
  have k1 : Continuous fun x : GLv (Fin n) w => f (x⁻¹ * g * x) :=
    fc.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have k2 : Continuous fun x : Dˣ => f' (x⁻¹ * g' * x) :=
    fc'.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have ci : ∀ t : ElementCentralizer g, ((ElementCentralizer g).subtype t)⁻¹ * g * (ElementCentralizer g).subtype t = g := fun t => by
    have := Subgroup.mem_centralizer_singleton_iff.1 t.2
    simp only [Subgroup.coe_subtype]; rw [mul_assoc, ← this, ← mul_assoc, inv_mul_cancel, one_mul]
  have cj : ∀ t, (j t)⁻¹ * g' * j t = g' := fun t => by rw [mul_assoc, ← hjc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hi : Topology.IsClosedEmbedding (ElementCentralizer g).subtype :=
    ⟨Topology.IsEmbedding.subtypeVal, by
      rw [Subgroup.coe_subtype, Subtype.range_coe_subtype]
      have : {x | x ∈ ElementCentralizer g} = {k : GLv (Fin n) w | k * g = g * k} := Set.ext fun k => Subgroup.mem_centralizer_singleton_iff
      rw [this]; exact isClosed_eq (continuous_mul_right g) (continuous_mul_left g)⟩
  have iF : Integrable (fun x => f (x⁻¹ * g * x)) (qm (ElementCentralizer g).subtype ν m) :=
    GeometricComparison.int_tw hQM ν m _ hi (MonoidHom.id _) continuous_id g f fc hf.2 ci (SimpleTraceFormula.SupercuspidalOrbitalVanishing.isTwistedConjProperMod_of_separable_local hn hg.separable)
  have iF' : Integrable (fun x => f' (x⁻¹ * g' * x)) (qm j ν m') :=
    int_cpt hQM m' ν j hj l _ hWc (fun x => by obtain ⟨k, hk, -⟩ := hWu x; exact ⟨k, by rw [hl]; exact hk⟩) _
      k2.measurable (GeometricComparison.inv_tw j (MonoidHom.id _) g' f' cj) ⟨C', fun x => hC' _⟩
  refine ⟨iF, iF', ?_⟩
  have := quotient_integral_eq_of_setIntegral_eq hQM m m' ν (ElementCentralizer g).subtype hi j hj l (GLUniformizerDomain w n) hWG.isClosed.measurableSet
    (fun x => hWGu x) (UniformizerFundamentalDomain w D) hWo.measurableSet (fun x => by rw [hl]; exact hWu x) _
    k1.measurable (GeometricComparison.inv_tw _ (MonoidHom.id _) g f ci) iF _
    k2.measurable (GeometricComparison.inv_tw j (MonoidHom.id _) g' f' cj) iF'
    ((hj.isCompact_preimage hWc).measure_lt_top) (hM.2 g g' hmt)
  simpa only [TwistedOrbitalIntegral₂, id] using this
end loc
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem isTwistedConjProperMod_mul_central {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [Group H] [MeasurableSpace H] [TopologicalSpace H] [IsTopologicalGroup H] {i : T →* H} {g c : H}
    (hc : ∀ x, c * x = x * c) (h : IsTwistedConjProperMod i id g) : IsTwistedConjProperMod i id (g * c) := by
  intro Q hQ
  refine GeometricComparison.cptMod_mono ?_ (h (Q.image (· * c⁻¹)) (hQ.image (continuous_mul_const _)))
  intro x (hx : (id x)⁻¹ * (g * c) * x ∈ Q)
  refine ⟨(id x)⁻¹ * (g * c) * x, hx, ?_⟩
  have e1 : x⁻¹ * (g * c) * x = x⁻¹ * g * x * c := by
    rw [← mul_assoc x⁻¹ g c, mul_assoc (x⁻¹ * g) c x, hc x, ← mul_assoc]
  simp only [id, e1, mul_inv_cancel_right]
theorem cen_map {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {a : G} (ha : ∀ x, a * x = x * a) (x : G') :
    e a * x = x * e a := by
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [← map_mul, ← map_mul, ha]
theorem cen_fst {A ι : Type} {Bf : ι → Type} [Group A] [∀ u, Group (Bf u)] {z : A × ∀ u, Bf u}
    (hz : ∀ x, z * x = x * z) (x : A) : z.1 * x = x * z.1 :=
  congrArg Prod.fst (hz (x, 1))
section
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Pl E)}
theorem splitting_rational_local {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1} (hse : IsSplA S e)
    (x : GL (Fin n) E) (w : S) : (e (rationalToAdelicGL₄ E _ x)).2 w = cp w.1 (rationalToAdelicGL₄ E _ x).2 := (hse _).2.2 w
theorem splitting_rational_archimedean {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1} (hse : IsSplA S e)
    (x : GL (Fin n) E) : (e (rationalToAdelicGL₄ E _ x)).1.1 = (rationalToAdelicGL₄ E _ x).1 := (hse _).1
theorem splitting_rational_away {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1} (hse : IsSplA S e)
    (x : GL (Fin n) E) (w : Pl E) (hw : w ∉ S) : cp w (e (rationalToAdelicGL₄ E _ x)).1.2.1 = cp w (rationalToAdelicGL₄ E _ x).2 :=
  (hse _).2.1 w hw
theorem centralScalar_log_two_comm (x : GA E (Fin n)) : scA (aI (Real.log 2)) * x = x * scA (aI (Real.log 2)) :=
  AutomorphicRepresentationsGL.adelicScalar_comm _ _
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Pl E)}
  {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1}
theorem separable_charpoly_map {K L : Type} [Field K] [Field L] (f : K →+* L) (γ : GL (Fin n) K) (h : γ.val.charpoly.Separable) :
    (GeneralLinearGroup.map f γ).val.charpoly.Separable := by
  rw [show (GeneralLinearGroup.map f γ).val = γ.val.map f from rfl, Matrix.charpoly_map]; exact h.map
theorem eval0 (γ : GL (Fin n) E) : γ.val.charpoly.eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  intro h
  have := Matrix.det_eq_sign_charpoly_coeff γ.val
  rw [h, mul_zero] at this
  exact (Units.isUnit γ).map (Matrix.detMonoidHom) |>.ne_zero this
theorem g1_data (hap : AdelicToriProperties) (hn : 0 < n) (hse : IsSplA S e) (γ : GL (Fin n) E) (hP : γ.val.charpoly.Separable) :
    IsTwistedConjProperMod (ElementCentralizer (e (rationalToAdelicGL₄ E _ γ)).1).subtype id (e (rationalToAdelicGL₄ E _ γ)).1 ∧
    ∀ a ∈ ElementCentralizer (e (rationalToAdelicGL₄ E _ γ)).1, ∀ b ∈ ElementCentralizer (e (rationalToAdelicGL₄ E _ γ)).1, a * b = b * a := by
  obtain ⟨h1, h2, -, -⟩ := hap E n hn
  have c1 := h1 S γ.val.charpoly (e (rationalToAdelicGL₄ E _ γ)).1.2 hP (eval0 γ) (fun w hw => by
    rw [splitting_rational_away hse γ w hw]; exact ConjugacyClassInvariants.charpoly_component_rationalPoint w γ)
  have c2 := h2 (e (rationalToAdelicGL₄ E _ γ)).1.1 (fun w => by rw [splitting_rational_archimedean hse]; exact separable_charpoly_map _ γ hP)
    (fun w => by rw [splitting_rational_archimedean hse]; exact separable_charpoly_map _ γ hP)
  exact ⟨ProperConjugation.prp_centralizer_prod c2.1 c1.1, ProperConjugation.comm_prod c2.2.1 c1.2.2.1⟩
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem isClosed_elementCentralizer₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (g : G) :
    IsClosed ((ElementCentralizer g : Subgroup G) : Set G) := by
  have : ((ElementCentralizer g : Subgroup G) : Set G) = {k : G | k * g = g * k} :=
    Set.ext fun k => Subgroup.mem_centralizer_singleton_iff
  rw [this]; exact isClosed_eq (continuous_mul_const g) (continuous_const_mul g)
theorem locallyCompactGroup_elementCentralizer {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (g : G) : LG (ElementCentralizer g) :=
  LG.sub _ (isClosed_elementCentralizer₂ g)
theorem isTwoSidedHaarMeasure_haar_of_comm {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] {g : Subgroup X} [LG g]
    (hc : ∀ a ∈ g, ∀ b ∈ g, a * b = b * a) : IsTwoSidedHaarMeasure (Measure.haar : Measure g) :=
  IsTwoSidedHaarMeasure.of_comm' _ fun x y => Subtype.ext (hc x x.2 y y.2)
theorem elementCentralizer_conj_mul_central {G : Type} [Group G] {g c : G} (hc : ∀ x, c * x = x * c) (t : ElementCentralizer g) :
    (t : G)⁻¹ * (g * c) * t = g * c := by
  have ht := Subgroup.mem_centralizer_singleton_iff.1 t.2
  have h2 : (t : G) * (g * c) = g * c * t := by rw [← mul_assoc, ht, mul_assoc, (hc (t : G)).symm, ← mul_assoc]
  rw [mul_assoc, ← h2, ← mul_assoc, inv_mul_cancel, one_mul]
section
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Pl E)}
  {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1}
theorem e_del (hsc : ∀ w, (e (scA (aI (Real.log 2)))).2 w = 1) (γ₀ : GA E (Fin n)) (k : ℤ) :
    (e (γ₀ * scA (aI (Real.log 2)) ^ k)).1 = (e γ₀).1 * (e (scA (aI (Real.log 2)))).1 ^ k ∧
    (e (γ₀ * scA (aI (Real.log 2)) ^ k)).2 = (e γ₀).2 := by
  have h1 : (e (scA (aI (Real.log 2)))).2 = 1 := funext hsc
  rw [map_mul, map_zpow]
  exact ⟨by simp, by simp [h1]⟩
theorem cen_c (k : ℤ) (x : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) :
    (e (scA (aI (Real.log 2)))).1 ^ k * x = x * (e (scA (aI (Real.log 2)))).1 ^ k := by
  have h := cen_fst (cen_map e.toMulEquiv centralScalar_log_two_comm)
  exact (Commute.zpow_left (show Commute (e (scA (aI (Real.log 2)))).1 x from h x) k).eq
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Pl E)}
theorem cls_G0 (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hprp : ConjugationProperFinitePlace) (hs : Soft E n) (hap : AdelicToriProperties) (hn : 0 < n)
    (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1) (hse : IsSplA S e)
    (hsc : ∀ w, (e (scA (aI (Real.log 2)))).2 w = 1)
    (μ : Measure (GA E (Fin n))) [IsTwoSidedHaarMeasure μ] (m₀ : Measure (ArchimedeanGL₄ E n)) (m₁ : Measure (FiniteAdelicGLAwayFrom₂ n S)) [IsTwoSidedHaarMeasure m₀] [IsTwoSidedHaarMeasure m₁]
    (m : ∀ w : S, Measure (GLv (Fin n) w.1)) [∀ w, IsTwoSidedHaarMeasure (m w)] (he : μ.map e = (m₀.prod m₁).prod (Measure.pi m))
    (h : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (hh : Continuous h) (hhc : HasCompactSupport h) (f : ∀ w : S, GLv (Fin n) w.1 → ℂ)
    (hf : ∀ w, IsLocallyConstantCompactSupport₂ (f w) ∧ Van (m w) (f w)) (γ : GL (Fin n) E) (hP : Irreducible γ.val.charpoly) (w₁ : S)
    (hr : ¬ Irreducible (γ.val.charpoly.map (algebraMap E (Fv E w₁.1)))) (k : ℤ) :
    ∃ ν : Measure (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ)), IsTwoSidedHaarMeasure ν ∧
      Integrable (fun x => (fun g => h (e g).1 * ∏ w, f w ((e g).2 w))
        (x⁻¹ * (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k) * x)) (qm (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ)).subtype ν μ) ∧
      TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ)).subtype ν μ id (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k)
        (fun g => h (e g).1 * ∏ w, f w ((e g).2 w)) = 0 := by
  haveI := hs.lgA; haveI := hs.lgI; haveI := hs.lgS S
  haveI : ∀ w : S, LG (GLv (Fin n) w.1) := fun w => hs.hasCompactOpenSubgroupBasis_local w.1
  set γ₀ := rationalToAdelicGL₄ E (Fin n) γ
  set δ := γ₀ * scA (aI (Real.log 2)) ^ k
  have hsep : γ.val.charpoly.Separable := hP.separable
  obtain ⟨prp1, com1⟩ := g1_data hap hn hse γ hsep
  haveI := locallyCompactGroup_elementCentralizer γ₀; haveI := locallyCompactGroup_elementCentralizer (e γ₀).1
  haveI : ∀ u, LG (ElementCentralizer ((e γ₀).2 u)) := fun u => locallyCompactGroup_elementCentralizer _
  have sepu : ∀ u, ((e γ₀).2 u).val.charpoly.Separable := fun u => by
    rw [splitting_rational_local hse]; rw [ConjugacyClassInvariants.charpoly_component_rationalPoint]; exact hsep.map
  haveI : IsTwoSidedHaarMeasure (Measure.haar : Measure (ElementCentralizer (e γ₀).1)) := isTwoSidedHaarMeasure_haar_of_comm com1
  haveI : ∀ u, IsTwoSidedHaarMeasure (Measure.haar : Measure (ElementCentralizer ((e γ₀).2 u))) := fun u =>
    isTwoSidedHaarMeasure_haar_of_comm ((hprp E u.1 n hn).1 _ (sepu u)).2.1
  obtain ⟨hd1, hd2⟩ := e_del hsc γ₀ k
  have hc := cen_c (e := e) k
  have cA : ∀ t : ElementCentralizer (e γ₀).1, ((ElementCentralizer (e γ₀).1).subtype t)⁻¹ * (e δ).1 * (ElementCentralizer (e γ₀).1).subtype t = (e δ).1 :=
    fun t => by rw [hd1]; exact elementCentralizer_conj_mul_central hc t
  have cB : ∀ u (t : ElementCentralizer ((e γ₀).2 u)), ((ElementCentralizer ((e γ₀).2 u)).subtype t)⁻¹ * (e δ).2 u *
      (ElementCentralizer ((e γ₀).2 u)).subtype t = (e δ).2 u := fun u t => by
    rw [hd2]; simpa using elementCentralizer_conj_mul_central (c := (1 : GLv (Fin n) u.1)) (fun x => by simp) t
  have iA := GeometricComparison.int_tw hQM (Measure.haar : Measure (ElementCentralizer (e γ₀).1)) (m₀.prod m₁) _ (sub_emb _) (MonoidHom.id _)
    continuous_id _ h hh hhc cA (by rw [hd1]; exact isTwistedConjProperMod_mul_central hc prp1)
  have iB : ∀ u, Integrable (fun x => f u (x⁻¹ * (e δ).2 u * x))
      (qm (ElementCentralizer ((e γ₀).2 u)).subtype (Measure.haar : Measure (ElementCentralizer ((e γ₀).2 u))) (m u)) := fun u =>
    GeometricComparison.int_tw hQM _ (m u) _ (sub_emb _) (MonoidHom.id _) continuous_id _ (f u) (hf u).1.1.continuous (hf u).1.2
      (cB u) (by rw [hd2]; exact SimpleTraceFormula.SupercuspidalOrbitalVanishing.isTwistedConjProperMod_of_separable_local hn (sepu u))
  have G := fac hQT hQP μ (m₀.prod m₁) m (Measure.haar : Measure (ElementCentralizer (e γ₀).1))
    (fun u => (Measure.haar : Measure (ElementCentralizer ((e γ₀).2 u)))) e he (ElementCentralizer γ₀).subtype (sub_emb γ₀)
    (ElementCentralizer (e γ₀).1).subtype (sub_emb _) (fun u => (ElementCentralizer ((e γ₀).2 u)).subtype) (fun u => sub_emb _) (sT e γ₀)
    (fun t => rfl) δ h f hh.measurable (fun u => (hf u).1.1.continuous.measurable) cA cB iA iB
  refine ⟨_, isTwoSidedHaarMeasure_map _ _, G.1, ?_⟩
  rw [G.2]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w₁) ?_)
  rw [hd2]
  refine (hf w₁).2 _ (sepu w₁) (fun hE => hr ?_) _ inferInstance
  have := hE; unfold Ell at this; rwa [splitting_rational_local hse, ConjugacyClassInvariants.charpoly_component_rationalPoint] at this
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem mapMatrix_aeval {E K : Type} [Field E] [Field K] {n : ℕ} (f : E →+* K) (M : Matrix (Fin n) (Fin n) E) (p : E[X]) :
    f.mapMatrix (aeval M p) = aeval (f.mapMatrix M) (p.map f) := by
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext a i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  split_ifs <;> simp
theorem tens_aeval {E K B : Type} [Field E] [Field K] [Algebra E K] [Ring B] [Algebra E B] (b : B) (p : E[X]) :
    aeval ((1 : K) ⊗ₜ[E] b) (p.map (algebraMap E K)) = (1 : K) ⊗ₜ[E] aeval b p := by
  rw [aeval_map_algebraMap]
  have := aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := E) (A := K) (B := B)) b p
  simpa using this
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
theorem fr_val (fr : Fr A S) (x : Bˣ) (w : S) : ((fr.e (rationalUnits A x)).2 w).val = (1 : Fv E w.1) ⊗ₜ[E] x.val := by
  rw [fr.ram]; exact component_rational_divisionAlgebra A w.1 x
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
theorem exists_local_torus_embedding (hn : 0 < n) (hmt : ∀ w : Pl E, IsModuleTopology (Fv E w) (LocalAlgebraAt B w))
    (hcw : ∀ w : Pl E, Module.finrank (Fv E w) (LocalAlgebraAt B w) = n ^ 2) (fr : Fr A S)
    (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1) (hse : IsSplA S e)
    (γ : GL (Fin n) E) (b : Bˣ) (hb : minpoly E b.val = γ.val.charpoly)
    (hS : ∀ w : S, Irreducible (γ.val.charpoly.map (algebraMap E (Fv E w.1)))) (g' : ∀ w : S, (LocalAlgebraAt B w.1)ˣ)
    (hg' : ∀ w, (g' w).val = (1 : Fv E w.1) ⊗ₜ[E] b.val) (w : S) :
    ∃ j : ElementCentralizer ((e (rationalToAdelicGL₄ E _ γ)).2 w) →* (LocalAlgebraAt B w.1)ˣ, Topology.IsClosedEmbedding j ∧
      (∀ t (p : (Fv E w.1)[X]), aeval ((e (rationalToAdelicGL₄ E _ γ)).2 w).val p = t.1.val → (j t).val = aeval (g' w).val p) ∧
      (∀ t, j t * g' w = g' w * j t) := by
  haveI := hmt w.1
  have : Nontrivial (LocalAlgebraAt B w.1) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have := hcw w.1; rw [Module.finrank_zero_of_subsingleton] at this
    exact absurd this.symm (pow_ne_zero 2 hn.ne')
  have hcp : ((e (rationalToAdelicGL₄ E _ γ)).2 w).val.charpoly = γ.val.charpoly.map (algebraMap E (Fv E w.1)) := by
    rw [splitting_rational_local hse]; exact ConjugacyClassInvariants.charpoly_component_rationalPoint w.1 γ
  refine ex_j hn _ (g' w) (by rw [hcp]; exact hS w) ?_
  rw [hcp, hg', ← hb]; exact aeval_min b.val
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
set_option maxHeartbeats 800000 in
theorem orbital_integral_class_comparison (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hdiv : DivisionAlgebraUnitsProperties) (hprp : ConjugationProperFinitePlace) (hs : Soft E n) (hap : AdelicToriProperties) (hn : 0 < n)
    [LG (DivisionAlgebraAdelicUnits A)] (hlgw : ∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ) (hmt : ∀ w : Pl E, IsModuleTopology (Fv E w) (LocalAlgebraAt B w))
    (hcw : ∀ w : Pl E, Algebra.IsCentral (Fv E w) (LocalAlgebraAt B w) ∧ Module.finrank (Fv E w) (LocalAlgebraAt B w) = n ^ 2)
    (hdw : ∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) (fr : Fr A S)
    (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1) (hse : IsSplA S e)
    (hsc : (fr.e (two A)).1 = (e (scA (aI (Real.log 2)))).1 ∧ (∀ w, (fr.e (two A)).2 w = 1) ∧
      ∀ w, (e (scA (aI (Real.log 2)))).2 w = 1)
    (μ : Measure (GA E (Fin n))) [IsTwoSidedHaarMeasure μ] (μ' : Measure (DivisionAlgebraAdelicUnits A)) [IsTwoSidedHaarMeasure μ']
    (m₀ : Measure (ArchimedeanGL₄ E n)) (m₁ : Measure (FiniteAdelicGLAwayFrom₂ n S)) [IsTwoSidedHaarMeasure m₀] [IsTwoSidedHaarMeasure m₁]
    (m : ∀ w : S, Measure (GLv (Fin n) w.1)) [∀ w, IsTwoSidedHaarMeasure (m w)] (m' : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ) [∀ w, IsTwoSidedHaarMeasure (m' w)]
    (he : μ.map e = (m₀.prod m₁).prod (Measure.pi m)) (he' : μ'.map fr.e = (m₀.prod m₁).prod (Measure.pi m'))
    (h : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (hh : Continuous h) (hhc : HasCompactSupport h)
    (f : ∀ w : S, GLv (Fin n) w.1 → ℂ) (f' : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ)
    (hf : ∀ w, IsLocallyConstantCompactSupport₂ (f w) ∧ IsLocallyConstantCompactSupport₂ (f' w) ∧ AreMatchingFunctions (m w) (m' w) (f w) (f' w))
    (γ : GL (Fin n) E) (b : Bˣ) (hP : Irreducible γ.val.charpoly) (hb : minpoly E b.val = γ.val.charpoly)
    (hS : ∀ w : S, Irreducible (γ.val.charpoly.map (algebraMap E (Fv E w.1)))) (y : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)
    (hy : ∀ (p : E[X]) (x : GL (Fin n) E) (x' : Bˣ), x.val = aeval γ.val p → x'.val = aeval b.val p →
      y * (e (rationalToAdelicGL₄ E _ x)).1 * y⁻¹ = (fr.e (rationalUnits A x')).1) (k : ℤ) :
    ∃ (ν : Measure (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ))) (i' : ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ) →* DivisionAlgebraAdelicUnits A), IsTwoSidedHaarMeasure ν ∧
      Topology.IsClosedEmbedding i' ∧
      (∀ (p : E[X]) (x : GL (Fin n) E) (x' : Bˣ) (hx : rationalToAdelicGL₄ E _ x ∈ ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ)),
        x.val = aeval γ.val p → x'.val = aeval b.val p → i' ⟨_, hx⟩ = rationalUnits A x') ∧
      (∀ ha : scA (aI (Real.log 2)) ∈ ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ), i' ⟨_, ha⟩ = two A) ∧
      (∀ t, (i' t)⁻¹ * (rationalUnits A b * two A ^ k) * i' t = rationalUnits A b * two A ^ k) ∧
      Integrable (fun x => (fun g => h (e g).1 * ∏ w, f w ((e g).2 w))
        (x⁻¹ * (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k) * x)) (qm (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ)).subtype ν μ) ∧
      Integrable (fun x => (fun g => h (fr.e g).1 * ∏ w, f' w ((fr.e g).2 w))
        (x⁻¹ * (rationalUnits A b * two A ^ k) * x)) (qm i' ν μ') ∧
      TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ)).subtype ν μ id (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k)
        (fun g => h (e g).1 * ∏ w, f w ((e g).2 w)) =
      TwistedOrbitalIntegral₂ i' ν μ' id (rationalUnits A b * two A ^ k) (fun g => h (fr.e g).1 * ∏ w, f' w ((fr.e g).2 w)) := by
  haveI := hs.lgA; haveI := hs.lgI; haveI := hs.lgS S
  haveI : ∀ w : S, LG (GLv (Fin n) w.1) := fun w => hs.hasCompactOpenSubgroupBasis_local w.1
  haveI : ∀ w : S, LG (LocalAlgebraAt B w.1)ˣ := fun w => hlgw w.1
  set γ₀ := rationalToAdelicGL₄ E (Fin n) γ
  set δ := γ₀ * scA (aI (Real.log 2)) ^ k
  set δ' := rationalUnits A b * two A ^ k
  have hsep : γ.val.charpoly.Separable := hP.separable
  obtain ⟨prp1, com1⟩ := g1_data hap hn hse γ hsep
  haveI := locallyCompactGroup_elementCentralizer γ₀; haveI := locallyCompactGroup_elementCentralizer (e γ₀).1
  haveI : ∀ u, LG (ElementCentralizer ((e γ₀).2 u)) := fun u => locallyCompactGroup_elementCentralizer _
  have sepu : ∀ u, ((e γ₀).2 u).val.charpoly.Separable := fun u => by
    rw [splitting_rational_local hse]; rw [ConjugacyClassInvariants.charpoly_component_rationalPoint]; exact hsep.map
  haveI : IsTwoSidedHaarMeasure (Measure.haar : Measure (ElementCentralizer (e γ₀).1)) := isTwoSidedHaarMeasure_haar_of_comm com1
  haveI : ∀ u, IsTwoSidedHaarMeasure (Measure.haar : Measure (ElementCentralizer ((e γ₀).2 u))) := fun u =>
    isTwoSidedHaarMeasure_haar_of_comm ((hprp E u.1 n hn).1 _ (sepu u)).2.1
  obtain ⟨hd1, hd2⟩ := e_del hsc.2.2 γ₀ k
  have hc := cen_c (e := e) k
  have ht2 : (fr.e (two A)).2 = 1 := funext hsc.2.1
  have hd'2 : ∀ u, (fr.e δ').2 u = (fr.e (rationalUnits A b)).2 u := fun u => by
    simp [δ', ht2]
  have hg' : ∀ u, ((fr.e δ').2 u).val = (1 : Fv E u.1) ⊗ₜ[E] b.val := fun u => by rw [hd'2]; exact fr_val fr b u
  choose j hj hjv hjc using exists_local_torus_embedding hn hmt (fun w => (hcw w).2) fr e hse γ b hb hS (fun u => (fr.e δ').2 u) hg'
  have hjc' : ∀ u t, (j u t)⁻¹ * (fr.e δ').2 u * j u t = (fr.e δ').2 u := fun u t => by
    rw [mul_assoc, ← hjc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hy1 : y * (e γ₀).1 * y⁻¹ = (fr.e (rationalUnits A b)).1 := hy X γ b (by simp) (by simp)
  have hd'1 : (fr.e δ').1 = y * (e δ).1 * y⁻¹ := by
    have e1 : (fr.e δ').1 = (fr.e (rationalUnits A b)).1 * ((fr.e (two A)).1) ^ k := by
      simp [δ']
    rw [e1, hd1, hsc.1, ← hy1]
    have := hc y
    calc y * (e γ₀).1 * y⁻¹ * (e (scA (aI (Real.log 2)))).1 ^ k
        = y * (e γ₀).1 * ((e (scA (aI (Real.log 2)))).1 ^ k * y⁻¹) := by
          rw [show ∀ x, (e (scA (aI (Real.log 2)))).1 ^ k * x = x * (e (scA (aI (Real.log 2)))).1 ^ k from hc]
          group
      _ = _ := by group
  have cA : ∀ t : ElementCentralizer (e γ₀).1, ((ElementCentralizer (e γ₀).1).subtype t)⁻¹ * (e δ).1 * (ElementCentralizer (e γ₀).1).subtype t = (e δ).1 :=
    fun t => by rw [hd1]; exact elementCentralizer_conj_mul_central hc t
  have iA := GeometricComparison.int_tw hQM (Measure.haar : Measure (ElementCentralizer (e γ₀).1)) (m₀.prod m₁) _ (sub_emb _) (MonoidHom.id _)
    continuous_id _ h hh hhc cA (by rw [hd1]; exact isTwistedConjProperMod_mul_central hc prp1)
  have hloc := fun u => local_orbital_integral_comparison hQM hdiv hprp hn (m u) (m' u) (hdw u.1 u.2) (hcw u.1).1 (hcw u.1).2
    ((e γ₀).2 u) ((fr.e δ').2 u) (by rw [splitting_rational_local hse, ConjugacyClassInvariants.charpoly_component_rationalPoint]; exact hS u)
    (by rw [splitting_rational_local hse, ConjugacyClassInvariants.charpoly_component_rationalPoint, hg', ← hb]; exact aeval_min b.val) (j u) (hj u) (hjv u) (hjc u)
    (Measure.haar : Measure (ElementCentralizer ((e γ₀).2 u))) (f u) (f' u) (hf u).1 (hf u).2.1 (hf u).2.2
  have C := cls_eq hQT hQP μ μ' (m₀.prod m₁) m m' e he fr.e he' γ₀ δ δ' y _ hd1 (congrArg Prod.snd (rfl : e δ = e δ) ▸ hd2) hc hd'1 j hj hjc'
    (Measure.haar : Measure (ElementCentralizer (e γ₀).1)) (fun u => (Measure.haar : Measure (ElementCentralizer ((e γ₀).2 u)))) h f f'
    hh.measurable (fun u => (hf u).1.1.continuous.measurable) (fun u => (hf u).2.1.1.continuous.measurable) iA hloc
  have hz : ∀ x, (e (scA (aI (Real.log 2)))).1 * x = x * (e (scA (aI (Real.log 2)))).1 := by
    have := cen_c (e := e) 1; simpa only [zpow_one] using this
  refine ⟨_, iB e fr.e γ₀ y j, isTwoSidedHaarMeasure_map _ _, isClosedEmbedding_iB e fr.e γ₀ y j hj, ?_, ?_, ?_, C.1, C.2.1, C.2.2⟩
  · intro p x x' hx hxp hx'p
    apply fr.e.injective
    rw [decomposition_centralizerEmbedding]
    refine Prod.ext ?_ (funext fun u => ?_)
    · rw [conjHom_apply₂]; exact hy p x x' hxp hx'p
    · refine Units.ext ?_
      show (j u ((sT e γ₀ ⟨_, hx⟩).2 u)).val = ((fr.e (rationalUnits A x')).2 u).val
      rw [hjv u _ (p.map (algebraMap E (Fv E u.1))) ?_, hg', fr_val fr x' u, hx'p]
      · exact tens_aeval b.val p
      · show aeval ((e (rationalToAdelicGL₄ E _ γ)).2 u).val (p.map (algebraMap E (Fv E u.1))) = ((e (rationalToAdelicGL₄ E _ x)).2 u).val
        rw [splitting_rational_local hse, splitting_rational_local hse, LocalComponentMaps.component_rational_val, LocalComponentMaps.component_rational_val, hxp, mapMatrix_aeval]
  · intro ha
    apply fr.e.injective
    rw [decomposition_centralizerEmbedding]
    refine Prod.ext ?_ (funext fun u => ?_)
    · rw [conjHom_apply₂]
      show y * (e (scA (aI (Real.log 2)))).1 * y⁻¹ = (fr.e (two A)).1
      rw [hsc.1, mul_assoc, hz, ← mul_assoc, mul_inv_cancel, one_mul]
    · show j u ((sT e γ₀ ⟨_, ha⟩).2 u) = (fr.e (two A)).2 u
      rw [hsc.2.1 u]
      have : (sT e γ₀ ⟨_, ha⟩).2 u = 1 := Subtype.ext (hsc.2.2 u)
      rw [this, map_one]
  · intro t
    apply fr.e.injective
    rw [map_mul, map_mul, map_inv, decomposition_centralizerEmbedding]
    refine Prod.ext ?_ (funext fun u => ?_)
    · simp only [Prod.fst_mul, Prod.fst_inv]
      rw [hd'1, conjHom_apply₂]
      have := cA (sT e γ₀ t).1
      simp only [Subgroup.coe_subtype] at this
      calc (y * ((sT e γ₀ t).1 : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) * y⁻¹)⁻¹ * (y * (e δ).1 * y⁻¹) *
            (y * ((sT e γ₀ t).1 : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) * y⁻¹)
          = y * (((sT e γ₀ t).1 : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)⁻¹ * (e δ).1 * ((sT e γ₀ t).1 : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) * y⁻¹ := by
            group
        _ = _ := by rw [this]
    · simp only [Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply]
      exact hjc' u _
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem coeff0 {K : Type} [Field K] {n : ℕ} (hn : 1 < n) {P : K[X]} (hP : Irreducible P) (hd : P.natDegree = n) :
    P.coeff 0 ≠ 0 := by
  intro h
  obtain ⟨q, hq⟩ := X_dvd_iff.2 h
  rcases hP.isUnit_or_isUnit hq with h1 | h1
  · exact not_isUnit_X h1
  · have : P.natDegree = 1 := by rw [hq, natDegree_mul X_ne_zero (h1.ne_zero), natDegree_X,
      natDegree_eq_zero_of_isUnit h1]
    omega
theorem ex_gl {K : Type} [Field K] {n : ℕ} {P : K[X]} (hm : P.Monic) (hd : P.natDegree = n) (h0 : P.coeff 0 ≠ 0) :
    ∃ γ : GL (Fin n) K, γ.val.charpoly = P := by
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  have hdim : pb.dim = n := by simp [pb, hd]
  let M := (Algebra.leftMulMatrix pb.basis pb.gen).reindex (finCongr hdim) (finCongr hdim)
  have hM : M.charpoly = P := by
    rw [Matrix.charpoly_reindex, charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hM]; exact mul_ne_zero (by simp) h0
  exact ⟨EllipticCentraliserCocompact.un M hdet, by rw [EllipticCentraliserCocompact.unitOfDetNeZero_val, hM]⟩
section
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [BorelSpace G'] [IsTopologicalGroup G']
theorem haar_of_map (e : G ≃ₜ* G') (μ : Measure G) (μ' : Measure G') [μ'.IsHaarMeasure] (h : μ.map e = μ') :
    μ.IsHaarMeasure := by
  have : μ = μ'.map e.symm := by
    rw [← h, Measure.map_map (show Measurable (e.symm : G' → G) from e.symm.continuous.measurable)
      (show Measurable (e : G → G') from e.continuous.measurable)]
    have : (e.symm ∘ e : G → G) = id := funext fun x => e.symm_apply_apply x
    rw [this, Measure.map_id]
  rw [this]; exact ContinuousMulEquiv.isHaarMeasure_map μ' e.symm
end
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
set_option maxHeartbeats 1000000 in
theorem jacquetLanglands_geometric_sides (hsoft : AdelicGroupProperties) (hap : AdelicToriProperties) (hdiv : DivisionAlgebraUnitsProperties) (habhn : AlbertBrauerHasseNoether) (hsfb : DivisionIdeleGroupProperties) (hemb : EllipticElementsEmbed) : JacquetLanglandsGeometricSidesEqual := by
  intro n E _ _ _ B _ _ _ A S hn1 descentField1 hdim hdS hspl _ _ μ' _ D' hD' fr e hse μ D hD m₀ m₁ m m' hm₀ hm₁ hm hm'
    he he' h f f' hh hhc hf hell
  obtain ⟨w₀, hw₀, hw₀'⟩ := hell
  have hn : 0 < n := by omega
  have hs := hsoft E n
  haveI := hs.lgA; haveI := hs.lgI; haveI := hs.lgS S
  haveI : ∀ w : S, LG (GLv (Fin n) w.1) := fun w => hs.hasCompactOpenSubgroupBasis_local w.1
  obtain ⟨-, -, hlgw, hmt, hcw, -, huhS, -, -, -, -, -, -, -⟩ := hsfb n E B A S hn1 descentField1 hdim hdS hspl
  haveI : ∀ w : S, LG (LocalAlgebraAt B w.1)ˣ := fun w => hlgw w.1
  haveI : IsTwoSidedHaarMeasure m₀ := hs.uhI m₀ hm₀
  haveI : IsTwoSidedHaarMeasure m₁ := hs.uhS S m₁ hm₁
  haveI : ∀ w, IsTwoSidedHaarMeasure (m w) := fun w => hs.localHaarTwoSided w.1 (m w) (hm w)
  haveI : ∀ w, IsTwoSidedHaarMeasure (m' w) := fun w => huhS w.1 w.2 (m' w) (hm' w)
  haveI : Countable (Gam E n (Real.log 2)) := hs.cnt _
  haveI : μ.IsHaarMeasure := JacquetLanglandsGeometricSide.haar_of_map e μ _ he
  haveI : IsTwoSidedHaarMeasure μ := hs.uhA μ inferInstance
  open JacquetLanglandsGeometricSide in
  have hc2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set φ : GA E (Fin n) → ℂ := fun g => h (e g).1 * ∏ w, f w ((e g).2 w) with hφ
  set φ' : DivisionAlgebraAdelicUnits A → ℂ := fun g => h (fr.e g).1 * ∏ w, f' w ((fr.e g).2 w) with hφ'
  have cφ : Continuous φ := (hh.comp (continuous_fst.comp e.continuous)).mul
    (continuous_finset_prod _ fun w _ => (hf w).1.1.continuous.comp ((continuous_apply w).comp
      (continuous_snd.comp e.continuous)))
  have cφ' : Continuous φ' := (hh.comp (continuous_fst.comp fr.e.continuous)).mul
    (continuous_finset_prod _ fun w _ => (hf w).2.1.1.continuous.comp ((continuous_apply w).comp
      (continuous_snd.comp fr.e.continuous)))
  set Q : Set (GA E (Fin n)) := e.symm '' (tsupport h ×ˢ Set.pi Set.univ fun w => tsupport (f w))
  have hQ : IsCompact Q := (hhc.prod (isCompact_univ_pi fun w => (hf w).1.2)).image e.symm.continuous
  have hQφ : ∀ g, φ g ≠ 0 → g ∈ Q := fun g hg => ⟨e g, ⟨subset_tsupport _ (left_ne_zero_of_mul hg),
    fun w _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hg) w (Finset.mem_univ _))⟩,
    e.symm_apply_apply g⟩
  set Q' : Set (DivisionAlgebraAdelicUnits A) := fr.e.symm '' (tsupport h ×ˢ Set.pi Set.univ fun w => tsupport (f' w))
  have hQ' : IsCompact Q' := (hhc.prod (isCompact_univ_pi fun w => (hf w).2.1.2)).image fr.e.symm.continuous
  have hQφ' : ∀ g, φ' g ≠ 0 → g ∈ Q' := fun g hg => ⟨fr.e g, ⟨subset_tsupport _ (left_ne_zero_of_mul hg),
    fun w _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hg) w (Finset.mem_univ _))⟩,
    fr.e.symm_apply_apply g⟩
  have hellG : ∀ g, φ g ≠ 0 → Ell ((e g).2 w₀) := fun g hg =>
    hw₀ _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hg) w₀ (Finset.mem_univ _))
  have hellB : ∀ g, φ' g ≠ 0 → IsEllipticRegularDivision w₀.1 n ((fr.e g).2 w₀) := fun g hg =>
    hw₀' _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hg) w₀ (Finset.mem_univ _))
  obtain ⟨-, -, hAP3, -⟩ := hap E n hn
  have fG := hAP3 (Real.log 2) hc2 Q hQ
  have fB := fsb hsfb n E B A S hn1 descentField1 hdim hdS hspl Q' hQ'
  set I : Set (E[X] × ℤ) := ({p : E[X] × ℤ | ∃ γ : GL (Fin n) E, γ.val.charpoly = p.1 ∧
    ∃ x : GA E (Fin n), x⁻¹ * (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ p.2) * x ∈ Q} ∪
    {p : E[X] × ℤ | ∃ c : Bˣ, minpoly E c.val = p.1 ∧ ∃ x : DivisionAlgebraAdelicUnits A, x⁻¹ * (rationalUnits A c * two A ^ p.2) * x ∈ Q'}) ∩
    {p | Irreducible p.1 ∧ p.1.Monic ∧ p.1.natDegree = n} with hI
  have fI : I.Finite := (fG.union fB).subset Set.inter_subset_left
  set ι := fI.toFinset with hι
  set ι₁ := ι.filter (fun p => ∀ w : S, Irreducible (p.1.map (algebraMap E (Fv E w.1)))) with hι₁
  have memι : ∀ p : ι, Irreducible p.1.1 ∧ p.1.1.Monic ∧ p.1.1.natDegree = n := fun p => (fI.mem_toFinset.1 p.2).2
  have exγ : ∀ p : ι, ∃ γ : GL (Fin n) E, γ.val.charpoly = p.1.1 := fun p =>
    ex_gl (memι p).2.1 (memι p).2.2 (coeff0 hn1 (memι p).1 (memι p).2.2)
  choose γ hγ using exγ
  have hγirr : ∀ p, Irreducible (γ p).val.charpoly := fun p => by rw [hγ]; exact (memι p).1
  have exb : ∀ q : ι₁, ∃ b : Bˣ, minpoly E b.val = q.1.1 := by
    intro q
    have hq := Finset.mem_filter.1 q.2
    have hm := (fI.mem_toFinset.1 hq.1).2
    obtain ⟨b0, hb0⟩ := habhn E n B hn descentField1 hdim q.1.1 hm.2.1 hm.1 hm.2.2 (fun w => by
      by_cases hw : w ∈ S
      · right
        haveI := hmt w
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMi, -⟩ := hdiv E w n (LocalAlgebraAt B w) hn (hdS w hw) (hcw w).1 (hcw w).2
        obtain ⟨g, hg⟩ := ex_gl (n := n) (hm.2.1.map (algebraMap E (Fv E w))) (by rw [natDegree_map]; exact hm.2.2)
          (by rw [coeff_map]; exact (_root_.map_ne_zero _).2 (coeff0 hn1 hm.1 hm.2.2))
        obtain ⟨g', hg'⟩ := hemb E w n (LocalAlgebraAt B w) hn (hdS w hw) (hcw w).1 (hcw w).2 g
          (by unfold Ell; rw [hg]; exact hq.2 ⟨w, hw⟩)
        exact ⟨g'.val, ((hMi g g').1 hg').2.symm.trans hg⟩
      · left; exact hspl w hw)
    have hb0' : b0 ≠ 0 := by
      rintro rfl
      rw [minpoly.zero] at hb0
      have := hm.2.2; rw [← hb0, natDegree_X] at this; omega
    exact ⟨Units.mk0 b0 hb0', hb0⟩
  choose b hb using exb
  have hbn : ∀ q : ι₁, (minpoly E (b q).val).natDegree = n := fun q => by
    rw [hb]; exact (fI.mem_toFinset.1 (Finset.mem_filter.1 q.2).1).2.2.2
  have exy := fun q : ι₁ => JacquetLanglandsGeometricSide.yc hsoft hap JacquetLanglandsGeometricSide.cpr n E B A S hn1 descentField1 hdim hdS hspl fr e hse
    (γ ⟨q.1, (Finset.mem_filter.1 q.2).1⟩) (b q) (hγirr _) (by rw [hb, hγ])
  choose y hy using exy
  have hsc := JacquetLanglandsGeometricSide.scal hsoft n E B A S hn1 descentField1 hdim hdS hspl fr e hse
  have data : ∀ p : ι, ∃ ν : Measure (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))), IsTwoSidedHaarMeasure ν ∧
      Integrable (fun x => φ (x⁻¹ * (rationalToAdelicGL₄ E _ (γ p) * scA (aI (Real.log 2)) ^ p.1.2) * x))
        (qm (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))).subtype ν μ) ∧
      (p.1 ∉ ι₁ → TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))).subtype ν μ id
        (rationalToAdelicGL₄ E _ (γ p) * scA (aI (Real.log 2)) ^ p.1.2) φ = 0) ∧
      ∀ hq : p.1 ∈ ι₁, ∃ i' : ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p)) →* DivisionAlgebraAdelicUnits A, Topology.IsClosedEmbedding i' ∧
        (∀ (pp : E[X]) (x : GL (Fin n) E) (x' : Bˣ) (hx : rationalToAdelicGL₄ E _ x ∈ ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))),
          x.val = aeval (γ p).val pp → x'.val = aeval (b ⟨p.1, hq⟩).val pp → i' ⟨_, hx⟩ = rationalUnits A x') ∧
        (∀ ha : scA (aI (Real.log 2)) ∈ ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p)), i' ⟨_, ha⟩ = two A) ∧
        (∀ t, (i' t)⁻¹ * (rationalUnits A (b ⟨p.1, hq⟩) * two A ^ p.1.2) * i' t = rationalUnits A (b ⟨p.1, hq⟩) * two A ^ p.1.2) ∧
        Integrable (fun x => φ' (x⁻¹ * (rationalUnits A (b ⟨p.1, hq⟩) * two A ^ p.1.2) * x)) (qm i' ν μ') ∧
        TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))).subtype ν μ id (rationalToAdelicGL₄ E _ (γ p) * scA (aI (Real.log 2)) ^ p.1.2) φ =
          TwistedOrbitalIntegral₂ i' ν μ' id (rationalUnits A (b ⟨p.1, hq⟩) * two A ^ p.1.2) φ' := by
    intro p
    by_cases hq : p.1 ∈ ι₁
    · obtain ⟨ν, i', hν, hi', h1, h2, h3, h4, h5, h6⟩ := orbital_integral_class_comparison qt qp qm' hdiv conjugationProperFinitePlace_holds hs hap hn hlgw hmt hcw hdS fr e
        hse hsc μ μ' m₀ m₁ m m' he he' h hh hhc f f' hf (γ p) (b ⟨p.1, hq⟩) (hγirr p) (by rw [hb, hγ])
        (fun w => by rw [hγ]; exact (Finset.mem_filter.1 hq).2 w) (y ⟨p.1, hq⟩) (hy ⟨p.1, hq⟩) p.1.2
      exact ⟨ν, hν, h4, fun h' => absurd hq h', fun _ => ⟨i', hi', h1, h2, h3, h5, h6⟩⟩
    · obtain ⟨w₁, hw₁⟩ : ∃ w : S, ¬ Irreducible (p.1.1.map (algebraMap E (Fv E w.1))) := by
        by_contra hc; push Not at hc; exact hq (Finset.mem_filter.2 ⟨p.2, hc⟩)
      obtain ⟨ν, hν, h1, h2⟩ := cls_G0 qt qp qm' conjugationProperFinitePlace_holds hs hap hn e hse hsc.2.2 μ m₀ m₁ m he h hh hhc f
        (fun w => ⟨(hf w).1, (hf w).2.2.1⟩) (γ p) (hγirr p) w₁ (by rw [hγ]; exact hw₁) p.1.2
      exact ⟨ν, hν, h1, fun _ => h2, fun h' => absurd h' hq⟩
  choose ν hν using data
  haveI : ∀ p : ι, IsTwoSidedHaarMeasure (ν p) := fun p => (hν p).1
  haveI : ∀ p : ι, LG (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))) := fun p => locallyCompactGroup_elementCentralizer _
  have hcovG : ∀ (γ' : GL (Fin n) E) (k : ℤ) (x : GA E (Fin n)), Irreducible γ'.val.charpoly →
      φ (x⁻¹ * (rationalToAdelicGL₄ E _ γ' * scA (aI (Real.log 2)) ^ k) * x) ≠ 0 → (γ'.val.charpoly, k) ∈ ι :=
    fun γ' k x hirr hne => fI.mem_toFinset.2 ⟨Or.inl ⟨γ', rfl, x, hQφ _ hne⟩, hirr, Matrix.charpoly_monic _, by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]⟩
  obtain ⟨Ef, hEf, hL⟩ := JacquetLanglandsGeometricSide.gsd hsoft hap E n S e hn hse μ D hD φ cφ w₀ hellG ι hcovG γ hγ hγirr ν
    (fun p => (hν p).2.1)
  let pq : ι₁ → ι := fun q => ⟨q.1, (Finset.mem_filter.1 q.2).1⟩
  have data2 := fun q : ι₁ => (hν (pq q)).2.2.2 q.2
  choose i hi using data2
  have hcovB : ∀ (c : Bˣ) (k : ℤ) (x : DivisionAlgebraAdelicUnits A), (minpoly E c.val).natDegree = n →
      φ' (x⁻¹ * (rationalUnits A c * two A ^ k) * x) ≠ 0 → (minpoly E c.val, k) ∈ ι₁ :=
    fun c k x hdeg hne => Finset.mem_filter.2 ⟨fI.mem_toFinset.2 ⟨Or.inr ⟨c, rfl, x, hQφ' _ hne⟩,
      minpoly.irreducible (Algebra.IsIntegral.isIntegral _), minpoly.monic (Algebra.IsIntegral.isIntegral _), hdeg⟩,
      fun w => JacquetLanglandsGeometricSide.minpolyStaysIrreducible_holds E B w.1 (hdS w.1 w.2) c.val⟩
  have hR := JacquetLanglandsGeometricSide.divisionAlgebraGeometricSide_holds hsfb n E B A S hn1 descentField1 hdim hdS hspl μ' D' hD' fr φ' cφ' w₀ hellB ι₁ hcovB b hb hbn
    (fun q => ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ (pq q)))) (fun q => ν (pq q)) i
    (fun q => (Gam E n (Real.log 2)).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ (pq q))))) (fun q => Ef (pq q))
    (fun q => ⟨(hi q).1, (hEf _).1, (hEf _).2, (hi q).2.2.2.1,
      fun z => JacquetLanglandsGeometricSide.lam hsoft hap hsfb JacquetLanglandsGeometricSide.cen n E B A S hn1 descentField1 hdim hdS hspl (γ (pq q)) (b q) (hγirr _)
        (by rw [hb, hγ]) (i q) (hi q).2.1 (hi q).2.2.1 q.1.2 z, (hi q).2.2.2.2.1⟩)
  show ∫ x in D, AutomorphicKernel (Gam E n (Real.log 2)) φ x x ∂μ = ∫ x in D', AutomorphicKernel (RationalUnitsLattice A) φ' x x ∂μ'
  rw [hL, hR]
  classical
  let FG : E[X] × ℤ → ℂ := fun x => if hx : x ∈ ι then (ν ⟨x, hx⟩).real (Ef ⟨x, hx⟩) *
    TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ ⟨x, hx⟩))).subtype (ν ⟨x, hx⟩) μ id
      (rationalToAdelicGL₄ E _ (γ ⟨x, hx⟩) * scA (aI (Real.log 2)) ^ x.2) φ else 0
  let FB : E[X] × ℤ → ℂ := fun x => if hx : x ∈ ι₁ then (ν (pq ⟨x, hx⟩)).real (Ef (pq ⟨x, hx⟩)) *
    TwistedOrbitalIntegral₂ (i ⟨x, hx⟩) (ν (pq ⟨x, hx⟩)) μ' id (rationalUnits A (b ⟨x, hx⟩) * two A ^ x.2) φ' else 0
  have e1 : ∑ p : ι, (ν p).real (Ef p) * TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))).subtype (ν p) μ id
      (rationalToAdelicGL₄ E _ (γ p) * scA (aI (Real.log 2)) ^ p.1.2) φ = ∑ x ∈ ι, FG x := by
    rw [← Finset.sum_coe_sort ι FG]
    exact Finset.sum_congr rfl fun p _ => by simp only [FG, dif_pos p.2]
  have e2 : ∑ q : ι₁, (ν (pq q)).real (Ef (pq q)) * TwistedOrbitalIntegral₂ (i q) (ν (pq q)) μ' id (rationalUnits A (b q) * two A ^ q.1.2) φ' =
      ∑ x ∈ ι₁, FB x := by
    rw [← Finset.sum_coe_sort ι₁ FB]
    exact Finset.sum_congr rfl fun q _ => by simp only [FB, dif_pos q.2]
  have e3 : ∑ x ∈ ι, FG x = ∑ x ∈ ι₁, FG x := (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx1 => by
    simp only [FG, dif_pos hx]; rw [(hν ⟨x, hx⟩).2.2.1 hx1, mul_zero]).symm
  have e4 : ∑ x ∈ ι₁, FG x = ∑ x ∈ ι₁, FB x := Finset.sum_congr rfl fun x hx => by
    simp only [FG, FB, dif_pos hx, dif_pos (Finset.mem_filter.1 hx).1]
    rw [(hi ⟨x, hx⟩).2.2.2.2.2]
  rw [e1, e2, e3, e4]
end SimpleTraceFormula
end
end
