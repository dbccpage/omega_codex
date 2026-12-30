import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessStatements
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.StrongMultiplicityOne
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.CuspForms
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open SymplecticTransfer (rt)
open AdmissibleField.In (atEm)
namespace TemperedInfinitePlace
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem continuous_matrixConj (n : ℕ) : Continuous (RamanujanSelberg.cj n) := by
  have h : Continuous (RingHom.mapMatrix (starRingEnd ℂ) : Matrix (Fin n) (Fin n) ℂ →+* _).toMonoidHom :=
    continuous_id.matrix_map continuous_conj
  exact Continuous.units_map _ h
theorem matrixConj_matrixConj₂ (g : GL (Fin n) ℂ) : RamanujanSelberg.cj n (RamanujanSelberg.cj n g) = g := by
  apply Units.ext
  ext a b
  simp [RamanujanSelberg.cj]
theorem matrixConj_mem_ker_det (g : GL (Fin n) ℂ) (h : g ∈ (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker) :
    RamanujanSelberg.cj n g ∈ (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker := by
  rw [MonoidHom.mem_ker] at h ⊢
  have h' : (g.val).det = 1 := by simpa using congrArg Units.val h
  apply Units.ext
  have : ((RamanujanSelberg.cj n g).val).det = starRingEnd ℂ (g.val).det := by
    have := (RingHom.map_det (starRingEnd ℂ) g.val).symm
    simpa [RamanujanSelberg.cj] using this
  simpa [h'] using this
def specialLinearConj (n : ℕ) : (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker ≃* (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker where
  toFun x := ⟨RamanujanSelberg.cj n x.1, matrixConj_mem_ker_det _ x.2⟩
  invFun x := ⟨RamanujanSelberg.cj n x.1, matrixConj_mem_ker_det _ x.2⟩
  left_inv x := Subtype.ext (matrixConj_matrixConj₂ _)
  right_inv x := Subtype.ext (matrixConj_matrixConj₂ _)
  map_mul' x y := Subtype.ext (map_mul (RamanujanSelberg.cj n) _ _)
theorem continuous_specialLinearConj (n : ℕ) : Continuous (specialLinearConj n) :=
  Continuous.subtype_mk ((continuous_matrixConj n).comp continuous_subtype_val) _
theorem borelSpace_ker_det (n : ℕ) : BorelSpace (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker := ⟨rfl⟩
theorem isHaarMeasure_map_specialLinearConj (ν : Measure (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker) (hν : ν.IsHaarMeasure) :
    (ν.map (specialLinearConj n)).IsHaarMeasure :=
  have := borelSpace_ker_det n
  (specialLinearConj n).isHaarMeasure_map ν (continuous_specialLinearConj n) (continuous_specialLinearConj n)
theorem memLp_comp_specialLinearConj (f : GL (Fin n) ℂ → ℂ) (h : ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker, ν.IsHaarMeasure →
    ∀ p : ℝ, 2 < p → MemLp (fun x => f x.1) (ENNReal.ofReal p) ν) (ν : Measure (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker)
    (hν : ν.IsHaarMeasure) (p : ℝ) (hp : 2 < p) : MemLp (fun x => f (RamanujanSelberg.cj n x.1)) (ENNReal.ofReal p) ν := by
  have := borelSpace_ker_det n
  have hm : MeasurePreserving (specialLinearConj n) ν (ν.map (specialLinearConj n)) := ⟨(continuous_specialLinearConj n).measurable, rfl⟩
  exact (h _ (isHaarMeasure_map_specialLinearConj ν hν) p hp).comp_measurePreserving hm
theorem almostSquareIntegrable_comp_conj (j : GL (Fin n) ℂ →* RamanujanSelberg.G F n) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.HasAlmostSquareIntegrableCoefficient j φ) : RamanujanSelberg.HasAlmostSquareIntegrableCoefficient (j.comp (RamanujanSelberg.cj n)) φ := by
  obtain ⟨μ, h1, h2, h3⟩ := h
  refine ⟨μ, h1, h2, fun ν hν p hp => ?_⟩
  exact memLp_comp_specialLinearConj (fun g => ∫ y, φ (y.out⁻¹ * j g) * star (φ y.out⁻¹) ∂μ) (fun ν hν p hp => h3 ν hν p hp) ν hν p hp
theorem infiniteInclusion_eq_comp_conj (w : InfinitePlace F) (r e' : w.Completion ≃+* ℂ) (h : ∀ x, e'.symm x = r.symm (conj x)) :
    (RamanujanSelberg.infinitePlaceEmbedding w e' : GL (Fin n) ℂ →* RamanujanSelberg.G F n) = (RamanujanSelberg.infinitePlaceEmbedding w r).comp (RamanujanSelberg.cj n) := by
  ext g a b
  simp [RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.cj, h, Matrix.one_apply]
  refine congrArg₂ (· - ·) rfl ?_
  have q : ∀ x y : ℂ, x = y → (((Pi.single (M := fun w : InfinitePlace F => w.Completion) w (r.symm x) : InfiniteAdeleRing F),
      (0 : AutomorphicRepresentation.FiniteAdeleRingOf F)) : InfiniteAdeleRing F × AutomorphicRepresentation.FiniteAdeleRingOf F) = ((Pi.single (M := fun w : InfinitePlace F => w.Completion) w (r.symm y) :
      InfiniteAdeleRing F), (0 : AutomorphicRepresentation.FiniteAdeleRingOf F)) := fun x y e => by rw [e]
  split_ifs
  · exact q _ _ (map_one _)
  · exact q _ _ (map_zero _)
theorem real_unique {w : InfinitePlace F} (hw : w.IsReal) (e' : w.Completion ≃+* ℝ) : e' = ringEquivRealOfIsReal hw := by
  have t : ((ringEquivRealOfIsReal hw).symm.trans e').toRingHom = RingHom.id ℝ := Subsingleton.elim _ _
  refine RingEquiv.ext fun x => ?_
  have u : e' ((ringEquivRealOfIsReal hw).symm (ringEquivRealOfIsReal hw x)) = ringEquivRealOfIsReal hw x := RingHom.congr_fun t _
  rwa [RingEquiv.symm_apply_apply] at u
theorem no_R {w : InfinitePlace F} (hw : w.IsComplex) (e' : w.Completion ≃+* ℝ) : False := by
  let f := (ringEquivComplexOfIsComplex hw).symm.trans e'
  have : f I * f I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f I)]
theorem no_C {w : InfinitePlace F} (hw : w.IsReal) (e' : w.Completion ≃+* ℂ) : False := by
  let f := (ringEquivRealOfIsReal hw).symm.trans e'
  obtain ⟨x, hx⟩ := f.surjective I
  have : f (x * x) = f (-1) := by rw [map_mul, hx, I_mul_I, map_neg, map_one]
  have := f.injective this
  nlinarith [mul_self_nonneg x]
theorem cont_r {w : InfinitePlace F} (hw : w.IsComplex) : Continuous (ringEquivComplexOfIsComplex hw) :=
  (isometryEquivComplexOfIsComplex hw).continuous
theorem cplx {w : InfinitePlace F} (hw : w.IsComplex) (e' : w.Completion ≃+* ℂ) (c : Continuous e') :
    e' = ringEquivComplexOfIsComplex hw ∨ ∀ x, e'.symm x = (ringEquivComplexOfIsComplex hw).symm (conj x) := by
  have hs : Continuous (ringEquivComplexOfIsComplex hw).symm := (isometryEquivComplexOfIsComplex hw).symm.continuous
  let g : ℂ →+* ℂ := e'.toRingHom.comp (ringEquivComplexOfIsComplex hw).symm.toRingHom
  have hg : Continuous g := c.comp hs
  rcases ringHom_eq_id_or_conj_of_continuous hg with h | h
  · left
    refine RingEquiv.ext fun x => ?_
    have u : e' ((ringEquivComplexOfIsComplex hw).symm (ringEquivComplexOfIsComplex hw x)) = ringEquivComplexOfIsComplex hw x :=
      RingHom.congr_fun h _
    rwa [RingEquiv.symm_apply_apply] at u
  · right
    intro x
    have t : e' ((ringEquivComplexOfIsComplex hw).symm (conj x)) = conj (conj x) := RingHom.congr_fun h _
    rw [Complex.conj_conj] at t
    exact (RingEquiv.symm_apply_eq e').2 t.symm
end TemperedInfinitePlace
open TemperedInfinitePlace
theorem tTi : TTi := by
  intro kit cI F _ _ n ρ τ a hc hu hr
  obtain ⟨k, hk, ⟨σ⟩⟩ := models.1 F
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨π, ho⟩ := kit.dn F n e he ρ hc
  let π' : Cusp k (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have hcj : IsConj σ π' π := (isConj_iff σ).2 rfl
  have hn : 0 < n := hc.1
  obtain ⟨-, hV, hUn, -⟩ := kit.of F n e he hn ρ π ho
  have hU : π.Unitary := hUn.1 hu
  have hm := (kit.di.tr k F σ n π' π hcj).1
  have ip := (kit.di.rc kit.e0 kit.e2 kit.of k F σ n e ρ π π' τ a hn he ho hcj).1 hr
  have pu := ((kit.di.ex k F τ (τ.comp σ.toRingHom) n (famC π') (BoundedParameterTempered.real_iff σ τ)).2 a ip).2.1 0
  rw [hm.2 τ] at pu
  rw [pu]
  obtain ⟨-, -, hjR, hjC, -⟩ := RamanujanSelberg.isoB F n e he
  have u1 := kit.u1
  let uF : UC F := ⟨⟨n, π⟩, hn, hU⟩
  have vec : ∀ {f}, f ∈ ρ.V → ∃ ψ ∈ π.fin, f = fun g => ψ (e g) := fun {f} hf => by
    have : f ∈ (ρ.V : Set (AdelicFunction F n)) := hf
    rw [hV] at this
    obtain ⟨ψ, hψ, rfl⟩ := this
    exact ⟨ψ, hψ, rfl⟩
  have ne0 : ∀ {ψ : GK F n → ℂ}, (fun g => ψ (e g)) ≠ 0 → ψ ≠ 0 := fun h c => h (by rw [c]; rfl)
  have up : ∀ {k' : Type} [Field k'] [TopologicalSpace k'] (j : GL (Fin n) k' →* RamanujanSelberg.G F n),
      (∀ φ' B, RamanujanSelberg.PeterssonProductProperties φ' π B → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ RamanujanSelberg.L2e fun h => B (rt (e (j h)) ψ) ψ) → ρ.IsTemperedAlong j := by
    intro k' _ _ j hj
    obtain ⟨ψ, h, h0, hl⟩ := BoundedParameterTempered.core π e hn hU he j hj
    refine ⟨fun g => ψ (e g), ?_, fun z => h0 ?_, hl⟩
    · have : (fun g => ψ (e g)) ∈ (ρ.V : Set (AdelicFunction F n)) := by
        rw [hV]
        exact ⟨ψ, h, rfl⟩
      exact this
    · funext g
      simpa using congrFun z (e.symm g)
  have form : ∀ {k' : Type} [Field k'] [TopologicalSpace k'] (j : GL (Fin n) k' →* RamanujanSelberg.G F n), ρ.IsTemperedAlong j →
      ∃ (ψ : RamanujanSelberg.G F n → ℂ) (c : RamanujanSelberg.IsCuspForm ψ), RamanujanSelberg.IsVectorOf₂ ⟨n, hn, ψ, c⟩ uF ∧ RamanujanSelberg.IsTemperedAtPlace j ψ := by
    rintro k' _ _ j ⟨f, hf, f0, hl⟩
    obtain ⟨ψ, hψ, rfl⟩ := vec hf
    have c := Lt.cusp_of hn hU he hψ (ne0 f0)
    exact ⟨_, c, ⟨rfl, Lt.sat_ae u1 hn he hψ⟩, _, c, .of_forall fun _ _ h => h, hl⟩
  by_cases hw : (InfinitePlace.mk τ).IsReal
  · have hA : (∀ p ∈ atK π.parR π.parC τ, p.2.re = 0) ↔ ∀ x ∈ π.parR ⟨_, hw⟩, x.2 = 0 := by
      unfold atK
      rw [dif_pos hw]
      exact ⟨Lt.res_of, fun h => Lt.res_re h⟩
    rw [hA]
    constructor
    · intro h
      refine ⟨fun e' => ?_, fun e' _ => (no_C hw e').elim⟩
      rw [real_unique hw e']
      refine up _ fun φ' B hS => ?_
      have := (RamanujanSelberg.l2I F n φ' π B hS).1 ⟨_, hw⟩ h
      simpa only [← hjR ⟨_, hw⟩] using this
    · rintro ⟨h, -⟩
      obtain ⟨ψ, c, hf, ht⟩ := form _ (h (ringEquivRealOfIsReal hw))
      exact (cI F uF _ hf).1 _ hw ht
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.1 hw
    have hA : (∀ p ∈ atK π.parR π.parC τ, p.2.re = 0) ↔ ∀ x ∈ π.parC ⟨_, hw'⟩, x.2.re = 0 := by
      unfold atK
      rw [dif_neg hw]
      split_ifs with h2
      · rfl
      · constructor
        · intro h x hx
          exact h (-x.1, x.2) (Multiset.mem_map_of_mem (fun a : ℤ × ℂ => (-a.1, a.2)) hx)
        · intro h p hp
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp
          exact h x hx
    rw [hA]
    have base : (∀ x ∈ π.parC ⟨_, hw'⟩, x.2.re = 0) → ρ.IsTemperedAlong (RamanujanSelberg.infinitePlaceEmbedding _ (ringEquivComplexOfIsComplex hw')) := fun h => by
      refine up _ fun φ' B hS => ?_
      have := (RamanujanSelberg.l2I F n φ' π B hS).2 ⟨_, hw'⟩ h
      simpa only [← hjC ⟨_, hw'⟩] using this
    constructor
    · intro h
      refine ⟨fun e' => (no_R hw' e').elim, fun e' c => ?_⟩
      rcases cplx hw' e' c with r | r
      · rw [r]
        exact base h
      · rw [infiniteInclusion_eq_comp_conj _ _ _ r]
        obtain ⟨f, hf, f0, hl⟩ := base h
        exact ⟨f, hf, f0, almostSquareIntegrable_comp_conj _ _ hl⟩
    · rintro ⟨-, h⟩
      obtain ⟨ψ, c, hf, ht⟩ := form _ (h (ringEquivComplexOfIsComplex hw') (cont_r hw'))
      exact (cI F uF _ hf).2 _ hw' ht
end AutomorphicRepComparison
