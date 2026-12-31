import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
open scoped NumberField Topology ComplexConjugate
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
open Glob
theorem glob : AdelicGroupProperties → SmoothedCuspFormsBounded₂ → CuspidalModelComparison → SupercuspidalCoefficients → SupercuspidalGlobalises := by
  intro soft smt brg sco K _ _ n c S ρ hn hc hS hρ
  have sf := soft K n
  have lA := sf.lgA
  have lI := sf.lgI
  have lF := sf.lgF
  have lv := sf.hasCompactOpenSubgroupBasis_local
  have cnt := sf.cnt c
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GA K (Fin n)), IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.uhA _ inferInstance⟩
  obtain ⟨⟨D, hD⟩, hf⟩ := sf.fd hn c hc μ inferInstance
  have fin := hf D hD
  have b := brg K n c μ D hD hn hc
  have loc : ∀ v, ∃ μv : Measure (GLv (Fin n) v), IsTwoSidedHaarMeasure μv := fun v => ⟨Measure.haar, sf.localHaarTwoSided v _ inferInstance⟩
  choose μv uμv using loc
  have dat : ∀ v ∈ S, ∃ (l : (ρ v).Y →ₗ[ℂ] ℂ) (y : (ρ v).Y), IsSmoothFunctional₂ (ρ v) l ∧ l y = 1 := fun v hv =>
    ((sco K v n (μv v) hn).2 (ρ v) (hρ v hv)).2.1
  choose! l y sm ly using dat
  let f : ∀ v, GLv (Fin n) v → ℂ := fun v => fW (ρ v) (l v) (y v)
  have fl : ∀ v ∈ S, IsLocallyConstantCompactSupport₂ (f v) ∧ CuspLoc (f v) := fun v hv => by
    obtain ⟨e, e0, h⟩ := ((sco K v n (μv v) hn).2 (ρ v) (hρ v hv)).2.2.2.2
    have := h (l v) (y v) (sm v hv)
    exact ⟨this.1, this.2.1⟩
  have f1 : ∀ v ∈ S, f v 1 = 1 := fun v hv => by
    have : (1 : GLv (Fin n) v) ∈ GLUniformizerDomain v n := (SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hn).2 (by
      rw [show SupercuspidalOrbitalVanishing.vd (1 : GLv (Fin n) v) = 0 from SupercuspidalOrbitalVanishing.detValuation_eq_iff.2 (by simp)]
      exact ⟨le_rfl, by exact_mod_cast hn⟩)
    simp only [f, fW, if_pos this, inv_one, map_one]
    exact ly v hv
  have fw : ∀ w ∈ S, ∀ g, f w g ≠ 0 → g ∈ GLUniformizerDomain w n := fun w _ g h => by_contra fun n => h (if_neg n)
  have hF := finiteTestFunction_isLocallyConstantCompactSupport sf fun w hw => (fl w hw).1
  obtain ⟨m, um⟩ : ∃ m : Measure (ArchimedeanGL₄ K n), IsTwoSidedHaarMeasure m := ⟨Measure.haar, sf.uhI _ inferInstance⟩
  obtain ⟨A, hT, A1, hA⟩ := ex_A sf m hn hc hF.2
  have cc := hT.cc sf
  let e0 : GA K (Fin n) ≃ₜ* ArchimedeanGL₄ K n × GF K n := ContinuousMulEquiv.refl _
  have c1 : Continuous fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2 := TensorTestFunction.continuous_tensorTestFunction e0 cc.1 hF.1.continuous
  have c2 : HasCompactSupport fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2 := TensorTestFunction.hasCompactSupport_tensorTestFunction e0 cc.2 hF.2
  obtain ⟨v₀, hv₀⟩ := hS
  have cu := Fg_cusp sf hv₀ (fl v₀ hv₀).2 c1 c2
  have ad := TensorTestFunction.adm_gl sf smt hn hc hD hT hF cu
  have F1 : FiniteTestFunction S f 1 = 1 := by
    have h : ∀ w ∉ S, cp w (1 : GF K n) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := fun w _ => by rw [map_one]; exact one_mem _
    simp only [FiniteTestFunction, In, map_one]
    rw [if_pos h, one_mul]
    exact Finset.prod_eq_one f1
  have k : AutomorphicKernel (Gam K n c) (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) 1 1 ≠ 0 := by
    rw [automorphicKernel_one_one_eq hn hc fw hA, F1, mul_one]; exact A1
  have op := op_ne hD fin (sf.disc hn c hc) c1 c2 ad.cusp k
  obtain ⟨Z, hZ, z, hz, hne⟩ := irr_ne (LC (AdelicUnipotentRadicals K n) hD) b.2.2.2.2.1 _ op
  obtain ⟨π, tr, rfl⟩ := (b.2.2.1 Z).1 hZ
  have ia := c1.integrable_of_hasCompactSupport (μ := μ) c2
  refine ⟨π, tr, b.2.1 π tr, fun v hv => ?_, ?_⟩
  · obtain ⟨il, φ, φ0, iφ, it⟩ := b.2.2.2.2.2.2.1 π tr v
    obtain ⟨E, e1, e2, e3, e4⟩ := ex_E sf v
    have lS := sf.lgS {v}
    obtain ⟨mS, uS⟩ : ∃ m : Measure (FiniteAdelicGLAwayFrom₂ n {v}), IsTwoSidedHaarMeasure m := ⟨Measure.haar, sf.uhS _ _ inferInstance⟩
    obtain ⟨r, r0, hm⟩ := TensorTestFunction.ex_prod E μ (m.prod mS) (μv v)
    have : NeZero r := ⟨r0⟩
    have j2 : ∀ g, TensorTestFunction.j2 E g = finitePlaceEmbeddingGL v g := fun g => by
      show E.symm (1, g) = _
      rw [e4]; exact one_mul _
    have j1 : ∀ p, TensorTestFunction.j1 E p = (p.1, p.2.1) := fun p => by
      show E.symm (p, 1) = _
      rw [e4, map_one, mul_one]
    have hs : ∀ x : GA K (Fin n), (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) x =
        (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) (TensorTestFunction.j1 E (E x).1) * f v (E x).2 := fun x => by
      simp only [j1, e1, e2]
      rw [Fg_split (f := f) hv (g := x.2) (g' := (E x).1.2.1) (fun w hw => e3 x w hw)
        (component_awayFrom_eq_one _ (Finset.mem_singleton_self v)) (f1 v hv), mul_assoc]
    have ne := loc_ne E (fac traceCalculus_holds) lGrp_GLv hm (LC (AdelicUnipotentRadicals K n) hD) hZ il.1 (adm_gl il.1) φ0 iφ
      (fun g y => by rw [j2]; exact it g y) c1 c2 (fl v hv).1 hs hz hne
    obtain ⟨e, -, h⟩ := ((sco K v n (r • μv v) hn).2 (ρ v) (hρ v hv)).2.2.2.2
    exact ((h (l v) (y v) (sm v hv)).2.2.2.2.2 _ il.1 ne).1
  · refine (b.2.2.2.2.2.2.2.1 π tr S).2 ?_
    obtain ⟨x, hx, x0, fx⟩ := fix_vec (LC (AdelicUnipotentRadicals K n) hD) hZ.1 ia hz hne
      {g | ∃ k : FiniteAdelicGLAwayFrom₂ n S, one S k = 1 ∧ g = (1, k.1)} (by
        rintro _ ⟨k, hk, rfl⟩ g
        show A (1⁻¹ * g.1) * FiniteTestFunction S f (k.1⁻¹ * g.2) = _
        rw [inv_one, one_mul, Fg_left hk])
    exact ⟨x, hx, x0, fun k hk => fx _ ⟨k, hk, rfl⟩⟩
end SimpleTraceFormula
