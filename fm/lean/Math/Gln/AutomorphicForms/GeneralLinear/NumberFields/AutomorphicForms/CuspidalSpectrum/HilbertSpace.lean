import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace CuspidalHilbertSpace
theorem sc2 {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsFiniteMeasure m] :
    SecondCountableTopology (Lp ℂ 2 m) :=
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  inferInstance

theorem inner_toLp {X : Type} [MeasurableSpace X] {m : Measure X} {f f' : X → ℂ} (h : MemLp f 2 m) (h' : MemLp f' 2 m) :
    ⟪h'.toLp f', h.toLp f⟫_ℂ = ∫ g, f g * conj (f' g) ∂m := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp, h'.coeFn_toLp] with x a b
  rw [a, b, RCLike.inner_apply]
end CuspidalHilbertSpace
open CuspidalHilbertSpace

theorem cuspidal_hilbert_space (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (h3 : SquareIntegrableConstantTerms n η) (h4 : CuspSpaceDictionary μ η) (h5 : CuspidalSquareIntegrableComplete n η) : St_mod μ η := by
  obtain ⟨⟨V, hV⟩, hR, hc⟩ := h5
  obtain ⟨-, hL, hA, hP⟩ := h4
  haveI := h2.1
  haveI := sc2 (m1 k n)
  have hm : ∀ w : V, MemLp w.1 2 (m1 k n) := fun w => ((hV _).1 w.2).1.2.2.2
  let J0 : V →ₗ[ℂ] Lp ℂ 2 (m1 k n) :=
    { toFun := fun w => (hm w).toLp w.1
      map_add' := fun w w' => MemLp.toLp_add (hm w) (hm w')
      map_smul' := fun c w => MemLp.toLp_const_smul c (hm w) }
  let H : Submodule ℂ (Lp ℂ 2 (m1 k n)) := LinearMap.range J0
  have cl : IsClosed (H : Set (Lp ℂ 2 (m1 k n))) := by
    convert hc using 1
    ext ξ
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, (hV _).1 w.2, (hm w).coeFn_toLp⟩
    · rintro ⟨f, hf, e⟩
      exact ⟨⟨f, (hV _).2 hf⟩, Lp.ext ((hm ⟨f, (hV _).2 hf⟩).coeFn_toLp.trans e.symm)⟩
  haveI : CompleteSpace H := cl.completeSpace_coe
  let J : V →ₗ[ℂ] H := J0.rangeRestrict
  have hs : Function.Surjective J := J0.surjective_rangeRestrict
  have hd : DenseRange J := hs.denseRange
  have hi : ∀ w w' : V, ⟪J w', J w⟫_ℂ = sc w.1 w'.1 := fun w w' => inner_toLp (hm w) (hm w')
  have hN : ∀ w : V, ‖J w‖ = (eLpNorm w.1 2 (m1 k n)).toReal := fun w => Lp.norm_toLp _ (hm w)
  have hE : ∀ w w' : V, J w = J w' ↔ w.1 =ᵐ[m1 k n] w'.1 := fun w w' =>
    Subtype.ext_iff.trans (MemLp.toLp_eq_toLp_iff (hm w) (hm w'))
  clear_value J
  let T : G k n → V →ₗ[ℂ] V := fun y =>
    { toFun := fun w => ⟨fun g => w.1 (g * y), (hV _).2 (hR _ y ((hV _).1 w.2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : ∀ y (w : V), (T y w).1 = fun g => w.1 (g * y) := fun _ _ => rfl
  clear_value T
  have TT : ∀ y y' w, T y (T y' w) = T (y * y') w := fun y y' w => Subtype.ext (by simp only [hT, mul_assoc])
  have T1 : ∀ w, T 1 w = w := fun w => Subtype.ext (by simp only [hT, mul_one])
  let E : G k n → V ≃ₗ[ℂ] V := fun y => LinearEquiv.ofLinear (T y) (T y⁻¹)
    (LinearMap.ext fun w => by rw [LinearMap.comp_apply, TT, mul_inv_cancel, T1]; rfl)
    (LinearMap.ext fun w => by rw [LinearMap.comp_apply, TT, inv_mul_cancel, T1]; rfl)
  have hn' : ∀ y w, ‖J (E y w)‖ = ‖J w‖ := fun y w => by
    show ‖J (T y w)‖ = _
    rw [hN, hN, hT, ((h3.1 _ ((hV _).1 w.2).1).2.2 y).2]
  obtain ⟨U0, hU⟩ : ∃ U0 : G k n → H ≃ₗᵢ[ℂ] H, ∀ y w, U0 y (J w) = J (T y w) :=
    ⟨fun y => (E y).extendOfIsometry J J hd hd (hn' y), fun y w => LinearEquiv.extendOfIsometry_eq _ _ _ hd hd (hn' y) w⟩
  let U : G k n →* H ≃ₗᵢ[ℂ] H := MonoidHom.mk' U0 fun a b => LinearIsometryEquiv.ext fun x => by
    obtain ⟨w, rfl⟩ := hs x
    show _ = U0 a (U0 b (J w))
    rw [hU, hU, hU, TT]
  obtain ⟨J', hJ⟩ := LinearMap.exists_extend J
  have mem : ∀ {f}, IsL2Cusp μ η f → f ∈ V := fun h => (hV _).2 ((hL _).1 h)
  have hJ : ∀ f (h : IsL2Cusp μ η f), J' f = J ⟨f, mem h⟩ := fun f h => by rw [← hJ]; rfl
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, U, J', ⟨V, fun f => (hV f).trans (hL f).symm⟩, fun ξ => ?_,
    fun f f' h h' => ?_, fun f f' h h' => ?_, fun f y h => ?_⟩
  · obtain ⟨w, rfl⟩ := hs ξ
    exact ⟨w.1, (hL _).2 ((hV _).1 w.2), hJ _ ((hL _).2 ((hV _).1 w.2))⟩
  · rw [hJ f h, hJ f' h', hE, hA]
    refine ⟨fun e => ?_, fun e => h2.2.1.ae_le e⟩
    have := (h3.1 _ ((hV _).1 (V.sub_mem (mem h) (mem h'))).1).2.1 (by
      filter_upwards [e] with g hg
      exact sub_eq_zero.2 hg)
    filter_upwards [this] with g hg
    exact sub_eq_zero.1 hg
  · rw [hJ f h, hJ f' h', hi, hP _ _ ((hL _).1 h).1 ((hL _).1 h').1]
  · have h' := (hL _).2 (hR f y ((hL _).1 h))
    refine ⟨h', ?_⟩
    rw [hJ f h, hJ _ h']
    exact (hU y _).trans (congrArg J (Subtype.ext (hT y _)))
end GeneralLinearForms.Spectrum
