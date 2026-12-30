import Gln.ArtinConjecture.GaloisFields.LFunctions.GindikinHomotopy.Primitive
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralGindikinTerm
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem smul_cone {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) : r • x ∈ X.cone := by
  intro σ
  have e : hm ((r • x) σ) = (r : ℂ) • hm (x σ) := by
    have := hm_smul_add_smul r 0 (x σ) (x σ)
    simpa using this
  rw [e]
  exact (hx σ).smul (by exact_mod_cast hr)

theorem kernelIntegrand_sub (s : ℂ) {n : ℕ} (o1 o2 : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ) (x : X.H)
    (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin n → X.H) (x' : X.H) :
    kernelIntegrand X s (fun x x' a W => o1 x x' a W - o2 x x' a W) x a v x' = kernelIntegrand X s o1 x a v x' - kernelIntegrand X s o2 x a v x' := by
  simp only [kernelIntegrand, Matrix.mulVec_sub, smul_sub, Finset.sum_sub_distrib]

theorem kernelIntegrand_congr (s : ℂ) {n : ℕ} (o1 o2 : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ) (x : X.H)
    (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin n → X.H) (x' : X.H) (h : ∀ W, o1 x x' a W = o2 x x' a W) :
    kernelIntegrand X s o1 x a v x' = kernelIntegrand X s o2 x a v x' := by
  unfold kernelIntegrand
  simp only [h]

theorem pr1_int (s : ℂ) {n : ℕ} (η : X.ValuedDifferentialForm n) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin n → X.H)
    (hI : ∀ a b, IntegrableOn (fun x' => ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det * X.Q x x' 1 a b) X.cone) :
    IntegrableOn (kernelIntegrand X s (pr1 X η) x a v) X.cone := by
  have hne : (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  set g : X.H → ℂ := fun x' => ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det with hg
  have hpt : ∀ x', kernelIntegrand X s (pr1 X η) x a v x' = fun b => ∑ c, g x' * X.Q x x' 1 b c * η x a v c := by
    intro x'
    unfold kernelIntegrand
    rw [permutation_sum_pullback_fst X η x x' a v]
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, hg]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp
  have hfun : kernelIntegrand X s (pr1 X η) x a v = fun x' => fun b => ∑ c, g x' * X.Q x x' 1 b c * η x a v c := funext hpt
  rw [IntegrableOn, hfun]
  exact Integrable.of_eval fun b => integrable_finsetSum _ fun c _ => (hI b c).mul_const _

end

theorem kernelWedgeFibreStokes_of_leibniz (hB1 : KernelWedgeLeibnizPointwise) (hSt : StokesCP) : KernelWedgeFibreStokes := by
  intro _ hGa hKB K _ _ N X M
  obtain ⟨P, r1, hP⟩ := hB1 hKB hGa K N X M
  obtain ⟨r2, hr2⟩ := hSt hGa K N X P
  refine ⟨max r1 r2, fun s hs m Ω hsm hGr a x hx v => ?_⟩
  obtain ⟨hint, c, hc, G, hG1, hGb, hid⟩ := hP s (lt_of_le_of_lt (le_max_left _ _) hs) m Ω hsm hGr a x hx v
  refine ⟨hint, ?_⟩
  have hz : ∀ j, IntegrableOn (fun x' => fderiv ℝ (G j) x' (X.e j)) X.cone ∧
      ∫ x' in X.cone, fderiv ℝ (G j) x' (X.e j) = 0 :=
    fun j => hr2 s.re c (lt_of_le_of_lt (le_max_right _ _) hs) hc (G j) (hG1 j) (hGb j) (X.e j)
  have hmeas : MeasurableSet X.cone := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet
  rw [kernel_integral_eq_integral_kernelIntegrand, setIntegral_congr_fun hmeas (fun x' hx' => hid x' hx'),
    integral_sub hint (integrable_finsetSum _ fun j _ => (hz j).1), integral_finsetSum _ fun j _ => (hz j).1]
  simp only [fun j => (hz j).2, Finset.sum_const_zero, sub_zero]

theorem segmentHomotopyStokesFormula_of_fibreStokes (hGI : GindikinIntegrableOfGamma) (hH : SegmentHomotopyFormula) (hS : SegmentHomotopyEquivariant) (hG : SegmentHomotopyGrowth) (hKB : KerBdS) (hFA : FibreIntegralDifferentiation) (hFB : KernelWedgeFibreStokes)
    (hK : KernelIntegralEquivariant) (hT : ArtinGalois.Z.DifferentialFormLemmas)
    (hE : ArtinGalois.Z.EtaGr2) (hGa : ArtinGalois.Z.GamInt) : SegmentHomotopyStokesFormula := by
  intro K _ _ N X
  obtain ⟨M, hM⟩ := hG hE K N X (X.q - 1)
  obtain ⟨r1, hr1⟩ := hFA hT hGa hKB K N X M
  obtain ⟨r2, hr2⟩ := hFB hT hGa hKB K N X M
  obtain ⟨r3, hr3⟩ := hGI hGa K N X
  refine ⟨max r1 (max r2 r3), fun η₀ hη₀ s hs m h₀ => ?_⟩
  have hs1 : r1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs2 : r2 < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
  have hs3 : r3 < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
  obtain rfl : m = X.q - 1 := by omega
  have hmeas : MeasurableSet X.cone := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet
  suffices H : ∀ n (h : X.q - 1 + 1 = n) (η : X.ValuedDifferentialForm n), X.Closed false η → ∃ β : X.ValuedDifferentialForm (X.q - 1), X.Eqv false β ∧
      ∀ x ∈ X.cone, ∀ a v, coneKernelIntegral X s (pr2 X η) x a v - coneKernelIntegral X s (pr1 X η) x a v = extDeriv (β · a) x fun i => v (i.cast h)
    from H X.q h₀ η₀ hη₀
  intro n h η hη
  subst h
  have hE2 := hS K N X (X.q - 1) η hη
  have hsm := hH hT K N X (X.q - 1) η hη
  have hGr := hM η hη
  choose B hBs hBk hBd using hr1 s hs1 (X.q - 1) (segΩ X η) (fun a => (hsm a).1) hGr
  have hF := hr2 s hs2 (X.q - 1) (segΩ X η) (fun a => (hsm a).1) hGr
  have hKin := hK K N X s (X.q - 1) (segΩ X η) hE2
  refine ⟨fun x a => (-1 : ℝ) • B a x, ⟨fun a => (hBs a).const_smul (-1 : ℝ), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g x hx a v
    simp only [ContinuousAlternatingMap.smul_apply]
    rw [hBk _ _ (ArtinGaloisProofs.z6quo.act_cone X g hx), hBk _ _ hx, (hKin x hx a v).1 g, Matrix.mulVec_smul]
  · intro u hu x hx a
    ext1 v
    simp only [ContinuousAlternatingMap.smul_apply]
    rw [hBk _ _ hx, hBk _ _ hx, (hKin x hx a v).2.1 u hu]
  · intro r hr x hx a v
    simp only [ContinuousAlternatingMap.smul_apply]
    rw [hBk _ _ (smul_cone X hr hx), hBk _ _ hx, (hKin x hx a v).2.2.1 r hr]
  · intro x hx a v i hvi
    simp only [ContinuousAlternatingMap.smul_apply]
    rw [hBk _ _ hx, (hKin x hx a v).2.2.2 i hvi, smul_zero]
  · intro x hx a v
    have hcast : (fun i : Fin (X.q - 1 + 1) => v (i.cast rfl)) = v := funext fun i => rfl
    have hfun : (fun y => (fun x a => (-1 : ℝ) • B a x) y a) = (-1 : ℝ) • B a := rfl
    rw [hcast, hfun, extDeriv_smul, ContinuousAlternatingMap.smul_apply, hBd a x hx v, (hF a x hx v).2]
    have hint := (hF a x hx v).1
    have hI1 : IntegrableOn (kernelIntegrand X s (pr1 X η) x a v) X.cone := pr1_int X s η x a v (hr3 s hs3 x hx)
    have hpt : Set.EqOn (kernelIntegrand X s (raw X (dΩ X (segΩ X η))) x a v)
        (fun x' => kernelIntegrand X s (pr1 X η) x a v x' - kernelIntegrand X s (pr2 X η) x a v x') X.cone := by
      intro x' hx'
      show _ = kernelIntegrand X s (pr1 X η) x a v x' - kernelIntegrand X s (pr2 X η) x a v x'
      rw [← kernelIntegrand_sub]
      refine kernelIntegrand_congr X s _ _ x a v x' fun W => ?_
      show extDeriv (segΩ X η a) (x, x') W = _
      rw [(hsm a).2 (x, x') ⟨hx, hx'⟩ W]
      rfl
    have hI2 : IntegrableOn (kernelIntegrand X s (pr2 X η) x a v) X.cone := by
      refine (hI1.sub hint).congr_fun (fun x' hx' => ?_) hmeas
      show kernelIntegrand X s (pr1 X η) x a v x' - kernelIntegrand X s (raw X (dΩ X (segΩ X η))) x a v x' = kernelIntegrand X s (pr2 X η) x a v x'
      rw [hpt hx']
      simp only [sub_sub_cancel]
    rw [kernel_integral_eq_integral_kernelIntegrand, kernel_integral_eq_integral_kernelIntegrand, kernel_integral_eq_integral_kernelIntegrand, setIntegral_congr_fun hmeas hpt, integral_sub hI1 hI2, neg_one_smul, neg_sub]

theorem homotopyFormulaOfDerivativeGrowth_split (hGI : GindikinIntegrableOfGamma) (hH : SegmentHomotopyFormula) (hS : SegmentHomotopyEquivariant) (hG : SegmentHomotopyGrowth) (hKB : KerBdS) (hFA : FibreIntegralDifferentiation) (hB1 : KernelWedgeLeibnizPointwise)
    (hSt : StokesCP) (hK : KernelIntegralEquivariant) : ArtinGalois.Z.HomotopyFormulaOfDerivativeGrowth :=
  fun hT hE hGa => kernelScalarSplit_holds (segmentHomotopyStokesFormula_of_fibreStokes hGI hH hS hG hKB hFA (kernelWedgeFibreStokes_of_leibniz hB1 hSt) hK hT hE hGa) (hGI hGa)

end ArtinGaloisProofs.KernelIntegralGindikinTerm
