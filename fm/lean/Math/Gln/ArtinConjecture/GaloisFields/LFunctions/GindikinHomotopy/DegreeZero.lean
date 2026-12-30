import Gln.ArtinConjecture.GaloisFields.LFunctions.GindikinHomotopy.KernelIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralGindikinTerm
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem hm_smul_add_smul (a b : ℝ) (x y : Fin N → Fin N → ℝ) : hm (a • x + b • y) = (a : ℂ) • hm x + (b : ℂ) • hm y := by
  ext i j
  simp only [hm, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
  push_cast
  ring

theorem cone_convex : Convex ℝ X.cone := by
  intro x hx y hy a b ha hb hab σ
  have e : hm ((a • x + b • y) σ) = (a : ℂ) • hm (x σ) + (b : ℂ) • hm (y σ) := hm_smul_add_smul a b (x σ) (y σ)
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy σ
  · exact ((hx σ).smul (by exact_mod_cast ha')).add_posSemidef ((hy σ).posSemidef.smul (by exact_mod_cast hb))

theorem const0 (η : X.ValuedDifferentialForm 0) (hη : X.Closed false η) (a : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) :
    η x' a = η x a := by
  have hop := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  refine (cone_convex X).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun y => η y a)
    ((hη.smooth a).differentiableOn (by simp)) (fun y hy => ?_) hx' hx
  rw [fderivWithin_of_isOpen hop hy]
  have hda : DifferentiableAt ℝ (fun y => η y a) y :=
    ((hη.smooth a).differentiableOn (by simp)).differentiableAt (hop.mem_nhds hy)
  ext1 w
  ext1 u
  have h0 := hη.closed a y hy
  have h1 : extDeriv (fun y => η y a) y (fun _ => w) = 0 := by rw [h0]; rfl
  rw [extDeriv_apply hda, Fin.sum_univ_one] at h1
  have hu : u = Fin.removeNth 0 (fun _ : Fin 1 => w) := funext fun i => Fin.elim0 i
  rw [hu]
  simp only [Fin.val_zero, pow_zero, one_smul, fderiv_continuousAlternatingMap_apply_const_apply hda] at h1
  simpa using h1

theorem hom0 {n : ℕ} (η : X.ValuedDifferentialForm n) (hn : n = 0) (hη : X.Closed false η) (s : ℂ) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin n → X.H) : coneKernelIntegral X s (pr2 X η) x a v = coneKernelIntegral X s (pr1 X η) x a v := by
  subst hn
  unfold coneKernelIntegral
  refine setIntegral_congr_fun (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet fun x' hx' => ?_
  have hpr : ∀ w : Fin 0 → X.H × X.H, pr2 X η x x' a w = pr1 X η x x' a w := fun w => by
    simp only [pr1, pr2]
    rw [const0 X η hη a hx hx']
    congr 1
    exact Subsingleton.elim _ _
  simp only [hpr]

def SegmentHomotopyStokesFormula : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : ArtinGalois.Z.Setup K N), ∃ r : ℝ, ∀ η, X.Closed false η →
  ∀ s : ℂ, r < s.re → ∀ m (h : m + 1 = X.q), ∃ β : X.ValuedDifferentialForm m, X.Eqv false β ∧ ∀ x ∈ X.cone, ∀ a v,
    coneKernelIntegral X s (pr2 X η) x a v - coneKernelIntegral X s (pr1 X η) x a v = extDeriv (β · a) x fun i => v (i.cast h)

def KernelScalarSplit : Prop := SegmentHomotopyStokesFormula → GindikinIntegrable → ArtinGalois.Z.S3b

theorem kernelScalarSplit_holds : KernelScalarSplit := by
  intro hHom hGI hSchurLemmaGindikinIntegral hKZ K _ _ N X
  obtain ⟨r1, h1⟩ := hSchurLemmaGindikinIntegral hKZ K N X
  obtain ⟨r2, h2⟩ := hGI K N X
  obtain ⟨r3, h3⟩ := hHom K N X
  refine ⟨max r1 (max r2 r3), fun η hη s hs A _ hA => ?_⟩
  have hs1 : r1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs2 : r2 < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
  have hs3 : r3 < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
  have key : ∀ x ∈ X.cone, ∀ a v, A x a v = coneKernelIntegral X s (pr2 X η) x a v := fun x hx a v => hA x hx a v
  have g1 : ∀ x ∈ X.cone, ∀ a v, coneKernelIntegral X s (pr1 X η) x a v = X.gam s • η x a v := fun x hx a v =>
    kint_pr1_eq_gam_smul X s η x a v (h1 s hs1 x hx) (h2 s hs2 x hx)
  refine ⟨fun hq x hx a => ?_, fun m h => ?_⟩
  · ext1 v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply]
    rw [key x hx a v, hom0 X η hq hη s hx a v, g1 x hx a v, sub_self]; rfl
  · obtain ⟨β, hβ, hd⟩ := h3 η hη s hs3 m h
    refine ⟨β, hβ, fun x hx a v => ?_⟩
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply]
    rw [key x hx a v, ← g1 x hx a v, hd x hx a v]
end ArtinGaloisProofs.KernelIntegralGindikinTerm
