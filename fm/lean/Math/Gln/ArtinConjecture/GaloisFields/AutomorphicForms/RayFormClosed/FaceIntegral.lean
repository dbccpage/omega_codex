import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.DerivativeUnderIntegral
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma pt_act {m : ℕ} (g : GL (Fin N) K) (y : Fin (m + 1) → X.H) (t : Fin m → ℝ) :
    X.pt (fun i => X.act g (y i)) t = X.act g (X.pt y t) := by
  simp only [Setup.pt, ← congruenceActionLinear_apply, map_add, map_sum, map_smul, map_sub]

section core
variable {q' : ℕ} {n : ℕ} (Ωf : FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) → HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (n + 1 + q')]→L[ℝ] ℂ)
  (hs : ∀ a v', ContDiffOn ℝ ∞ (Ωf a v') (O2 X))
  (hadd : ∀ a v₁ v₂ p W, p ∈ O2 X → Ωf a (v₁ + v₂) p W = Ωf a v₁ p W + Ωf a v₂ p W)
  (hsmul : ∀ a (c : ℂ) v₁ p W, p ∈ O2 X → Ωf a (c • v₁) p W = c * Ωf a v₁ p W)
  {x : X.H} (hx : x ∈ X.cone) (U : Fin (q' + 1) → X.H)

def FaceInt (a : FiniteAdelicGeneralLinear₂ K N) (v' : X.δ → ℂ) (y : Fin (n + 1) → X.H) : ℂ :=
  ∫ t in Setup.simp n, Ωf a v' (X.pt y t, x) (ConcatenatedVectors U (fun i => (y i.succ - y 0, (0 : X.H))))

def FaceIntegralVector (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H) : X.δ → ℂ := fun s => FaceInt X Ωf (x := x) U a (Pi.single s 1) y

include hs hx in
lemma face_cont (a : FiniteAdelicGeneralLinear₂ K N) (v' : X.δ → ℂ) (y : Fin (n + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) :
    IntegrableOn (fun t => Ωf a v' (X.pt y t, x) (ConcatenatedVectors U (fun i => (y i.succ - y 0, (0 : X.H)))))
      (Setup.simp n) := by
  refine ContinuousOn.integrableOn_compact (simp_compact n) ?_
  have hpt : Continuous fun t : Fin n → ℝ => X.pt y t :=
    continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
  have h1 := (ContinuousAlternatingMap.apply ℝ (HermitianPairSpace X) ℂ (ConcatenatedVectors U (fun i => (y i.succ - y 0, (0 : X.H))))).continuous.comp_continuousOn
    ((hs a v').continuousOn.comp (hpt.continuousOn.prodMk continuousOn_const)
      fun t ht => (show (X.pt y t, x) ∈ O2 X from ⟨pt_mem X y hy t ht, hx⟩))
  exact h1

include hs hadd hsmul hx in
lemma face_lin (a : FiniteAdelicGeneralLinear₂ K N) (v' : X.δ → ℂ) (y : Fin (n + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) :
    FaceInt X Ωf (x := x) U a v' y = FaceIntegralVector X Ωf (x := x) U a y ⬝ᵥ v' := by
  have hp : ∀ t ∈ Setup.simp n, (X.pt y t, x) ∈ O2 X := fun t ht => ⟨pt_mem X y hy t ht, hx⟩
  let L : (X.δ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v' => FaceInt X Ωf (x := x) U a v' y
      map_add' := fun v₁ v₂ => by
        simp only [FaceInt]
        rw [← integral_add (face_cont X Ωf hs hx U a v₁ y hy) (face_cont X Ωf hs hx U a v₂ y hy)]
        exact setIntegral_congr_fun (simp_compact _).measurableSet fun t ht => hadd _ _ _ _ _ (hp t ht)
      map_smul' := fun c v₁ => by
        simp only [FaceInt, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact setIntegral_congr_fun (simp_compact _).measurableSet fun t ht => hsmul _ _ _ _ _ (hp t ht) }
  have hL := LinearMap.pi_apply_eq_sum_univ L v'
  change L v' = _
  rw [hL, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (fun j => if s = j then (1 : ℂ) else 0) = Pi.single s 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [e, smul_eq_mul, mul_comm]
  rfl

end core

end ArtinGaloisProofs.RayFormClosedness
