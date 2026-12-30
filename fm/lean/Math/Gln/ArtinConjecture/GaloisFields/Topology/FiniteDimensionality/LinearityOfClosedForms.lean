import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.FiniteDimensionality
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.OnLists
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CohomologicalEigenvalue.HeckeTerms
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.InvariantCochainAlgebra
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.DeRhamListComparison ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {n : ℕ}

theorem diffAt {η : X.ValuedDifferentialForm n} (h : X.Closed0 false η) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) :
    DifferentiableAt ℝ (η · a) x :=
  ((h.smooth a).differentiableOn (by simp)).differentiableAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)

theorem closed0_zero : X.Closed0 false (0 : X.ValuedDifferentialForm n) where
  smooth a := by simp only [Pi.zero_apply]; exact contDiffOn_const
  eqv g x hx a v := by simp
  lev u hu x hx a := by simp
  scale r hr x hx a v := by simp
  basic x hx a v i hi := by simp
  closed a x hx := by
    simp only [Pi.zero_apply]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem closed0_add {η₁ η₂ : X.ValuedDifferentialForm n} (h₁ : X.Closed0 false η₁) (h₂ : X.Closed0 false η₂) :
    X.Closed0 false (η₁ + η₂) where
  smooth a := (h₁.smooth a).add (h₂.smooth a)
  eqv g x hx a v := by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, h₁.eqv g x hx a v, h₂.eqv g x hx a v, mulVec_add]
  lev u hu x hx a := by simp only [Pi.add_apply, h₁.lev u hu x hx a, h₂.lev u hu x hx a]
  scale r hr x hx a v := by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, h₁.scale r hr x hx a v, h₂.scale r hr x hx a v]
  basic x hx a v i hi := by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, h₁.basic x hx a v i hi, h₂.basic x hx a v i hi,
      add_zero]
  closed a x hx := by
    show extDeriv (fun y => η₁ y a + η₂ y a) x = 0
    rw [extDeriv_fun_add (diffAt h₁ a hx) (diffAt h₂ a hx), h₁.closed a x hx, h₂.closed a x hx, add_zero]

theorem closed0_smul (c : ℂ) {η : X.ValuedDifferentialForm n} (h : X.Closed0 false η) : X.Closed0 false (c • η) where
  smooth a := (h.smooth a).const_smul c
  eqv g x hx a v := by
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h.eqv g x hx a v, mulVec_smul]
  lev u hu x hx a := by simp only [Pi.smul_apply, h.lev u hu x hx a]
  scale r hr x hx a v := by
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h.scale r hr x hx a v]
  basic x hx a v i hi := by
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h.basic x hx a v i hi, smul_zero]
  closed a x hx := by
    have d := diffAt h a hx
    have dw : ∀ w : Fin n → X.H, DifferentiableAt ℝ (fun y => η y a w) x := fun w =>
      ((ArtinGaloisProofs.DeRhamCocycleStokes.coef_smooth X (h.smooth a) w).differentiableOn (by simp)).differentiableAt
        ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)
    refine ContinuousAlternatingMap.ext fun v => ?_
    show extDeriv (fun y => c • η y a) x v = 0
    have d' : DifferentiableAt ℝ (fun y => c • η y a) x :=
      (((h.smooth a).const_smul c).differentiableOn (by simp)).differentiableAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)
    rw [extDeriv_apply d' v]
    have h0 := congrArg (fun L => L v) (h.closed a x hx)
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h0
    rw [extDeriv_apply d v] at h0
    simp only [ContinuousAlternatingMap.smul_apply]
    have e : ∀ i : Fin (n + 1), fderiv ℝ (fun y => c • η y a (i.removeNth v)) x =
        c • fderiv ℝ (fun y => η y a (i.removeNth v)) x := fun i => fderiv_fun_const_smul (dw _) c
    simp only [e, ContinuousLinearMap.smul_apply]
    simp only [smul_comm _ c]
    rw [← Finset.smul_sum, h0, smul_zero]

theorem closed0_lin {m : ℕ} (d : Fin m → ℂ) (w : Fin m → X.ValuedDifferentialForm n) (hw : ∀ j, X.Closed0 false (w j)) :
    X.Closed0 false (∑ j, d j • w j) :=
  Finset.sum_induction _ (fun η => X.Closed0 false η) (fun _ _ h₁ h₂ => closed0_add h₁ h₂) closed0_zero
    fun j _ => closed0_smul (d j) (hw j)

theorem sInv_of {η : X.ValuedDifferentialForm n} (h : X.Closed0 false η) : IsSmoothInvariantForm X false η :=
  ⟨h.smooth, h.eqv, h.lev, h.scale, h.basic⟩

theorem dRγ_lin {m : ℕ} (d : Fin m → ℂ) (w : Fin m → X.ValuedDifferentialForm n) (hw : ∀ j a, ContDiffOn ℝ ∞ (w j · a) X.cone)
    (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    dRγ X (∑ j, d j • w j) s a = ∑ j, d j • dRγ X (w j) s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · simp only [dif_pos h, Setup.straightSimplexDeRhamMap, Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply]
    rw [integral_finsetSum]
    · simp only [integral_smul]
    · intro j _
      exact (ArtinGaloisProofs.StokesOnLists.integ (hw j) a _ (fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _) _).smul (d j)
  · simp [dif_neg h]

theorem invariantCochain_deRham_of_closed {η : X.ValuedDifferentialForm n} (h : X.Closed0 false η) : IsInvariantCochain X (dRγ X η) where
  nil := by funext a; simp [dRγ]
  left γ s a := ArtinGaloisProofs.StokesOnLists.dRγ_map (sInv_of h) γ s a
  right u hu s a := ArtinGaloisProofs.StokesOnLists.dRγ_lev (sInv_of h) hu s a

theorem cob_dRγ {η : X.ValuedDifferentialForm n} (h : X.Closed0 false η) : cob (dRγ X η) = 0 := by
  funext s; exact ArtinGaloisProofs.HeckeTermCochains.dRγ_cob h s

theorem deg_dRγ (η : X.ValuedDifferentialForm n) (s : List (GL (Fin N) K)) (hs : s.length ≠ n + 1) : dRγ X η s = 0 := by
  funext a; simp [dRγ, hs]
end
end ArtinGaloisProofs.InvariantCochainAlgebra
