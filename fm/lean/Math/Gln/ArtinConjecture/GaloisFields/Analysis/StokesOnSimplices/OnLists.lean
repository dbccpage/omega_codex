import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.GeneralForms
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CohomologicalEigenvalue.HeckeTerms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.StokesOnLists
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinSoluble ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {dual : Bool} {n : ℕ}

theorem integ {η : X.ValuedDifferentialForm n} (hs : ∀ a, ContDiffOn ℝ ∞ (η · a) X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) (w : Fin n → X.H) : IntegrableOn (fun t => η (X.pt y t) a w) (Setup.simp n) :=
  ((continuous_eval_const w).comp_continuousOn ((hs a).continuousOn.comp
    (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X y).continuousOn fun _ ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)).integrableOn_compact
      (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)

theorem dRv_act {η : X.ValuedDifferentialForm n} (hη : IsSmoothInvariantForm X dual η) (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) :
    X.straightSimplexDeRhamMap η (iK K N g * a) (fun i => X.act g (y i)) = X.ρ dual g *ᵥ X.straightSimplexDeRhamMap η a y := by
  let L : (X.δ → ℂ) →L[ℂ] (X.δ → ℂ) := LinearMap.toContinuousLinearMap (X.ρ dual g).mulVecLin
  show _ = L (∫ t in Setup.simp n, η (X.pt y t) a (fun i => y i.succ - y 0))
  rw [← L.integral_comp_comm (integ hη.smooth a y hy _)]
  refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
  show η (X.pt (fun i => X.act g (y i)) t) (iK K N g * a) (fun i => X.act g (y i.succ) - X.act g (y 0)) = _
  rw [ArtinGaloisProofs.HeckeTermCochains.pt_act, show (fun i : Fin n => X.act g (y i.succ) - X.act g (y 0)) =
    fun i => X.act g (y i.succ - y 0) from funext fun i => ((ArtinGaloisProofs.HeckeTermCochains.hermitianActionLinearMap X g).map_sub _ _).symm]
  exact hη.eqv g _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht) a _

theorem dRγ_map {η : X.ValuedDifferentialForm n} (hη : IsSmoothInvariantForm X dual η) (g : GL (Fin N) K) (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    dRγ X η (s.map (g * ·)) (iK K N g * a) = X.ρ dual g *ᵥ dRγ X η s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · rw [dif_pos h, dif_pos (by simpa using h), ← dRv_act hη g a _ fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _]
    congr 1
    funext i
    simp [ArtinGaloisProofs.HeckeTermCochains.ptγ_mul]
  · rw [dif_neg h, dif_neg (by simpa using h), mulVec_zero]

theorem dRγ_lev {η : X.ValuedDifferentialForm n} (hη : IsSmoothInvariantForm X dual η) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (s : List (GL (Fin N) K))
    (a : FiniteAdelicGeneralLinear₂ K N) : dRγ X η s (a * u) = dRγ X η s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · rw [dif_pos h, dif_pos h]
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
    simp only [hη.lev u hu _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X (fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _) ht)]
  · rw [dif_neg h, dif_neg h]

theorem dRγ_congr {w₁ w₂ : X.ValuedDifferentialForm n} (hw : ∀ a, ∀ x ∈ X.cone, w₁ x a = w₂ x a) (s : List (GL (Fin N) K))
    (a : FiniteAdelicGeneralLinear₂ K N) : dRγ X w₁ s a = dRγ X w₂ s a := by
  unfold dRγ
  by_cases h : s.length = n + 1
  · rw [dif_pos h, dif_pos h]
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun t ht => ?_
    simp only [hw a _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X (fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _) ht)]
  · rw [dif_neg h, dif_neg h]

theorem dRγ_ofFn (η : X.ValuedDifferentialForm n) (v : Fin (n + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    dRγ X η (List.ofFn v) a = X.straightSimplexDeRhamMap η a (fun i => ptγ X (v i)) := by
  unfold dRγ
  rw [dif_pos (List.length_ofFn)]
  congr 1
  funext i
  simp [-List.ofFn_succ]

theorem dRγ_stokes {β : X.ValuedDifferentialForm n} {w₁ w₂ : X.ValuedDifferentialForm (n + 1)} (hb : ∀ a, ContDiffOn ℝ ∞ (β · a) X.cone)
    (h₁ : ∀ a, ContDiffOn ℝ ∞ (w₁ · a) X.cone) (h₂ : ∀ a, ContDiffOn ℝ ∞ (w₂ · a) X.cone)
    (hd : ∀ a, ∀ x ∈ X.cone, ∀ v : Fin (n + 1) → X.H, w₁ x a v - w₂ x a v = extDeriv (β · a) x v)
    (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    cob (fun t => dRγ X β t a) s = dRγ X w₁ s a - dRγ X w₂ s a := by
  by_cases h : s.length = n + 2
  · obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn h
    rw [ArtinSoluble.Z.K.cob_ofFn]
    simp only [dRγ_ofFn]
    have hy : ∀ i, ptγ X (v i) ∈ X.cone := fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
    have hS := ArtinGalois.StokesWedgeAlexanderWhitney.stokesStraightSimplex_holds X.H (X.δ → ℂ) X.cone n (β · a) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
      ((hb a).of_le (by simp)) (fun i => ptγ X (v i))
      (convexHull_min (Set.range_subset_iff.2 hy) (ArtinGaloisProofs.DeRhamCocycleStokes.cone_convex X))
    simp only [ArtinGaloisProofs.StokesNonClosed.sign_smul]
    refine hS.trans ?_
    refine Eq.trans ?_ (integral_sub (integ h₁ a _ hy _) (integ h₂ a _ hy _))
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => ?_
    exact (hd a _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht) _).symm
  · unfold dRγ
    rw [dif_neg (by omega), dif_neg (by omega), sub_zero]
    refine (ArtinSoluble.Z.K.cob_congr fun t _ ht => dif_neg (by omega)).trans ArtinSoluble.Z.K.cob_zero

variable {E : Type} [Fintype E] [DecidableEq E] {e : E ≃ (K →+* ℂ)} {Φ : Finset E} {𝒱 : ArtinSoluble.L.Loc.Weight N}
  {k : E → ℤ} {eq : X.δ ≃ (E → 𝒱.d)}

theorem isCx_cochain_of_invariant_form (hM : Match X e Φ 𝒱 k X.U eq) {η : X.ValuedDifferentialForm n} (hη : IsSmoothInvariantForm X false η) :
    IsComplexCochain (complexTwistedRep e 𝒱 k) X.U (fun s a j => dRγ X η s a (eq.symm j)) := by
  refine ⟨?_, fun γ s a => ?_, fun u hu s a => ?_⟩
  · funext a j
    simp [dRγ]
  · have e1 : (fun j => dRγ X η (s.map (γ * ·)) (iK K N γ * a) (eq.symm j)) =
        (fun j => dRγ X η s a (eq.symm j)) ᵥ* complexTwistedRep e 𝒱 k γ⁻¹ := by
      funext j
      rw [dRγ_map hη]
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct]
      refine Fintype.sum_equiv eq _ _ fun i => ?_
      rw [hM.2.2.2.2, eq.apply_symm_apply, eq.symm_apply_apply, mul_comm]
    show (fun j => dRγ X η (s.map (γ * ·)) (iK K N γ * a) (eq.symm j)) ᵥ* _ = _
    rw [e1, vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, vecMul_one]
  · funext j
    show dRγ X η s (a * u) (eq.symm j) = _
    rw [dRγ_lev hη hu]

theorem main (hM : Match X e Φ 𝒱 k X.U eq) {w₁ w₂ : X.ValuedDifferentialForm n} (h₁ : ∀ a, ContDiffOn ℝ ∞ (w₁ · a) X.cone)
    (h₂ : ∀ a, ContDiffOn ℝ ∞ (w₂ · a) X.cone) (hc : AreCohomologousForms X false w₁ w₂) :
    Exact (IsComplexCochain (complexTwistedRep e 𝒱 k) X.U) (fun s a j => dRγ X w₁ s a (eq.symm j) - dRγ X w₂ s a (eq.symm j)) := by
  rcases hc with heq | ⟨m, rfl, β, hβ, hd⟩
  · refine ⟨0, ⟨rfl, fun γ s a => zero_vecMul _, fun u hu s a => rfl⟩, ?_⟩
    funext s a j
    rw [show (0 : AdelicCochain K N ℂ (E → 𝒱.d)) = fun _ => 0 from rfl, ArtinSoluble.Z.K.cob_zero, dRγ_congr heq, sub_self]
    rfl
  · refine ⟨_, isCx_cochain_of_invariant_form hM hβ, ?_⟩
    funext s a j
    rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]
    show cob (fun t => dRγ X β t a (eq.symm j)) s = _
    rw [← ArtinSoluble.Z.K.cob_apply (fun t => dRγ X β t a) s (eq.symm j),
      dRγ_stokes hβ.smooth h₁ h₂ (fun a x hx v => hd a x hx v) s a]
    rfl

end ArtinGaloisProofs.StokesOnLists

namespace ArtinGalois.StraightSimplexDeRham
theorem stokesList_holds : ArtinGalois.StraightSimplexDeRham.StokesList := by
  unfold ArtinGalois.StraightSimplexDeRham.StokesList
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hM _ w₁ w₂ h₁ h₂ hc
  exact ArtinGaloisProofs.StokesOnLists.main hM h₁.smooth h₂.smooth hc
end ArtinGalois.StraightSimplexDeRham
