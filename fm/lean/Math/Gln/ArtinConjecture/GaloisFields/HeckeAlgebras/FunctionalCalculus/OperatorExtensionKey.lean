import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.TranslationInvarianceKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem l2_add (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {u u' : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') :
    Z.L2 Sg (u + u') :=
  ⟨hu.1.add hu'.1, fun γ g => by simp [hu.2.1 γ g, hu'.2.1 γ g],
    fun v hv x hx g => by simp [hu.2.2.1 v hv x hx g, hu'.2.2.1 v hv x hx g], hu.2.2.2.add hu'.2.2.2⟩

theorem l2_smul (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (a : ℂ) {u : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) : Z.L2 Sg (a • u) :=
  ⟨hu.1.const_smul a, fun γ g => by simp [hu.2.1 γ g], fun v hv x hx g => by simp [hu.2.2.1 v hv x hx g],
    hu.2.2.2.const_smul a⟩

theorem l2_zero (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : Z.L2 Sg 0 :=
  ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ _ => rfl, MemLp.zero⟩

def SphericalL2Submodule (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : Submodule ℂ (FundamentalDomainL2 Z) where
  carrier := SphericalL2Set Z Sg
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
    exact ⟨u + u', l2_add Z Sg hu hu', MemLp.toLp_add _ _⟩
  zero_mem' := ⟨0, l2_zero Z Sg, MemLp.toLp_zero _⟩
  smul_mem' := by
    rintro a _ ⟨u, hu, rfl⟩
    exact ⟨a • u, l2_smul Z Sg a hu, MemLp.toLp_const_smul _ _⟩

theorem ext_op (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (F : (RamanujanSelberg.G k r → ℂ) → RamanujanSelberg.G k r → ℂ)
    (hF : ∀ u, Z.L2 Sg u → Z.L2 Sg (F u))
    (hadd : ∀ u u', Z.L2 Sg u → Z.L2 Sg u' → F (u + u') = F u + F u')
    (hsmul : ∀ (a : ℂ) u, Z.L2 Sg u → F (a • u) = a • F u) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ u, Z.L2 Sg u → eLpNorm (F u) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal C * eLpNorm u 2 (Z.μ.restrict Z.D)) :
    ∃ T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z, ∀ u (hu : Z.L2 Sg u), T (hu.2.2.2.toLp u) = (hF u hu).2.2.2.toLp (F u) := by
  have hrep : ∀ s : SphericalL2Submodule Z Sg, ∃ u, ∃ hu : Z.L2 Sg u, hu.2.2.2.toLp u = s := fun s => s.2
  choose U hU hUe using hrep
  let L : SphericalL2Submodule Z Sg →ₗ[ℂ] FundamentalDomainL2 Z :=
    { toFun := fun s => (hF (U s) (hU s)).2.2.2.toLp (F (U s))
      map_add' := fun s s' => by
        have e : U (s + s') = U s + U s' := l2_inj Z Sg (hU _) (l2_add Z Sg (hU s) (hU s')) (by
          rw [hUe]; show (s : FundamentalDomainL2 Z) + s' = _; rw [← hUe s, ← hUe s']; exact (MemLp.toLp_add _ _).symm)
        show _ = (hF (U s) (hU s)).2.2.2.toLp (F (U s)) + (hF (U s') (hU s')).2.2.2.toLp (F (U s'))
        rw [← MemLp.toLp_add]
        exact toLp_congr _ _ (by rw [e, hadd _ _ (hU s) (hU s')])
      map_smul' := fun a s => by
        have e : U (a • s) = a • U s := l2_inj Z Sg (hU _) (l2_smul Z Sg a (hU s)) (by
          rw [hUe]; show a • (s : FundamentalDomainL2 Z) = _; rw [← hUe s]; exact (MemLp.toLp_const_smul _ _).symm)
        show _ = a • (hF (U s) (hU s)).2.2.2.toLp (F (U s))
        rw [← MemLp.toLp_const_smul]
        exact toLp_congr _ _ (by rw [e, hsmul _ _ (hU s)]) }
  have hLb : ∀ s, ‖L s‖ ≤ C * ‖s‖ := by
    intro s
    show ‖(hF (U s) (hU s)).2.2.2.toLp (F (U s))‖ ≤ C * ‖(s : FundamentalDomainL2 Z)‖
    rw [← hUe s, Lp.norm_toLp, Lp.norm_toLp]
    have h1 := hC (U s) (hU s)
    have h2 : ENNReal.ofReal C * eLpNorm (U s) 2 (Z.μ.restrict Z.D) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hU s).2.2.2.eLpNorm_ne_top
    calc (eLpNorm (F (U s)) 2 (Z.μ.restrict Z.D)).toReal
        ≤ (ENNReal.ofReal C * eLpNorm (U s) 2 (Z.μ.restrict Z.D)).toReal := ENNReal.toReal_mono h2 h1
      _ = C * (eLpNorm (U s) 2 (Z.μ.restrict Z.D)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
  let Lc := L.mkContinuous C hLb
  have hle : (SphericalL2Set Z Sg : Set (FundamentalDomainL2 Z)) ⊆ (ClosedSpan₂ (SphericalL2Set Z Sg) : Set (FundamentalDomainL2 Z)) := subset_K _
  let e0 : SphericalL2Submodule Z Sg →ₗ[ℂ] ClosedSpan₂ (SphericalL2Set Z Sg) := Submodule.inclusion (p := SphericalL2Submodule Z Sg) hle
  let e : SphericalL2Submodule Z Sg →L[ℂ] ClosedSpan₂ (SphericalL2Set Z Sg) := e0.mkContinuous 1 (fun x => by rw [one_mul]; exact le_of_eq rfl)
  have hiso : Isometry e := Isometry.of_dist_eq (fun x y => rfl)
  have hdense : DenseRange e := by
    show DenseRange (Set.inclusion hle)
    refine (denseRange_inclusion_iff hle).2 ?_
    intro x hx
    have hx' : x ∈ closure (Submodule.span ℂ (SphericalL2Set Z Sg) : Set (FundamentalDomainL2 Z)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hx
    have hsp : (Submodule.span ℂ (SphericalL2Set Z Sg) : Set (FundamentalDomainL2 Z)) = SphericalL2Set Z Sg := by
      have := Submodule.span_eq (SphericalL2Submodule Z Sg)
      exact congrArg (fun p : Submodule ℂ (FundamentalDomainL2 Z) => (p : Set (FundamentalDomainL2 Z))) this
    rwa [hsp] at hx'
  refine ⟨(Lc.extend e).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).orthogonalProjection, fun u hu => ?_⟩
  have hs : hu.2.2.2.toLp u ∈ SphericalL2Submodule Z Sg := ⟨u, hu, rfl⟩
  have hP : (ClosedSpan₂ (SphericalL2Set Z Sg)).orthogonalProjection (hu.2.2.2.toLp u) = e ⟨_, hs⟩ :=
    Submodule.orthogonalProjection_mem_subspace_eq_self (⟨_, hle hs⟩ : ClosedSpan₂ (SphericalL2Set Z Sg))
  rw [ContinuousLinearMap.comp_apply, hP, ContinuousLinearMap.extend_eq _ hdense hiso.isUniformInducing]
  show (hF (U ⟨_, hs⟩) (hU _)).2.2.2.toLp (F (U ⟨_, hs⟩)) = _
  have e1 : U ⟨_, hs⟩ = u := l2_inj Z Sg (hU _) hu (hUe _)
  exact toLp_congr _ _ (by rw [e1])

end ArtinGaloisProofs.ClosedSpanOperatorsKey
