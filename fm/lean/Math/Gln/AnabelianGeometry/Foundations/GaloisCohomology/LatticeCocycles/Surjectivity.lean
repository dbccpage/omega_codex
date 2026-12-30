import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.GeometricCocycle
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Main
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.FreeOnGenerators
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.AdicModules

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections

open G G.AffineCurveCorrespondences B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

theorem cocycleComparisonOnto_holds : G.AffineCurveCorrespondences.CocycleComparisonOnto := by
  intro p l _ _ hpl ka K _ _ _ _ _ hfun X a hX L _ _ _ S rs hC hT m _ _ W hW _ O _ _ _ _ _ j P _ hj ρ hcomp y hy
  obtain ⟨hc, hR, hfunL, halg, -, hSgd, hrs, hker, hsurj, -, hok⟩ := hC
  obtain ⟨hhyp, -, -⟩ := hok a hX
  have hp : p.Prime := Fact.out
  have hcl : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hl0 : ((l : ℕ) : kF (K := K) p) ≠ 0 := by
    intro h
    have h2 : (((l : ℕ) : kF (K := K) p) : HE.Cl K) = 0 := by rw [h]; rfl
    push_cast at h2
    have := (CharP.cast_eq_zero_iff (HE.Cl K) p l).mp h2
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp this)
  obtain ⟨hPL, d, x, hx⟩ := PadicSections.G.TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds (kF (K := K) p) L (HE.Cl K) l S
    (FrobeniusFixedConstants.isAlgClosed_constantField hp hcl) (FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hcl) hfunL inferInstance halg hl0 hhyp
    (ContinuousCocyclesMain.s_ne hp hcl hX.2.2.2.2 hc hR hSgd)
  choose gs hgs using fun i => hsurj (x i)
  have hb' : ∀ i, (gs i).1 ∈ HE.barPart (K := K) p X.G := fun i =>
    GeometricPartFixesCompositum.mem_geometricPart_of_fixes_compositum hc hrs (gs i) (fun r => by rw [hgs]; exact (x i).commutes r)
  have hσ := fun c => LatticeRepSmall.rho_small hT.1 hW.1 j hj P ρ hcomp c
  haveI : IsNoetherianRing O := inferInstance
  haveI : ∀ c, Finite (Module.Dual O (m → O) ⧸ ApproximateCocycles.J O (Module.Dual O (m → O)) l c) :=
    fun c => AdicFiniteModuleBasics.finite_quot l O (Module.Dual O (m → O)) c
  have hH := AdicFiniteModuleBasics.hausdorff l O (Module.Dual O (m → O))
  have hP := AdicFiniteModuleBasics.precomplete l O (Module.Dual O (m → O))
  have hzex : ∀ q : Fin d × m, ∃ z : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S → Module.Dual O (m → O),
      z ∈ CurveTraceFormula.Z1 ρ ∧ ∀ b, z (x b) = if b = q.1 then (LinearMap.proj q.2 : (m → O) →ₗ[O] O) else 0 := by
    intro q
    obtain ⟨z, hz1, hz2, hz3⟩ := CocyclesFreeOnGenerators.exists_cocycle_eq_on_generators l hPL hx (CurveTraceFormula.dualRep ρ) hσ hH hP
      (fun b => if b = q.1 then (LinearMap.proj q.2 : (m → O) →ₗ[O] O) else 0)
    exact ⟨z, ⟨hz1, hz2⟩, hz3⟩
  choose zz hzz hzx using hzex
  let cf : Fin d × m → EllAdicAlgClosure l := fun q => ((P⁻¹).val.mulVec (y (gs q.1))) q.2
  let Y : X.G → m → EllAdicAlgClosure l := y - ∑ q, cf q • GeometricLatticeCocycle.zh hR hrs j P (zz q)
  have hY : Y ∈ GeometricCocycles p l X W := Submodule.sub_mem _ hy (Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (GeometricLatticeCocycle.geometricCocycle_mem hR hrs j P hker hT.2 hj hcomp (hzz q)))
  have hYg : ∀ g, Y g = y g - ∑ q, cf q • GeometricLatticeCocycle.zh hR hrs j P (zz q) g := by
    intro g
    show y g - (∑ q, cf q • GeometricLatticeCocycle.zh hR hrs j P (zz q)) g = _
    rw [Finset.sum_apply]
    rfl
  have hY0 : ∀ b, Y (gs b) = 0 := by
    intro b
    have hzb : ∀ q : Fin d × m, GeometricLatticeCocycle.zh hR hrs j P (zz q) (gs b) =
        if b = q.1 then (fun i => P.val i q.2) else 0 := by
      intro q
      rw [GeometricLatticeCocycle.geometricCocycle_apply_of hR hrs j P (zz q) (gs b) (hb' b) (x b) (hgs b), hzx q b]
      split_ifs
      · exact LatticeFormProjection.latticeFormVector_proj j P q.2
      · exact LatticeFormProjection.latticeFormVector_zero j P
    have key : ∑ q : Fin d × m, cf q • (if b = q.1 then (fun i => P.val i q.2) else 0) = y (gs b) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b (fun a _ hab => by simp [Ne.symm hab])
        (fun h => absurd (Finset.mem_univ b) h)]
      dsimp only
      simp only [eq_self_iff_true, if_true]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cf]
      have e1 : (P.val.mulVec ((P⁻¹).val.mulVec (y (gs b)))) i = y (gs b) i := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rw [← e1]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hYg]
    simp only [hzb]
    rw [key, sub_self]
  have hYz := fun g => CocycleVanishing.z_zero hc hR hrs hker hT.1 x hx.1 gs hgs hb' (⟨Y, hY⟩ : GeometricCocycles p l X W) hY0 g
  let e := (Fintype.equivFin (Fin d × m)).symm
  refine ⟨Fintype.card (Fin d × m), fun i => cf (e i), fun i => ⟨zz (e i), hzz (e i)⟩, ?_⟩
  intro g σ hg hgσ
  have h1 : y g - ∑ q, cf q • GeometricLatticeCocycle.zh hR hrs j P (zz q) g = 0 := by
    rw [← hYg]; exact hYz g
  rw [sub_eq_zero] at h1
  rw [h1, Finset.sum_congr rfl fun q _ => by rw [GeometricLatticeCocycle.geometricCocycle_apply_of hR hrs j P (zz q) g hg σ hgσ]]
  exact (e.sum_comp (fun q => cf q • LatticeFormVector j P (zz q σ))).symm

end PadicSections
