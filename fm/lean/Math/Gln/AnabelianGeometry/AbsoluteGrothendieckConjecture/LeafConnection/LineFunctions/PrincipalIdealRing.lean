import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Products
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Main

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineFunctions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC]

theorem n2_hasSubst (Z : Fin 1 → PowerSeries CC) (hZ : PowerSeries.constantCoeff (Z 0) = 0) :
    MvPowerSeries.HasSubst (fun i : Fin 1 => (inV i (Z i) : PS 0 CC)) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  unfold inV
  exact PowerSeries.constantCoeff_subst_eq_zero (by simp) _ hZ

theorem n2_pid (io : ℂ_[p] →+* CC) {h : ℕ} (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (r : Fin 1 → ℝ)
    (hL : Lin io β) (hG : Gen β r) (O : Subring (PS 0 CC)) (hO : ∀ f, f ∈ O ↔ f ∈ HolomorphicFunctions β r) :
    IsPrincipalIdealRing O := by
  obtain ⟨Z, C, θ, hZ, -, -, hup, hdown, -⟩ := ClosedDiscInduction.oneVariableClosedDisc_holds p CC io h β r hL hG
  have hs := n2_hasSubst Z hZ
  have hpid := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraOneVarPrincipalIdealDomain_thm CC).2
  let φ0 : PS 0 CC →+* PS 0 CC := (MvPowerSeries.substAlgHom hs).toRingHom
  have hφ0 : ∀ g, φ0 g = sb Z g := fun g => MvPowerSeries.substAlgHom_apply hs g
  let φ : tateAlgebraEqualRadius CC 1 1 →+* O := (φ0.comp (tateAlgebraEqualRadius CC 1 1).subtype).codRestrict O fun g => by
    obtain ⟨K, -, hK⟩ := Le_of_restr (r := fun _ : Fin (0 + 1) => (1 : ℝ)) (g := g.1) g.2
    rw [hO]
    exact ⟨_, by simpa [hφ0] using hdown _ K hK⟩
  refine IsPrincipalIdealRing.of_surjective φ fun f => ?_
  obtain ⟨K, hK⟩ := (hO f.1).1 f.2
  obtain ⟨g, hg, hf⟩ := hup f.1 (max K 0) (le_max_right _ _) (HLe_mono hK (le_max_left _ _))
  exact ⟨⟨g, hg.1⟩, Subtype.ext (by simpa [φ, hφ0] using hf.symm)⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineFunctions
