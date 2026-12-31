import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.LinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_algebraMap_eq_of_fixed_by_open (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (z : ℂ_[p])
    (hz : ∀ σ ∈ U, σ • z = z) : ∃ s : Qb p, algebraMap (Qb p) ℂ_[p] s = z := by
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 (hU.mem_nhds U.one_mem)
  let j : Qb p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] (Qb p) ℂ_[p]
  let K : IntermediateField ℚ_[p] ℂ_[p] := E.map j
  have hK : FiniteDimensional ℚ_[p] K := (IntermediateField.equivMap E j).toLinearEquiv.finiteDimensional
  have hKc : IsClosed (K.toSubfield : Set ℂ_[p]) :=
    haveI : FiniteDimensional ℚ_[p] K.toSubalgebra.toSubmodule := hK
    Submodule.closed_of_finiteDimensional (𝕜 := ℚ_[p]) K.toSubalgebra.toSubmodule
  have hd : DenseRange (algebraMap (Qb p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  have hdense : Dense {s : ℂ_[p] | IsAlgebraic K.toSubfield s} := by
    refine hd.mono ?_
    rintro _ ⟨a, rfl⟩
    have h1 : IsAlgebraic ℚ_[p] (algebraMap (Qb p) ℂ_[p] a) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a).algebraMap
    exact h1.tower_top K
  have hp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  obtain ⟨y, hy, hn⟩ := ax_lemma_of_dense_algebraic (p := p) K.toSubfield hKc hp hdense z 0 fun σ h1 h2 => by
    let σ' : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p] := { σ with commutes' := fun q => h2 _ (K.algebraMap_mem q) }
    let τ : padicAbsGaloisGroup p := σ'.restrictNormal (Qb p)
    have h3 : ∀ a : Qb p, algebraMap (Qb p) ℂ_[p] (τ a) = σ (algebraMap (Qb p) ℂ_[p] a) :=
      fun a => σ'.restrictNormal_commutes (Qb p) a
    have h4 : τ ∈ U := hsub ((IntermediateField.mem_fixingSubgroup_iff E τ).2 fun a ha =>
      (algebraMap (Qb p) ℂ_[p]).injective ((h3 a).trans (h2 _ ⟨a, ha, rfl⟩)))
    have h5 : (fun y : ℂ_[p] => τ • y) = σ :=
      hd.equalizer (galoisExtendCompletion_continuous τ) (AddMonoidHomClass.isometry_of_norm σ h1).continuous
        (funext fun a => (algebraMap_galois_apply_eq_smul τ a).symm.trans (h3 a))
    rw [← congrFun h5 z, hz τ h4, sub_self, norm_zero]
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
  obtain ⟨a, -, ha⟩ := hy
  exact ⟨a, ha.trans hn.symm⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
