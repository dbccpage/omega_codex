import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_algebraMap_eq_of_fixed_by_open₂ (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (c : ℂ_[p])
    (hcU : ∀ u ∈ U, u • c = c) : ∃ a : PadicAlgCl p, c = algebraMap (PadicAlgCl p) ℂ_[p] a := by
  have hc : IsClosed (U : Set (padicAbsGaloisGroup p)) := U.isClosed_of_isOpen hU
  have hg : (IntermediateField.fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨U, hc⟩ : ClosedSubgroup (padicAbsGaloisGroup p))
  have hfin : FiniteDimensional ℚ_[p] (IntermediateField.fixedField U) := by
    rw [← InfiniteGalois.isOpen_iff_finite, hg]
    exact hU
  let j : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  let K : IntermediateField ℚ_[p] ℂ_[p] := (IntermediateField.fixedField U).map j
  have hK : FiniteDimensional ℚ_[p] K :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap _ j).toLinearEquiv
  have hKc : IsClosed (K.toSubfield : Set ℂ_[p]) := Submodule.closed_of_finiteDimensional K.toSubmodule
  have hd : Dense {s : ℂ_[p] | IsAlgebraic K.toSubfield s} := by
    refine (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).mono ?_
    rintro _ ⟨a, rfl⟩
    have h1 : IsAlgebraic ℚ_[p] (j a) := (Algebra.IsAlgebraic.isAlgebraic a).algHom j
    exact h1.tower_top K
  obtain ⟨y, hy, hn⟩ := AbsoluteGrothendieck.GaussFields.HyodoTheorem.ax_lemma_of_dense_algebraic (p := p) K.toSubfield hKc padicComplex_norm_prime₄ hd c 0 (fun σ h1 h2 => by
    let ψ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] := { σ.toRingHom with commutes' := fun r => h2 _ (K.algebraMap_mem r) }
    let u : padicAbsGaloisGroup p := ψ.restrictNormal' (PadicAlgCl p)
    have hu : ∀ a : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] (u a) = σ (algebraMap (PadicAlgCl p) ℂ_[p] a) :=
      fun a => ψ.restrictNormal_commutes (PadicAlgCl p) a
    have hm : u ∈ U := by
      rw [← hg, IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      apply (algebraMap (PadicAlgCl p) ℂ_[p]).injective
      rw [hu]
      exact h2 _ ⟨a, ha, rfl⟩
    have hall : (fun x : ℂ_[p] => u • x) = σ :=
      UniformSpace.Completion.denseRange_coe.equalizer (galoisExtendCompletion_continuous u)
        (AddMonoidHomClass.isometry_of_norm σ h1).continuous (funext fun a => (padicAbsGalois_smul_coe u a).trans (hu a))
    rw [← congrFun hall c, hcU u hm, sub_self, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
  obtain ⟨a, -, rfl⟩ := hy
  exact ⟨a, hn⟩

end
end AbsoluteGrothendieck.TowerFormsPoints.CU
