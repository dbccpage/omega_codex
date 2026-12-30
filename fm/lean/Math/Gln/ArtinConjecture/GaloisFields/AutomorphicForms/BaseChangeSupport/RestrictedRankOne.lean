import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeSupport.RankOneSum
open NumberField Filter Matrix
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SphericalBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction

section res
variable {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : RamanujanSelberg.Pl k} {w : RamanujanSelberg.Pl k'}
  {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem res_of (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over) {μ : BaseChangeAndInduction.Chr (ptV k v)}
    {U1 : LocalCorrespondence.WD (LocalCorrespondence.lf v) 1} {U2 : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1} (h1 : ∀ g, U1.ρ g 0 0 = μ (a _ g))
    (h2 : ∀ g, U2.ρ g 0 0 = BaseChangeAndInduction.cN h w μ (a _ g)) : LocalCorrespondence.WD.IsRes e U1 U2 := by
  refine ⟨1, by simp [ArtinGaloisProofs.F8B_tor.nil_one], fun w' u hu => ?_⟩
  have key := (ArtinGaloisProofs.l3b.comp_norm_iff_artin L e he μ (BaseChangeAndInduction.cN h w μ)).2 rfl w' u hu
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Units.val_one, Matrix.mul_one, Matrix.one_mul]
  rw [h2, h1]
  exact key

theorem res_chi (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over) {μ : BaseChangeAndInduction.Chr (ptV k v)}
    (hμ : Continuous μ) {U2 : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1} (h2 : ∀ g, U2.ρ g 0 0 = BaseChangeAndInduction.cN h w μ (a _ g)) :
    ∃ χ : LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, LocalCorrespondence.WD.IsRes e χ U2 := by
  obtain ⟨σ, hσ, -⟩ := ArtinGaloisProofs.F8B_tor.chr_cc v μ hμ
  refine ⟨r _ 1 σ, res_of L e he (fun g => ?_) h2⟩
  have := L.2.2.cc _ 1 σ μ hσ g
  rw [Matrix.det_unique] at this
  exact this

theorem chr_of_res (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over) {χ : LocalCorrespondence.WD (LocalCorrespondence.lf v) 1}
    {U2 : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1} (hres : LocalCorrespondence.WD.IsRes e χ U2) {μ2 : BaseChangeAndInduction.Chr (ptV k' w)}
    (h2 : ∀ g, U2.ρ g 0 0 = μ2 (a _ g)) : ∃ ν : BaseChangeAndInduction.Chr (ptV k v), Continuous ν ∧ μ2 = BaseChangeAndInduction.cN h w ν := by
  obtain ⟨σ, hσ⟩ := L.2.2.surj _ 1 χ
  obtain ⟨ν, hν, -, -, hcc⟩ := ArtinGaloisProofs.l3b.one_of σ
  have hscχ : ∀ u, χ.ρ u 0 0 = ν (a _ u) := fun u => ArtinGaloisProofs.l3b.par_chr L hσ hcc u
  obtain ⟨X, -, hX⟩ := hres
  have x0 : X.val 0 0 ≠ 0 := fun c => by
    have := congrFun (congrFun X.mul_inv 0) 0
    simp [Matrix.mul_apply, c] at this
  refine ⟨ν, hν, (ArtinGaloisProofs.l3b.comp_norm_iff_artin L e he ν μ2).1 fun w' u hu => ?_⟩
  have := congrFun (congrFun (hX w' u hu) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue] at this
  rw [← h2, ← hscχ]
  exact mul_right_cancel₀ x0 (by rw [this, mul_comm])
end res

theorem isobaricSupport_singleton₆ {k : Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) :
    isobaricSupport {AutomorphicTensorProduct.cf π hn} v = LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v) := by
  rw [AutomorphicTensorProduct.isobaricSupport, Multiset.singleton_bind]

end ArtinGaloisProofs.SphericalBaseChange
