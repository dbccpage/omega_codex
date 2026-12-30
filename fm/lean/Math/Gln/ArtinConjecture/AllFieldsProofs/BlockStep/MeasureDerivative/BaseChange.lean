import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.MeasureDerivativeBaseChange
open ArtinSoluble Iwasawa ArtinAllFields
variable {p : ℕ} [Fact p.Prime] {Λ O G : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing O] [CA.IsCNL O] [PComplete p O]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

omit [Fact p.Prime] [CA.IsCNL Λ] [PComplete p Λ] [CA.IsCNL O] [PComplete p O] in
theorem integral_mapCoeff (a : Λ →+* O) (μ : Iwasawa Λ G) (l : LocallyConstant G ℤ) :
    integral (mapCoeff G a μ) l = a (integral μ l) :=
  integral_map a.toAddMonoidHom (fun U g => coeff_proj_mapCoeff a μ U g) l

theorem isLetter_deriv (η : G →* Multiplicative (ZMod p)) :
    CyclicPatchedModules.IsLetter fun c => (η c).toAdd.val • of Λ c := by
  let : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
  have : IsFiniteZpModule p (Multiplicative (ZMod p)) := IsFiniteZpModule.of_isPGroup fun x => ⟨1, by
    rw [pow_one]
    exact congrArg Multiplicative.ofAdd (ZModModule.char_nsmul_eq_zero p x.toAdd)⟩
  have : CA.IsCNL (Iwasawa Λ G) := {}
  have hc : Continuous η := IsFiniteZpModule.continuous η
  have h := (CyclicPatchedModules.isLetter_padicIntHom_comp (p := p) (Λ := Iwasawa Λ G)
    ((continuous_of_discreteTopology (f := fun x : Multiplicative (ZMod p) => ((x.toAdd.val : ℕ) : ℤ_[p]))).comp hc)).mul
    (CyclicPatchedModules.isLetter_of (Λ := Λ))
  convert h using 1
  funext c
  simp [nsmul_eq_mul, -ZMod.natCast_val]

theorem mapCoeff_integ (a : Λ →+* O) [IsLocalHom a] (η : G →* Multiplicative (ZMod p)) (μ : Iwasawa Λ G) :
    mapCoeff G a (CyclicPatchedModules.integ (mapCoeff G (algebraMap Λ _) μ) fun c => (η c).toAdd.val • of Λ c) =
      CyclicPatchedModules.integ (mapCoeff G (algebraMap O _) (mapCoeff G a μ)) fun c => (η c).toAdd.val • of O c := by
  have : CA.IsCNL (Iwasawa Λ G) := {}
  have : CA.IsCNL (Iwasawa O G) := {}
  rw [← (isLetter_deriv η).integ_map _ (mapCoeff G a)]
  congr 1
  · refine ext_coeff fun U g => ?_
    simp
  · funext c
    simp [-ZMod.natCast_val]

end ArtinAllFieldsProofs.MeasureDerivativeBaseChange
