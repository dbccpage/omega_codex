import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.BaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open CategoryTheory ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Cx ArtinAllFields.EF.Sh IsLocalRing
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W}

namespace ArtinAllFieldsProofs.ComplexesToMatrices

omit [Algebra ℤ_[p] W] [IsCoef p W] in
theorem isAE_comp {A : Type} [CommRing A] (f : 𝔯.Λ →+* A) : FactorsThroughGerm (f.comp 𝔯.x) := by
  intro a ha
  obtain ⟨_, g, -, hker⟩ := 𝔯.lim.ker
  have h0 : 𝔯.x a = 0 := (hker a).2 fun _ => ha.mono fun i hi => by simp [hi]
  simp [h0]

theorem exists_rankAt_stageProduct (P : Step C 𝔯 n M) {A : Type} [CommRing A] (f : 𝔯.Λ →+* A) :
    ∃ rk : ℤ →₀ ℕ, ∀ i, ∃ k, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id A)
      (((p : A) * (f.comp 𝔯.x) P.y.disc) ^ k • 𝟙 ((ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).cx.obj (stageProductComplex P ⊥))) i (rk i) := by
  obtain ⟨c, hc⟩ := P.slope
  exact Num.perf_bcx_of_isSlope C.D P.ok (isAE_comp f) (Or.inl rfl) P.nb P.wild (IsTest.isTower C.D P.test) hc

end ArtinAllFieldsProofs.ComplexesToMatrices
