import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Defs
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section RDGl
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem single_place_eq_of_eq (M : GaussModel b F) (w : M.SpecialFibrePlace) {i : Fin M.n} {W : HPlace κ (M.Fb i)} (h : w = ⟨i, W⟩) :
    (Pi.single w.1 (Finsupp.single w.2 1) : ∀ j, HDiv κ (M.Fb j)) = Pi.single i (Finsupp.single W 1) := by
  subst h; rfl
theorem placeReduction_of_good (h2 : M2) (M : GaussModel b F) {Q : HPlace Ω F} {i : Fin M.n} {W : HPlace κ (M.Fb i)}
    (hg : M.Gd ⟨i, W⟩) (hQ : M.PlaceReducesTo₂ Q ⟨i, W⟩) : PlaceReduction M Q = Pi.single i (Finsupp.single W 1) := by
  have hex : ∃ w : M.SpecialFibrePlace, M.Gd w ∧ M.PlaceReducesTo₂ Q w := ⟨⟨i, W⟩, hg, hQ⟩
  unfold PlaceReduction
  rw [dif_pos hex]
  apply single_place_eq_of_eq
  have hs : M.SameChartValues ⟨i, W⟩ hex.choose := (((h2 l Ω κ F b M).2.2 ⟨i, W⟩).2.1 Q hex.choose hQ).1 hex.choose_spec.2
  exact hg.1 _ hs
theorem divisorReductionHom_single (M : GaussModel b F) (Q : HPlace Ω F) (n : ℤ) :
    DivisorReductionHom M (Finsupp.single Q n) = n • PlaceReduction M Q := by
  unfold DivisorReductionHom; rw [Finsupp.liftAddHom_apply_single]; simp [zmultiplesHom_apply]
def PartwiseClassMap (M : GaussModel b F) : (∀ i, HDiv κ (M.Fb i)) →+ ∀ i, Pic κ (M.Fb i) where
  toFun D i := QuotientAddGroup.mk (D i)
  map_zero' := by funext i; exact QuotientAddGroup.mk_zero _
  map_add' D E := by funext i; exact QuotientAddGroup.mk_add _ _ _
theorem partwiseClassMap_apply (M : GaussModel b F) (D : ∀ i, HDiv κ (M.Fb i)) (i : Fin M.n) :
    PartwiseClassMap M D i = QuotientAddGroup.mk (D i) := rfl
theorem partwiseClassMap_single (M : GaussModel b F) (i : Fin M.n) (X : HDiv κ (M.Fb i)) :
    PartwiseClassMap M (Pi.single i X) = Pi.single i (QuotientAddGroup.mk X : Pic κ (M.Fb i)) := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [partwiseClassMap_apply, Pi.single_eq_same, Pi.single_eq_same]
  · rw [partwiseClassMap_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, QuotientAddGroup.mk_zero]
theorem map_goodDifferenceDivisors_mk (M : GaussModel b F) : (GoodDifferenceDivisors M).map (QuotientAddGroup.mk' (Prin Ω F)) = M.SameComponentClasses := by
  unfold GoodDifferenceDivisors GaussModel.SameComponentClasses
  rw [AddMonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨D, ⟨Q, Q', w, w', h1, h2, h3, h4, h5, rfl⟩, rfl⟩
    exact ⟨Q, Q', w, w', h1, h2, h3, h4, h5, rfl⟩
  · rintro ⟨Q, Q', w, w', h1, h2, h3, h4, h5, rfl⟩
    exact ⟨_, ⟨Q, Q', w, w', h1, h2, h3, h4, h5, rfl⟩, rfl⟩
end RDGl
theorem reductionOfClasses_of_relations_of_kernel (h2 : M2) (hA : PrincipalReducesToPrincipal) (hB : DivisorReductionKernel) : ReductionOfClasses := by
  intro l _ Ω κ F _ _ _ _ b M
  obtain ⟨c, hc⟩ := hB l Ω κ F b M
  let G := GoodDifferenceDivisors M
  let ψ : G →+ ∀ i, Pic κ (M.Fb i) := (PartwiseClassMap M).comp ((DivisorReductionHom M).comp G.subtype)
  have hmem : ∀ D : G, (QuotientAddGroup.mk D.1 : Pic Ω F) ∈ M.SameComponentClasses := fun D => by
    rw [← map_goodDifferenceDivisors_mk M]; exact ⟨D.1, D.2, rfl⟩
  let π : G →+ M.SameComponentClasses := AddMonoidHom.codRestrict ((QuotientAddGroup.mk' (Prin Ω F)).comp G.subtype) M.SameComponentClasses hmem
  have hπ : ∀ D : G, (π D).1 = QuotientAddGroup.mk D.1 := fun D => rfl
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    rw [← map_goodDifferenceDivisors_mk M] at hx
    obtain ⟨D, hD, rfl⟩ := hx
    exact ⟨⟨D, hD⟩, rfl⟩
  have hker : π.ker ≤ ψ.ker := by
    intro D hD
    rw [AddMonoidHom.mem_ker] at hD ⊢
    have h0 : (QuotientAddGroup.mk D.1 : Pic Ω F) = 0 := by rw [← hπ, hD]; rfl
    have hP : D.1 ∈ Prin Ω F := (QuotientAddGroup.eq_zero_iff _).1 h0
    have hA' := hA l Ω κ F b M D.1 D.2 hP
    funext i
    exact (QuotientAddGroup.eq_zero_iff _).2 (hA' i)
  let e := QuotientAddGroup.quotientKerEquivOfSurjective π hsurj
  let ρ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i) := (QuotientAddGroup.lift π.ker ψ hker).comp e.symm.toAddMonoidHom
  have hρ : ∀ D : G, ρ (π D) = ψ D := by
    intro D
    have he : e.symm (π D) = (QuotientAddGroup.mk D : G ⧸ π.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    show QuotientAddGroup.lift π.ker ψ hker (e.symm (π D)) = ψ D
    rw [he]; rfl
  refine ⟨ρ, c, ?_, ?_⟩
  · intro Q Q' i W W' h hg hg' hQ hQ'
    have hD : Finsupp.single Q 1 - Finsupp.single Q' 1 ∈ G :=
      AddSubgroup.subset_closure ⟨Q, Q', ⟨i, W⟩, ⟨i, W'⟩, hg, hg', hQ, hQ', rfl, rfl⟩
    have hx : (⟨df Q Q', h⟩ : M.SameComponentClasses) = π ⟨_, hD⟩ := rfl
    have hψ : ψ ⟨_, hD⟩ = PartwiseClassMap M (DivisorReductionHom M (Finsupp.single Q 1 - Finsupp.single Q' 1)) := rfl
    rw [hx, hρ, hψ, map_sub, divisorReductionHom_single, divisorReductionHom_single, one_smul, one_smul, placeReduction_of_good h2 M hg hQ,
      placeReduction_of_good h2 M hg' hQ', ← Pi.single_sub, partwiseClassMap_single]
    rfl
  · intro k τ σ f x hRa hGk hfr hx0
    obtain ⟨D, rfl⟩ := hsurj x
    have h0 : ψ D = 0 := by rw [← hρ]; exact hx0
    have hP : ∀ i, DivisorReductionHom M D.1 i ∈ Prin κ (M.Fb i) := fun i =>
      (QuotientAddGroup.eq_zero_iff _).1 (congrFun h0 i)
    exact hc k τ σ f D.1 D.2 hP hRa hGk hfr
end PadicSections.G.LocalCurveModels
