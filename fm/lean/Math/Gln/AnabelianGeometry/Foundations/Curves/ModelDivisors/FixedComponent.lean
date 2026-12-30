import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDivisors.DegreePushforward
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

section B
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
variable {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

def IsOverGoodPlace (Q : HPlace Ω F) : Prop := ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w

theorem isOverGoodPlace_push (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {Q : HPlace Ω F}
    (hQ : IsOverGoodPlace M Q) : IsOverGoodPlace M (HPlace.push s Q) := by
  obtain ⟨w, hw, hQw⟩ := hQ
  obtain ⟨j, hj⟩ := exists_index_mem_V_iff_symm M he w.1
  exact ⟨_, gd_discTransport M he w j hj hw, ov_push_discTransport M s he w j hj Q hQw⟩

theorem model_on_add {E E' : HDiv Ω F} (h : M.IsSupportedOverGoodPoints E) (h' : M.IsSupportedOverGoodPoints E') : M.IsSupportedOverGoodPoints (E + E') := by
  intro Q hQ
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hQ
  by_cases hE : E Q = 0
  · exact h' Q (Finsupp.mem_support_iff.2 (by rw [hE, zero_add] at hQ; exact hQ))
  · exact h Q (Finsupp.mem_support_iff.2 hE)

theorem model_on_neg {E : HDiv Ω F} (h : M.IsSupportedOverGoodPoints E) : M.IsSupportedOverGoodPoints (-E) := by
  intro Q hQ
  rw [Finsupp.support_neg] at hQ
  exact h Q hQ

theorem model_on_sub {E E' : HDiv Ω F} (h : M.IsSupportedOverGoodPoints E) (h' : M.IsSupportedOverGoodPoints E') : M.IsSupportedOverGoodPoints (E - E') := by
  rw [sub_eq_add_neg]; exact model_on_add M h (model_on_neg M h')

theorem model_on_nsmul (N : ℕ) {E : HDiv Ω F} (h : M.IsSupportedOverGoodPoints E) : M.IsSupportedOverGoodPoints (N • E) := by
  intro Q hQ
  rw [Finsupp.mem_support_iff, Finsupp.smul_apply] at hQ
  refine h Q (Finsupp.mem_support_iff.2 fun h0 => hQ ?_)
  rw [h0, smul_zero]

theorem model_on_single {Q : HPlace Ω F} (hQ : IsOverGoodPlace M Q) (m : ℤ) :
    M.IsSupportedOverGoodPoints (Finsupp.single Q m) := by
  intro P hP
  have := Finsupp.support_single_subset hP
  rw [Finset.mem_singleton] at this
  subst this
  exact hQ

theorem model_on_push (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {D : HDiv Ω F}
    (hD : M.IsSupportedOverGoodPoints D) : M.IsSupportedOverGoodPoints (HDiv.push s D) := by
  intro Q hQ
  change Q ∈ (Finsupp.mapDomain (HPlace.push s) D).support at hQ
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hQ)
  exact isOverGoodPlace_push M s he (hD P hP)

theorem exists_part_ov_push_iff (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (j : Fin M.n) :
    ∃ i, ∀ P, (∃ W, M.PlaceReducesTo₂ (HPlace.push s P) ⟨j, W⟩) ↔ (∃ W, M.PlaceReducesTo₂ P ⟨i, W⟩) := by
  obtain ⟨i, hi⟩ := exists_index_mem_V_iff_symm M (preservesIntegralConstants_symm he) j
  have h1 : ∀ z, z ∈ M.V j ↔ s.σ.symm z ∈ M.V i := fun z => by
    rw [hi]; simp
  have he' : PreservesIntegralConstants b M.t s.inv.σ := preservesIntegralConstants_symm he
  refine ⟨i, fun P => ⟨fun ⟨W, hW⟩ => ?_, fun ⟨W, hW⟩ => ?_⟩⟩
  · have h2 : ∀ z, z ∈ M.V i ↔ s.inv.σ.symm z ∈ M.V (⟨j, W⟩ : M.SpecialFibrePlace).1 := fun z => by
      rw [hi]; exact Iff.rfl
    have := ov_push_discTransport M s.inv he' ⟨j, W⟩ i h2 _ hW
    rw [HPlace.inv_push] at this
    exact ⟨(DiscTransport M he' ⟨j, W⟩ i h2).2, this⟩
  · exact ⟨(DiscTransport M he ⟨i, W⟩ j h1).2, ov_push_discTransport M s he ⟨i, W⟩ j h1 P hW⟩

theorem model_dg_push_eq_zero (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {D : HDiv Ω F}
    (hD : ∀ i, M.dg D i = 0) (j : Fin M.n) : M.dg (HDiv.push s D) j = 0 := by
  obtain ⟨i, hi⟩ := exists_part_ov_push_iff M s he j
  rw [model_dg_push M s D i j hi, hD]

theorem df_mem_pm_of_same_part {Q Q' : HPlace Ω F} {w w' : M.SpecialFibrePlace} (hw : M.Gd w) (hw' : M.Gd w') (hQ : M.PlaceReducesTo₂ Q w)
    (hQ' : M.PlaceReducesTo₂ Q' w') (he : w.1 = w'.1) : df Q Q' ∈ M.SameComponentClasses :=
  AddSubgroup.subset_closure ⟨Q, Q', w, w', hw, hw', hQ, hQ', he, rfl⟩

theorem df_push_mem_pm_of_fixed_part (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {w : M.SpecialFibrePlace}
    (hfix : ∀ a, s.σ a ∈ M.V w.1 ↔ a ∈ M.V w.1) (hw : M.Gd w) {Q : HPlace Ω F} (hQ : M.PlaceReducesTo₂ Q w) :
    df (HPlace.push s Q) Q ∈ M.SameComponentClasses := by
  have hj : ∀ z, z ∈ M.V w.1 ↔ s.σ.symm z ∈ M.V w.1 := fun z => by
    rw [← hfix (s.σ.symm z), RingEquiv.apply_symm_apply]
  exact df_mem_pm_of_same_part M (gd_discTransport M he w w.1 hj hw) hw (ov_push_discTransport M s he w w.1 hj Q hQ) hQ rfl

end B
end PadicSections.G.LocalCurveModels
