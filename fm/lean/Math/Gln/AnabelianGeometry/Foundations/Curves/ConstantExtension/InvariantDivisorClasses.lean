import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.UniqueEffectiveDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.DivisorPushforward

noncomputable section

namespace PadicSections
namespace G

open B UltralimitFunctionField

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem divisor_push_inv_push₂ (s : ConstantPreservingAut₃ KK F) (E : HDiv KK F) :
    HDiv.push s.inv (HDiv.push s E) = E := by
  ext V
  rw [← HPlace.inv_push s V, HDiv.push_apply, HDiv.push_apply, HPlace.inv_push]

theorem invariantDivisorClasses_of_constantExtension (hC1 : C1 k1 KK F1 F) (hC3 : C3 k1 KK F1 F) : C4 k1 KK F1 F := by
  classical
  intro hM hk hK e he D hfin
  have hM' := hM
  obtain ⟨hk1c, hKc, hF1, hF, -, -⟩ := hM'
  have := hk1c
  have := hKc
  obtain ⟨⟨g, hg⟩, hu, hdiv, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base KK F hF
  obtain ⟨-, -, -, -, hinf, -, -⟩ := PadicSections.V.CBaseT_base k1 F1 hF1
  obtain ⟨x0⟩ : Nonempty (HPlace k1 F1) := by infer_instance
  set P := e x0 with hPdef
  obtain ⟨m, E, hE0, hEP, huniq⟩ := exists_unique_effective_in_class hu hdiv hg D P (hdeg P)
  have hinj := placeOver_injective he
  let S : Set (HDiv KK F) := {E' | ∃ σ, ∃ hσ : σ ∈ GG KK F1 F, E' = HDiv.push (constantPreservingAutOfGalois σ hσ) E}
  have hpushP : ∀ σ (hσ : σ ∈ GG KK F1 F),
      HDiv.push (constantPreservingAutOfGalois σ hσ) (Finsupp.single P m) = Finsupp.single P m := by
    intro σ hσ
    show Finsupp.mapDomain _ _ = _
    rw [Finsupp.mapDomain_single]
    congr 1
    exact galoisActPlace_apply_of_over hC1 hM e he σ hσ x0
  have hcls : ∀ σ (hσ : σ ∈ GG KK F1 F),
      (QuotientAddGroup.mk (HDiv.push (constantPreservingAutOfGalois σ hσ) E) : Pic KK F) =
        QuotientAddGroup.mk (D.mapDomain (galoisActPlace σ hσ)) + QuotientAddGroup.mk (Finsupp.single P m) := by
    intro σ hσ
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem, mapDomain_galoisActPlace_eq_push, ← hpushP σ hσ,
      ← map_add, ← map_sub]
    exact push_mem_Prin _ hEP
  have hS : S.Finite := by
    apply Set.Finite.of_finite_image (f := fun E' => (QuotientAddGroup.mk E' : Pic KK F))
    · apply (hfin.image (fun c => c + QuotientAddGroup.mk (Finsupp.single P m))).subset
      rintro _ ⟨E', ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨_, ⟨σ, hσ, rfl⟩, (hcls σ hσ).symm⟩
    · rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ h
      have h1 := QuotientAddGroup.eq_iff_sub_mem.1 h
      have h2 : HDiv.push (constantPreservingAutOfGalois τ hτ).inv (HDiv.push (constantPreservingAutOfGalois σ hσ) E) = E := by
        apply huniq _ (divisor_push_nonneg₂ _ (divisor_push_nonneg₂ _ hE0))
        have := push_mem_Prin (constantPreservingAutOfGalois τ hτ).inv h1
        rwa [map_sub, divisor_push_inv_push₂] at this
      rw [← divisor_push_push_inv₃ (constantPreservingAutOfGalois τ hτ) (HDiv.push (constantPreservingAutOfGalois σ hσ) E), h2]
  have hT : (⋃ E' ∈ S, (E'.support : Set (HPlace KK F))).Finite :=
    hS.biUnion fun E' _ => E'.support.finite_toSet
  have hsupp : (E.support : Set (HPlace KK F)) ⊆ Set.range e := by
    intro V hV
    have hV' : E V ≠ 0 := Finsupp.mem_support_iff.1 hV
    have hnoff : ¬ Off (F1 := F1) V := by
      intro hoff
      obtain ⟨htr, hcard⟩ := hC3 hM hk hK
      have hsub : {W : HPlace KK F | Off (F1 := F1) W} ⊆
          ⋃ E' ∈ S, (E'.support : Set (HPlace KK F)) := by
        intro W hW
        obtain ⟨σ, hσ, hσW⟩ := htr V W hoff hW
        simp only [Set.mem_iUnion]
        refine ⟨HDiv.push (constantPreservingAutOfGalois σ hσ) E, ⟨σ, hσ, rfl⟩, ?_⟩
        rw [Finset.mem_coe, Finsupp.mem_support_iff, ← hσW, ← push_eq_galoisActPlace, HDiv.push_apply]
        exact hV'
      rcases hcard with hinf' | hemp
      · exact hinf' (hT.subset hsub)
      · have : V ∈ {W : HPlace KK F | Off (F1 := F1) W} := hoff
        rw [hemp] at this
        exact this
    rcases (hC1 hM).2 V with hoff | ⟨x, hx⟩
    · exact absurd hoff hnoff
    · exact ⟨x, ((hC1 hM).1 x).unique (he x) hx⟩
  refine ⟨Finsupp.comapDomain e E hinj.injOn - Finsupp.single x0 m, ?_⟩
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_comapDomain e hinj E hsupp, Finsupp.mapDomain_single]
  have : D - (E - Finsupp.single (e x0) m) = -(E - (D + Finsupp.single P m)) := by
    rw [hPdef]
    abel
  rw [this]
  exact neg_mem hEP

end G
end PadicSections
