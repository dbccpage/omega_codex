import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedDescent.Restriction

noncomputable section

namespace PadicSections
namespace G

theorem descentImage_holds : UnramifiedSubextensionImage := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al _ al' hover _ th' hth
  refine ⟨fun y hy => mem_proL_of_mem_hcM hy, fun y hy => mem_proL_of_mem_hcM hy, ?_⟩
  have hF : ∀ g' : proLGeometricGroup ka₂ K₂ l,
      (∀ (y : AlgebraicClosure K₂) (h' : y ∈ proL ka₂ K₂ l), y ∈ hcProL ka₂ K₂ l S₂ →
        ((g' ⟨y, h'⟩ : proL ka₂ K₂ l) : AlgebraicClosure K₂) = y) ↔
      (∀ (y : AlgebraicClosure K₁) (h' : y ∈ proL ka₁ K₁ l), y ∈ hcProL ka₁ K₁ l S₁ →
        ((al' g' ⟨y, h'⟩ : proL ka₁ K₁ l) : AlgebraicClosure K₁) = y) := by
    intro g'
    constructor
    · intro hg y h' h
      have e := hover g' 1 (fun z hz' hz => by rw [hg z hz' hz]; rfl) y h' h
      rw [e, map_one]
      rfl
    · intro hg y h' h
      have hal : al (RestrictUnramifiedOffS (S := S₂) g') = 1 := by
        ext z
        have e := hover g' (RestrictUnramifiedOffS g') (fun w hw' hw => (restrictUnramifiedOffS_apply g' w hw' hw).symm) z
          (mem_proL_of_mem_hcM z.2) z.2
        rw [← e, hg z _ z.2]
        rfl
      have h1 : RestrictUnramifiedOffS (S := S₂) g' = 1 := (map_eq_one_iff al al.injective).1 hal
      have e : ((RestrictUnramifiedOffS (S := S₂) g' ⟨y, h⟩ : hcM ka₂ K₂ l S₂) : AlgebraicClosure K₂) = y := by
        rw [h1]
        rfl
      exact (restrictUnramifiedOffS_apply g' y h' h).symm.trans e
  intro x
  have c₂ : ∀ y, y ∈ hcM ka₂ K₂ l S₂ ↔ y ∈ hcProL ka₂ K₂ l S₂ :=
    fun y => IntermediateField.mem_restrictScalars _
  have c₁ : ∀ y, y ∈ hcM ka₁ K₁ l S₁ ↔ y ∈ hcProL ka₁ K₁ l S₁ :=
    fun y => IntermediateField.mem_restrictScalars _
  refine ((c₂ _).trans (mem_hcProL_iff_fixed ka₂ K₂ l S₂ x)).trans
    (Iff.trans ?_ ((c₁ _).trans (mem_hcProL_iff_fixed ka₁ K₁ l S₁ (th' x))).symm)
  constructor
  · intro hx h' hh'
    obtain ⟨g', rfl⟩ := al'.surjective h'
    rw [hth, hx g' ((hF g').2 hh')]
  · intro hx g' hg'
    apply th'.injective
    rw [← hth]
    exact hx (al' g') ((hF g').1 hg')

end G
end PadicSections

end
