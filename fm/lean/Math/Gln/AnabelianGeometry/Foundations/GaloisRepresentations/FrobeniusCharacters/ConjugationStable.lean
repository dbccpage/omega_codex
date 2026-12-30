import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] {l : ℕ} {D : Datum K}

theorem map_mem_sup_adjRoots (hO : OmAx l D) (m b : ℕ) (s : GK K) {x : Cl K}
    (hx : x ∈ D.Km m ⊔ adjRoots (K := K) l b) : s x ∈ D.Km m ⊔ adjRoots (K := K) l b := by
  have hmap : (D.Km m ⊔ adjRoots (K := K) l b).map (s : Cl K →ₐ[K] Cl K) ≤
      D.Km m ⊔ adjRoots (K := K) l b := by
    rw [IntermediateField.map_sup]
    apply sup_le_sup
    · have := (hO.2.2.2.2.2.2.2.1 m).2
      exact IntermediateField.normal_iff_forall_map_le'.mp inferInstance s
    · rw [adjRoots, IntermediateField.adjoin_map]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      apply IntermediateField.subset_adjoin
      simp only [Set.mem_setOf_eq] at hy ⊢
      rw [← map_pow]
      simp [hy]
  exact hmap ⟨x, hx, rfl⟩

theorem conj_mem_GLa_of_omAx (hO : OmAx l D) (m b : ℕ) (s : GK K) (g : GK K) (hg : g ∈ GLa l D m b) :
    s * g * s⁻¹ ∈ GLa l D m b := by
  rw [GLa, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  have h1 : s⁻¹ x ∈ D.Km m ⊔ adjRoots (K := K) l b := map_mem_sup_adjRoots hO m b s⁻¹ hx
  show s (g (s⁻¹ x)) = x
  rw [hg _ h1]
  show (s * s⁻¹) x = x
  rw [mul_inv_cancel]; rfl

end HE
end G
end PadicSections
