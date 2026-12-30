import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.Divisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem isDivOf_divisorCongr (e : F ≃ₐ[K] F') {f : F} {D : HDiv K F}
    (h : IsDivOf K F f D) : IsDivOf K F' (e f) (DivisorCongr e D) := by
  intro V' t' ht
  obtain ⟨V, rfl⟩ := (PlaceCongr e).surjective V'
  obtain ⟨t, rfl⟩ := e.surjective t'
  change IsUnif (PlaceMapAlgEquiv e V) (e t) at ht
  change _ = _ ^ (DivisorCongr e D (PlaceMapAlgEquiv e V))
  rw [divisorCongr_apply]
  exact (placeMap_valuation_eq_zpow_iff e V f t (D V)).2 (h V t ((isUnif_placeMapAlgEquiv_iff e V t).1 ht))

theorem divisorCongr_mem_Prin (e : F ≃ₐ[K] F') {D : HDiv K F} (h : D ∈ Prin K F) :
    DivisorCongr e D ∈ Prin K F' := by
  obtain ⟨f, hf, hD⟩ := h
  exact ⟨e f, by simpa using hf, isDivOf_divisorCongr e hD⟩

theorem divisorCongr_mem_Prin_iff (e : F ≃ₐ[K] F') (D : HDiv K F) :
    DivisorCongr e D ∈ Prin K F' ↔ D ∈ Prin K F := by
  refine ⟨fun h => ?_, divisorCongr_mem_Prin e⟩
  have := divisorCongr_mem_Prin e.symm h
  rwa [divisorCongr_symm] at this

theorem div0_iff (e : F ≃ₐ[K] F') (D : HDiv K F) :
    DivisorCongr e D ∈ DegreeZeroDivisors K F' ↔ D ∈ DegreeZeroDivisors K F := by
  unfold DegreeZeroDivisors
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  change HDiv.deg _ = 0 ↔ HDiv.deg _ = 0
  rw [deg_divisorCongr]

theorem inL_divisorCongr (e : F ≃ₐ[K] F') {f : F} {D : HDiv K F}
    (h : InL D f) : InL (DivisorCongr e D) (e f) := by
  intro V' t' ht
  obtain ⟨V, rfl⟩ := (PlaceCongr e).surjective V'
  obtain ⟨t, rfl⟩ := e.surjective t'
  change IsUnif (PlaceMapAlgEquiv e V) (e t) at ht
  change _ ≤ _ ^ (-(DivisorCongr e D (PlaceMapAlgEquiv e V)))
  rw [divisorCongr_apply]
  exact (placeMap_valuation_le_zpow_iff e V f t (-(D V))).2 (h V t ((isUnif_placeMapAlgEquiv_iff e V t).1 ht))

theorem inL_divisorCongr_iff (e : F ≃ₐ[K] F') (D : HDiv K F) (g : F') :
    InL (DivisorCongr e D) g ↔ InL D (e.symm g) := by
  constructor
  · intro h
    have := inL_divisorCongr e.symm h
    rwa [divisorCongr_symm] at this
  · intro h
    simpa using inL_divisorCongr e h

theorem riemannRochSpace_map_algEquiv (e : F ≃ₐ[K] F') (D : HDiv K F) :
    LSp (DivisorCongr e D) = (LSp D).map e.toLinearMap := by
  unfold LSp
  rw [Submodule.map_span]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_image, inL_divisorCongr_iff]
  constructor
  · intro h; exact ⟨e.symm g, h, by simp⟩
  · rintro ⟨f, hf, rfl⟩; simpa using hf

def RiemannRochSpaceEquiv (e : F ≃ₐ[K] F') (D : HDiv K F) :
    LSp D ≃ₗ[K] LSp (DivisorCongr e D) :=
  (Submodule.equivMapOfInjective e.toLinearMap e.injective (LSp D)).trans
    (LinearEquiv.ofEq _ _ (riemannRochSpace_map_algEquiv e D).symm)

theorem isGenus_of_algEquiv (e : F ≃ₐ[K] F') {g : ℤ} (h : IsGenus K F g) :
    IsGenus K F' g := by
  refine ⟨fun D' => ?_, ?_⟩
  · obtain ⟨D, rfl⟩ : ∃ D, DivisorCongr e D = D' :=
      ⟨DivisorCongr e.symm D', symm_div e D'⟩
    obtain ⟨h1, h2⟩ := h.1 D
    have hl := RiemannRochSpaceEquiv e D
    refine ⟨LinearEquiv.finiteDimensional hl, ?_⟩
    rw [deg_divisorCongr, ← LinearEquiv.finrank_eq hl]
    exact h2
  · obtain ⟨D, hD⟩ := h.2
    refine ⟨DivisorCongr e D, ?_⟩
    rw [deg_divisorCongr, ← LinearEquiv.finrank_eq (RiemannRochSpaceEquiv e D)]
    exact hD

end G
end PadicSections
