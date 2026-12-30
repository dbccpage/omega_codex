import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Coefficients
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientMap
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6fC
variable {r : ℕ} {T K : Type} [NormedCommRing T] [NormedCommRing K] (L : Lr r T K)

def CoeffwiseRingHom (φ : T →+* T) (hφ : ∀ t, ‖φ t‖ ≤ ‖t‖) : K →+* K :=
  Classical.choose ((L1_holds r T K L).2.2.2 T K L φ hφ)

theorem coeff_coeffwiseMap₂ (φ : T →+* T) (hφ : ∀ t, ‖φ t‖ ≤ ‖t‖) (x : K) (j : Fin (r + 1)) (i : ℤ) :
    L.co (CoeffwiseRingHom L φ hφ x) j i = φ (L.co x j i) :=
  Classical.choose_spec ((L1_holds r T K L).2.2.2 T K L φ hφ) x j i

def CoeffwiseEquiv (ζ : T ≃+* T) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖) : K ≃+* K where
  toFun := CoeffwiseRingHom L ζ.toRingHom (fun t => show ‖ζ.toRingHom t‖ ≤ ‖t‖ from h t)
  invFun := CoeffwiseRingHom L ζ.symm.toRingHom (fun t => show ‖ζ.symm.toRingHom t‖ ≤ ‖t‖ from h' t)
  left_inv x := laurentCoeff_injective₂ L (funext fun j => funext fun i => by
    rw [coeff_coeffwiseMap₂, coeff_coeffwiseMap₂]; exact ζ.symm_apply_apply _)
  right_inv x := laurentCoeff_injective₂ L (funext fun j => funext fun i => by
    rw [coeff_coeffwiseMap₂, coeff_coeffwiseMap₂]; exact ζ.apply_symm_apply _)
  map_mul' := (CoeffwiseRingHom L ζ.toRingHom (fun t => show ‖ζ.toRingHom t‖ ≤ ‖t‖ from h t)).map_mul
  map_add' := (CoeffwiseRingHom L ζ.toRingHom (fun t => show ‖ζ.toRingHom t‖ ≤ ‖t‖ from h t)).map_add

theorem coeffwiseEquiv_co (ζ : T ≃+* T) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖) (x : K) (j : Fin (r + 1)) (i : ℤ) :
    L.co (CoeffwiseEquiv L ζ h h' x) j i = ζ (L.co x j i) :=
  coeff_coeffwiseMap₂ L ζ.toRingHom (fun t => show ‖ζ.toRingHom t‖ ≤ ‖t‖ from h t) x j i

theorem coeffwiseEquiv_symm_co (ζ : T ≃+* T) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖) (x : K) (j : Fin (r + 1))
    (i : ℤ) : L.co ((CoeffwiseEquiv L ζ h h').symm x) j i = ζ.symm (L.co x j i) :=
  coeff_coeffwiseMap₂ L ζ.symm.toRingHom (fun t => show ‖ζ.symm.toRingHom t‖ ≤ ‖t‖ from h' t) x j i

theorem coeffwiseEquiv_symm_norm (ζ : T ≃+* T) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖) (x : K) :
    ‖(CoeffwiseEquiv L ζ h h').symm x‖ ≤ ‖x‖ :=
  norm_le_of_laurentCoeff_le L (norm_nonneg _) (fun j i => by rw [coeffwiseEquiv_symm_co]; exact (h' _).trans (norm_laurentCoeff_le₂ L x j i))

theorem coeffwiseEquiv_norm (ζ : T ≃+* T) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖) (x : K) :
    ‖CoeffwiseEquiv L ζ h h' x‖ ≤ ‖x‖ :=
  norm_le_of_laurentCoeff_le L (norm_nonneg _) (fun j i => by rw [coeffwiseEquiv_co]; exact (h _).trans (norm_laurentCoeff_le₂ L x j i))

end O6fC

section O6fC2
variable {R : Type} [CommRing R]

theorem ringEquiv_map_ringInverse (E : R ≃+* R) (x : R) : E (Ring.inverse x) = Ring.inverse (E x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have : E (u : R) = ((Units.map E.toMonoidHom u : Rˣ) : R) := rfl
    rw [Ring.inverse_unit, this, Ring.inverse_unit]
    rfl
  · have hE : ¬ IsUnit (E x) := fun h => hx (by simpa using h.map E.symm)
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hE, map_zero]

theorem ringEquiv_mem_span_image (A : Subring R) (E : R ≃+* R) (hA : ∀ a ∈ A, E a ∈ A) {s : Set R} {x : R}
    (hx : x ∈ Submodule.span A s) : E x ∈ Submodule.span A (E '' s) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    have e : E (a • y) = (⟨E a, hA a a.2⟩ : A) • E y := by
      simp only [Subring.smul_def, smul_eq_mul, map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem span_image_eq_of_span_eq (A : Subring R) (E : R ≃+* R) (hA : ∀ a ∈ A, E a ∈ A) {s t : Set R}
    (h : Submodule.span A s = Submodule.span A t) : Submodule.span A (E '' s) = Submodule.span A (E '' t) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ringEquiv_mem_span_image A E hA (h ▸ Submodule.subset_span hx)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ringEquiv_mem_span_image A E hA (h.symm ▸ Submodule.subset_span hx)

end O6fC2
end PadicSections.G.LocalCurveModels
