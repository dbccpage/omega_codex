import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionRegularForms
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.EF.MC

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ Λ' A A' : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [CommRing Λ'] [CommRing A] [CommRing A']

theorem form_map_map (a : A →+* A') {A'' : Type} [CommRing A''] (b : A' →+* A'') {G : Type} (c : Form G ι A) : (c.map a).map b = c.map (b.comp a) := by
  simp only [Form.map]; ext i; simp

theorem regular_congr {G : Type} [Group G] [TopologicalSpace G] {f : Λ →+* A} {f' : Λ' →+* A} {r : MatRep G ι Λ} {r' : MatRep G ι Λ'} {ε : G → Λ} {ε' : G → Λ'}
    (e : ∀ g, (r' g).map f' = (r g).map f) (e' : ∀ g, f' (ε' g) = f (ε g)) (h : Regular f r ε) : Regular f' r' ε' :=
  ⟨fun v m => h.zero v (by simpa only [e] using m), fun v m => h.two v (by simpa only [e, e'] using m)⟩

theorem regular_of_det [IsLocalRing A] {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} (φ : ℤ_[p] →+* Λ) (g : K.fixingSubgroup)
    (k : ∀ u, IsUnit (f (r g - φ u • 1).det)) : Regular f r fun g => φ (fixingCyclotomicCharacter g) := by
  replace k (u) : IsUnit ((r g).map f - f (φ u) • 1).det := by
    convert k u using 1
    rw [f.map_det]; congr 1; ext i j; by_cases e : i = j <;> simp [e]
  have key (M : Matrix ι ι A) (u : IsUnit M.det) (v) (m : ∀ i, (M *ᵥ v) i ∈ nonunits A) (i) : v i ∈ nonunits A := by
    rw [← Matrix.one_mulVec v, ← M.nonsing_inv_mul u, ← Matrix.mulVec_mulVec]
    exact (maximalIdeal A).sum_mem fun j _ => Ideal.mul_mem_left _ _ (m j)
  refine ⟨fun v m => key _ (k 1) v ?_, fun v m => key _ (Matrix.isUnit_det_transpose _ (k (fixingCyclotomicCharacter g))) v ?_⟩
  · simpa only [map_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec] using m g
  · simpa only [Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] using m g

theorem regular_base [IsCNL Λ] [IsCNL A] [IsLocalRing A'] [PComplete p Λ] [Algebra Λ Λ'] [IsCNL Λ'] [PComplete p Λ'] {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} (h : AtEdge f r)
    (F : Λ' →+* A') (a : A →+* A') (e : F.comp (algebraMap Λ Λ') = a.comp f) : Regular F (r.base Λ') fun g => padicIntHom p Λ' (fixingCyclotomicCharacter g) := by
  obtain ⟨g, k⟩ := CohomologyPosition.CocycleGenerators.exists_det h
  refine regular_of_det (padicIntHom p Λ') g fun u => ?_
  have := (k (padicIntHom p Λ) u).map a
  rw [← RingHom.comp_apply, ← e, RingHom.comp_apply, RingHom.map_det] at this
  convert this using 3
  rw [← padicIntHom_unique ((algebraMap Λ Λ').comp (padicIntHom p Λ))]
  ext i j; by_cases e : i = j <;> simp [MatRep.base, MatRep.map, e]

end ArtinAllFieldsProofs.RetractionRegularForms
