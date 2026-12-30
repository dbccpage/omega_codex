import Gln.AbelianVarieties.ThetaFunctions.Galois.Restriction
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.ProjectiveMap

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five AnalyticThetaSeries.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ ThetaGeometricPoints.AdditiveValuedPoints B (e.comp (algebraMap M Qb))} {σ : RingAut ℂ}
namespace PeriodLatticeBasis

open AnalyticThetaSeries.K.ThetaTorsionValues
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem mem_standardLattice_iff_exists_lat : a ∈ StandardLattice₂ g ↔ ∃ l, lat l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' lat fun _ _ => lat_add _ _).range.closure_eq a :)

noncomputable def bs (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem basis_mem_standardLattice (i) : bs g i ∈ StandardLattice₂ g := by
  rcases i with i | i
  · exact mem_standardLattice_iff_exists_lat.2 ⟨(Pi.single i 1, 0), by rw [lat_single_zero]; ext j <;> simp [bs]⟩
  · exact mem_standardLattice_iff_exists_lat.2 ⟨(0, Pi.single i 1), by rw [lat_zero_single]; ext j <;> simp [bs]⟩

theorem standardLattice_le_of_basis_mem {G : AddSubgroup (V (Fin g))} (h : ∀ i, bs g i ∈ G) : StandardLattice₂ g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_standardLattice_iff_exists_lat.1 ha
  rw [← (bs g).sum_repr (lat l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [bs, lat, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [bs, lat, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem conjugatesPointMorphism_iff (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ConjugatesPointMorphism j σ a a' ↔ ThetaGeometricPoints.AdditiveValuedPoints.map B _ (ringAut_comp_embedding_eq_of_fixed hσ) (j a) = j a' :=
  ⟨fun k => ThetaGeometricPoints.AdditiveValuedPoints.ext k, fun k => congrArg ThetaGeometricPoints.AdditiveValuedPoints.mor k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def sb (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [sym_add_left, mul_add])
    (fun _ _ _ => by rw [sym_smul_left, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [sym_add_right, mul_add])
    fun _ _ _ => by rw [sym_smul_right, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem ext_ker {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • bs g i) (m • bs g i') = A' (m • bs g i) (m • bs g i')) : A = A' :=
  LinearMap.ext_basis (bs g) (bs g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end PeriodLatticeBasis

end TorusPolarisation.T
