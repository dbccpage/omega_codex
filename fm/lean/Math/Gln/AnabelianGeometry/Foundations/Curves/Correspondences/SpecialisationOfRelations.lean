import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.OrbitDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.EvaluationMap
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.DivisorMinimum
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.DivisorReduction02
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PullPushSum
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace SpecialisationOfRelations
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem val_sum {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (Q : HPlace Ω F) {ι : Type} (s : Finset ι) (x : ι → F) (y : ι → Ω)
    (h : ∀ i ∈ s, Val Q (x i) (y i)) : Val Q (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => show Q.1.valuation (_ - _) < 1; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    show Q.1.valuation (_ - _) < 1
    rw [map_add]
    exact CompositePlace.val_add Q.1 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem val_mul_algebraMap₂ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (Q : HPlace Ω F) {x : F} {y : Ω} (c : Ω) (h : Val Q x y) :
    Val Q (x * algebraMap Ω F c) (y * c) := by
  show Q.1.valuation (_ - _) < 1
  rw [map_mul]
  exact CompositePlace.val_mul Q.1 (CompositePlace.cle Q.1 Q.2.1 y) (CompositePlace.cle Q.1 Q.2.1 c) h (by rw [sub_self, map_zero]; exact zero_lt_one)
end SpecialisationOfRelations

namespace SpecialisationOfRelations
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {Ω F F' K L : Type} [Field Ω] [Field F] [Field F'] [Field K] [Field L] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F'] [Algebra K L] [Algebra F' L]
theorem spec_zero (hE : PadicSections.V.IsConstantFieldExtension Ω F' K L) (hc : ∀ c, algebraMap F' L (algebraMap Ω F' c) = algebraMap K L (algebraMap Ω K c)) (Q : HPlace Ω F) {m : ℕ} (a : Fin m → F) (v : Fin m → Ω) (g : Fin m → F')
    (hav : ∀ q, Val Q (a q) (v q)) (h0 : ∑ q, algebraMap F K (a q) • algebraMap F' L (g q) = 0) : ∑ q, v q • g q = 0 := by
  set W := Submodule.span Ω (Set.range g)
  have : FiniteDimensional Ω W := FiniteDimensional.span_of_finite Ω (Set.finite_range g)
  set b := Module.finBasis Ω W
  set M : Fin m → Fin (Module.finrank Ω W) → Ω := fun q j => b.repr ⟨g q, Submodule.subset_span ⟨q, rfl⟩⟩ j
  have hg : ∀ q, g q = ∑ j, M q j • (b j : F') := by
    intro q
    have := congrArg Subtype.val (b.sum_repr ⟨g q, Submodule.subset_span ⟨q, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  have hbli : LinearIndependent Ω (fun j => (b j : F')) := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hli := PadicSections.G.ConstantExtensionFunctionField₂.linearIndependent_constantFieldExtension hE _ hbli
  have hcoef : ∀ j, ∑ q, algebraMap F K (a q) * algebraMap Ω K (M q j) = 0 := by
    have h1 : ∑ j, (∑ q, algebraMap F K (a q) * algebraMap Ω K (M q j)) • algebraMap F' L (b j : F') = 0 := by
      rw [← h0]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hg q, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def (M q j), RingHom.map_mul (algebraMap F' L), hc,
        RingHom.map_mul (algebraMap K L)]; ring
    exact fun j => Fintype.linearIndependent_iff.1 hli _ h1 j
  have hcF : ∀ j, ∑ q, a q * algebraMap Ω F (M q j) = 0 := by
    intro j
    apply (algebraMap F K).injective
    rw [map_zero, ← hcoef j, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
  have hv : ∀ j, ∑ q, v q * M q j = 0 := by
    intro j
    have h1 := val_sum Q Finset.univ (fun q => a q * algebraMap Ω F (M q j)) (fun q => v q * M q j)
      (fun q _ => val_mul_algebraMap₂ Q (M q j) (hav q))
    rw [hcF j] at h1
    exact CompositePlace.val_uniq Q.1 Q.2.1 h1 (by show Q.1.valuation (0 - algebraMap Ω F 0) < 1; simp)
  calc ∑ q, v q • g q = ∑ j, (∑ q, v q * M q j) • (b j : F') := by
        simp only [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hg q, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
    _ = 0 := by simp [hv]
end SpecialisationOfRelations
end PadicSections.G.LocalCurveModels
