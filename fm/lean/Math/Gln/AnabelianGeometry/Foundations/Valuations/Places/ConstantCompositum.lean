import Gln.AnabelianGeometry.Foundations.Valuations.Places.InertiaAndFrobenius
import Gln.AnabelianGeometry.Foundations.Combinatorics.Cocycles.MaximalFamily
import Gln.AnabelianGeometry.Foundations.Curves.Alignment.FibreViaFrobeniusPower
import Gln.AnabelianGeometry.Foundations.Curves.Alignment.BoundedFibres

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

def ConstantFieldExtension (X : Cv K) : IntermediateField K (HE.Cl K) :=
  (ConstantFieldCompositum₄ p X).toIntermediateField fun x => Subfield.subset_closure (Or.inl (X.F.algebraMap_mem x))

theorem mem_geometricPart_of_fixes_constantFieldExtension (X : Cv K) {τ : HE.GK K} (hτ : τ ∈ (ConstantFieldExtension (p := p) X).fixingSubgroup) :
    τ ∈ HE.barPart (K := K) p X.G := by
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ
  refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => h x ?_, fun c hc => h c ?_⟩
  · exact Subfield.subset_closure (Or.inl hx)
  · exact Subfield.subset_closure (Or.inr hc)

theorem fixes_constantFieldCompositum_of_fixes_constants (X : Cv K) (φ : HE.Cl X.F ≃+* HE.Cl K) (Φ : HE.GK X.F ≃* X.F.fixingSubgroup)
    (hΦ : ∀ (σ : HE.GK X.F) (x : HE.Cl X.F), φ (σ x) = (Φ σ : HE.GK K) (φ x))
    (g : HE.GK X.F) (hg : GenusZeroPrimeToP.FixesConstants₂ p g) : ∀ z ∈ ConstantFieldCompositum₄ p X, (Φ g : HE.GK K) z = z := by
  intro z hz
  have hle : ConstantFieldCompositum₄ p X ≤ RingHom.eqLocusField ((Φ g : HE.GK K) : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    refine Subfield.closure_le.mpr ?_
    rintro s (hs | hs)
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (Φ g).2 s hs
    · obtain ⟨n, hn, h⟩ := hs
      have hk : φ.symm s ∈ HE.kSet (K := X.F) p := ⟨n, hn, by rw [← map_pow, h]⟩
      show (Φ g : HE.GK K) s = s
      have e := hΦ g (φ.symm s)
      rw [hg _ hk, φ.apply_symm_apply] at e
      exact e.symm
  exact hle hz

end AffineCurveCorrespondences
end G
end PadicSections
