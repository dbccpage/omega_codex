import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.SeparableFixedElement

noncomputable section

namespace PadicSections
namespace G
namespace KummerSubcoverDuality

open B V K UnramifiedGaloisCover FrobeniusTraceConstantExtension Polynomial

theorem root_holds : RootExistence := by
  intro k K F' _ _ _ _ _ _ _ _ _ _ _ l c hl _ hl0 Om _ _ _ ζ kp j rs hT x D f hD hf hdiv
  obtain ⟨_, hkum, _, _, hker, _, _, hrs, _⟩ := hT
  have : IsAlgClosed Om := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Om := IsAlgClosure.isAlgebraic
  have hn : 0 < l ^ c := pow_pos hl.pos c
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Om f) hn
  have hσ : ∀ σ : Om ≃ₐ[K] Om, σ r = algebraMap K Om (algebraMap k K ζ) ^ (kp σ x).val * r :=
    fun σ => hkum σ x D hD f hf hdiv r hr
  have hnK : ((l ^ c : ℕ) : K) ≠ 0 := by
    have h1 : ((l ^ c : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hl0
    rw [← map_natCast (algebraMap k K)]
    exact (_root_.map_ne_zero _).mpr h1
  have hsepK : IsSeparable K r := by
    refine (separable_X_pow_sub_C f hnK hf).of_dvd (minpoly.dvd K r ?_)
    simp [hr]
  set E : IntermediateField K Om := j.fieldRange with hE
  have : Algebra.IsAlgebraic E Om := Algebra.IsAlgebraic.tower_top (K := K) E
  have hsepE : IsSeparable E r := IsSeparable.tower_top E hsepK
  have hfix : ∀ σ' : Om ≃ₐ[E] Om, σ' r = r := by
    intro σ'
    have h0 : kp (σ'.restrictScalars K) = 0 := by
      rw [hker]
      intro z
      have hz : j z ∈ E := AlgHom.mem_fieldRange.mpr ⟨z, rfl⟩
      exact σ'.commutes ⟨j z, hz⟩
    have := hσ (σ'.restrictScalars K)
    rw [h0] at this
    simpa using this
  have hmem := PadicSections.G.mem_range_algebraMap_of_isSeparable_of_fixed₂ r hsepE hfix
  obtain ⟨⟨w, hw⟩, hwr⟩ := hmem
  obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.mp hw
  have hyr : j y = r := by rw [hy]; exact hwr
  have hinj : Function.Injective j := j.toRingHom.injective
  refine ⟨y, ?_, ?_⟩
  · apply hinj
    rw [map_pow, hyr, hr, AlgHom.commutes]
  · intro σ
    apply hinj
    rw [← hrs, hyr, hσ, map_mul, map_pow, hyr, IsScalarTower.algebraMap_apply k K F', AlgHom.commutes]

end KummerSubcoverDuality
end G
end PadicSections
