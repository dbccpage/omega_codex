import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.DataTransport
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.FromFieldData

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem closureConstantField_exists_pow_char_pow_eq_self (p : ℕ) (hp : p.Prime) {K : Type} [Field K] [CharP (Cl K) p]
    (x : ClosureConstantField (K := K) p) : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  have := Fact.mk hp
  letI := ZMod.algebra (Cl K) p
  have hx : (x : Cl K) ∈ (algebraicClosure (ZMod p) (Cl K)).toSubfield := by
    rw [← closureConstantField_eq_algebraicClosure hp]; exact x.2
  obtain ⟨n, hn, h⟩ := (mem_kSet_iff_isAlgebraic hp (x : Cl K)).2
    (mem_algebraicClosure_iff.1 (IntermediateField.mem_toSubfield _ _ |>.1 hx))
  exact ⟨n, hn, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact h)⟩

theorem constClosure_frobenius_data_holds : P1Set2 := by
  intro p hp ka K _ _ _ _ _ hK _
  let := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have hchCl : CharP (Cl K) p := charP_closure_of_charP_base p ka
  have hac : IsAlgClosed (ClosureConstantField (K := K) p) := isAlgClosed_closureConstantField hp
  have hch : CharP (ClosureConstantField (K := K) p) p :=
    ((ClosureConstantField (K := K) p).subtype.charP_iff_charP p).2 hchCl
  have hF : B.IsFunField (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) :=
    constClosureAut_tr p (constantExtensionSubfield_eq_compositum p ka) (constantExtensionSubfield_k p K) (closureConstantField_compositum_second p ka) (isFunField_closureConstantField_compositum p ka hK)
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField _ _ hF
  obtain ⟨s, -, d, hd, hdk⟩ := frobeniusFixingFiniteExtension_holds p hp ka K hK ⊥ inferInstance
  have hσ : ∀ x : constantExtensionSubfield p K, (((constClosureKAut p s).σ x : constantExtensionSubfield p K) : Cl K) = s x := fun x => rfl
  have hper : ∀ x ∈ constantExtensionSubfield p K, ∃ N, 1 ≤ N ∧ (s ^ N) x = x := by
    have : constantExtensionSubfield p K ≤ FiniteOrbitSubfield s := by
      refine Subfield.closure_le.2 ?_
      rintro y (⟨a, rfl⟩ | hy)
      · exact ⟨1, le_rfl, by rw [pow_one]; exact s.commutes a⟩
      · exact (Subfield.closure_le.2 fun z hz => exists_pow_apply_eq_of_mem_kSet s d hdk hz) hy
    exact fun x hx => this hx
  have hs := inducedAut_on_constants (constantExtensionSubfield_k p K) hp s d hdk (constClosureKAut p s) hσ (inducedFrobeniusAut_alg (constantExtensionSubfield_k p K))
  refine ⟨hac, hch, closureConstantField_exists_pow_char_pow_eq_self p hp, hF, g, d, constClosureKAut p s, hg, hd, fun c => by rw [hs, map_pow],
    inducedAut_finite_orbit (constantExtensionSubfield_k p K) s (constClosureKAut p s) hσ hper⟩

theorem p1_holds : ArtinSchreierClassesFiniteTorsion := p1_holds_of_set (constantExtensionFrobeniusData_of_without_place constClosure_frobenius_data_holds)

end FunctionFieldLFunctionRoots
end G
end PadicSections
