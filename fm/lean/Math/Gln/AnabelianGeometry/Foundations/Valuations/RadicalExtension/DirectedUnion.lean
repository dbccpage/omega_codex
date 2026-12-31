import Gln.AnabelianGeometry.Foundations.Valuations.RadicalExtension.NestedRoots

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_root_mem_adjoin_of_mem_radicalField {p : ℕ} (hp : p.Prime) [IsAlgClosed A] (F : IntermediateField E A)
    (hF : ∀ a : A, IsFrobeniusPeriodicConstant p A a → a ∈ F) {t : A} {x : A}
    (hx : x ∈ PrimeToPRadicalField p E A F t) :
    ∃ z : A, ∃ N : ℕ, 1 ≤ N ∧ z ^ N = t ∧ x ∈ IntermediateField.adjoin F {z} := by
  let ι := {z : A // ∃ N : ℕ, 1 ≤ N ∧ ¬ p ∣ N ∧ z ^ N = t}
  let K : ι → IntermediateField E A :=
    fun i => (IntermediateField.adjoin F {(i : A)}).restrictScalars E
  let i0 : ι := ⟨t, 1, le_rfl, hp.not_dvd_one, pow_one t⟩
  have : Nonempty ι := ⟨i0⟩
  have hdir : Directed (· ≤ ·) K := by
    rintro ⟨z1, N1, h1, hp1, hz1⟩ ⟨z2, N2, h2, hp2, hz2⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < N1 * N2 by positivity)
    have hpw : ¬ p ∣ N1 * N2 := fun h => (hp.dvd_mul.mp h).elim hp1 hp2
    have hw' : w ^ (N2 * N1) = t := by rw [mul_comm]; exact hw
    refine ⟨⟨w, N1 * N2, Nat.one_le_iff_ne_zero.mpr (by positivity), hpw, hw⟩, ?_, ?_⟩
    · intro y hy
      exact (IntermediateField.adjoin_simple_le_iff.mpr
        (root_mem_adjoin_nested_root hp F hF h1 h2 hp1 hz1 hw)) hy
    · intro y hy
      exact (IntermediateField.adjoin_simple_le_iff.mpr
        (root_mem_adjoin_nested_root hp F hF h2 h1 hp2 hz2 hw')) hy
  have hle : PrimeToPRadicalField p E A F t ≤ iSup K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (hy | ⟨N, hN, hpN, hy⟩)
    · have : y ∈ K i0 := IntermediateField.algebraMap_mem _ (⟨y, hy⟩ : F)
      exact le_iSup K i0 this
    · have : y ∈ K ⟨y, N, hN, hpN, hy⟩ := IntermediateField.mem_adjoin_simple_self F y
      exact le_iSup K _ this
  have hmem : x ∈ ((iSup K : IntermediateField E A) : Set A) := hle hx
  rw [IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hmem
  obtain ⟨⟨z, N, hN, _, hz⟩, hzx⟩ := hmem
  exact ⟨z, N, hN, hz, hzx⟩

end G
end PadicSections
