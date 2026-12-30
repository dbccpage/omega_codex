import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel

noncomputable section

namespace PadicSections
namespace G

open HE
open scoped Topology

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem exists_open_normal_le_of_isOpen₃ (H : Subgroup (GK K)) (hH : IsOpen (H : Set (GK K))) :
    ∃ N : Subgroup (GK K), N ≤ H ∧ IsOpen (N : Set (GK K)) ∧ N.Normal := by
  have h1 : (H : Set (GK K)) ∈ 𝓝 1 := hH.mem_nhds H.one_mem
  obtain ⟨E, hfd, hn, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (Cl K) _).mp h1
  have := hfd
  refine ⟨E.fixingSubgroup, hE, E.fixingSubgroup_isOpen, ?_⟩
  constructor
  intro g hg s
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro y hy
  have hm : s⁻¹ y ∈ E := ((IntermediateField.normal_iff_forall_map_le' (K := E)).mp hn s⁻¹)
    ⟨y, hy, rfl⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ hm, galois_apply_inv_apply]

theorem geometricPart_levelGroup (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP (Cl K) p] {m b : ℕ}
    {g : GK K} (hg : g ∈ barPart (K := K) p (D.Km m).fixingSubgroup) : g ∈ GLa l D m b := by
  rw [mem_levelGroup_iff_mem_fixingSubgroup, mem_fixingSubgroup_iff]
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self_on_rootsField p l hp hl hpl b (F := Cl K)
  rintro y (hy | hy)
  · have h1 := hg.1
    rw [IntermediateField.mem_fixingSubgroup_iff] at h1
    exact h1 y hy
  · exact hg.2 y ⟨N, hN, h y (Subfield.subset_closure hy)⟩

theorem pow_mem_omegaConstants {z : D.Om} (hz : z ∈ algebraicConstants p D) (k : ℕ) : z ^ k ∈ algebraicConstants p D := by
  obtain ⟨N, hN, h⟩ := hz
  exact ⟨N, hN, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem one_mem_omegaConstants : (1 : D.Om) ∈ algebraicConstants p D :=
  ⟨1, le_rfl, one_pow _⟩

theorem constantEmbedding_pow {io : D.Om → Cl K} (hio : IsEquivariantConstantEmbedding p D io) {z : D.Om} (hz : z ∈ algebraicConstants p D) :
    ∀ k : ℕ, io (z ^ k) = io z ^ k
  | 0 => by simpa using hio.2.2.1
  | k + 1 => by
    rw [pow_succ, (hio.2.2.2.1 _ (pow_mem_omegaConstants hz k) z hz).2, constantEmbedding_pow hio hz k, pow_succ]

end G
end PadicSections
