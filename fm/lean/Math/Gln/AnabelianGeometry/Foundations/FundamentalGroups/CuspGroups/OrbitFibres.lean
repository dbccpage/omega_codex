import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.StabilizerCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs

namespace PadicSections
namespace G

open MulAction

theorem stabilizer_smul_eq_of_normal {G X : Type} [Group G] [MulAction G X] {K : Subgroup G} (hKn : K.Normal)
    (σ : G) (x : X) (h : stabilizer G x = K) : stabilizer G (σ • x) = K := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, h]
  ext y
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  constructor
  · intro hy
    have := hKn.conj_mem _ hy σ
    simpa [mul_assoc] using this
  · intro hy
    have := hKn.conj_mem _ hy σ⁻¹
    simpa using this

open Classical in
noncomputable def stabilizerInverseIndex {G : Type} [Group G] (K : Subgroup G) (D : Subgroup G) : ℚ :=
  if D ≠ K then 1 / (D.index : ℚ) else 0

open Classical in
theorem sum_fiber_stabilizerInverseIndex {G X : Type} [Group G] [MulAction G X] [Fintype X] {K : Subgroup G}
    (hKn : K.Normal) {n : ℕ} (c : X → Fin n) (exists_place_above₆ : ∀ q q₁ : X, c q = c q₁ ↔ ∃ σ : G, σ • q = q₁)
    (i : Fin n) (q0 : X) (hq0 : c q0 = i) :
    ∑ q ∈ Finset.univ.filter (fun q => c q = i), stabilizerInverseIndex K (stabilizer G q) =
      if stabilizer G q0 ≠ K then 1 else 0 := by
  have hconst : ∀ q ∈ Finset.univ.filter (fun q => c q = i),
      stabilizerInverseIndex K (stabilizer G q) = stabilizerInverseIndex K (stabilizer G q0) := by
    intro q hq
    have hq' : c q = i := (Finset.mem_filter.1 hq).2
    obtain ⟨σ, rfl⟩ := (exists_place_above₆ q0 q).1 (hq0.trans hq'.symm)
    have hiff : stabilizer G (σ • q0) = K ↔ stabilizer G q0 = K := by
      constructor
      · intro h
        have := stabilizer_smul_eq_of_normal hKn σ⁻¹ (σ • q0) h
        rwa [inv_smul_smul] at this
      · exact stabilizer_smul_eq_of_normal hKn σ q0
    have hidx : (stabilizer G (σ • q0)).index = (stabilizer G q0).index := by
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      exact Subgroup.index_map_equiv _ (MulAut.conj σ)
    unfold stabilizerInverseIndex
    rw [hidx]
    by_cases h : stabilizer G q0 = K
    · rw [if_neg (fun h' => h' (hiff.2 h)), if_neg (not_not.2 h)]
    · rw [if_pos (fun h' => h (hiff.1 h')), if_pos h]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun q => c q = i)).card : ℚ) = (stabilizer G q0).index := by
    rw [index_stabilizer]
    have : ((Finset.univ.filter (fun q => c q = i) : Finset X) : Set X) = orbit G q0 := by
      ext q
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, mem_orbit_iff]
      rw [← hq0]
      exact eq_comm.trans (exists_place_above₆ q0 q)
    rw [← this, Set.ncard_coe_finset]
  rw [hcard]
  unfold stabilizerInverseIndex
  by_cases h : stabilizer G q0 = K
  · rw [if_neg (not_not.2 h), if_neg (not_not.2 h), mul_zero]
  · rw [if_pos h, if_pos h]
    have hpos : (stabilizer G q0).index ≠ 0 := by
      rw [index_stabilizer]
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨q0, mem_orbit_self q0⟩ |>.ne'
    field_simp

end G
end PadicSections
