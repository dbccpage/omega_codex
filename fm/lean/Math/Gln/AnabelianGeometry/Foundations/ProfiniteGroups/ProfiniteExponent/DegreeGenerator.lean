import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteExponent.ClosedSets

namespace PadicSections
namespace G

variable {G' : Type} [Group G'] [TopologicalSpace G']

theorem freeT8_gen_level {be : G' → ProfiniteInteger} (hb : IsProfiniteDegree be) (n : ℕ+) :
    ∃ g1 : G', ∀ g : G', ∃ c : ZMod n, (be g).1 n = c * (be g1).1 n := by
  obtain ⟨⟨y, hy⟩, hgen⟩ := IsCyclic.exists_generator (α := (freeT8DegHom hb n).range)
  obtain ⟨g1, rfl⟩ := MonoidHom.mem_range.mp hy
  refine ⟨g1, fun g => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨freeT8DegHom hb n g, g, rfl⟩)
  have hk' := congrArg Subtype.val hk
  simp only [SubgroupClass.coe_zpow] at hk'
  rw [freeT8DegHom_apply, freeT8DegHom_apply, ← ofAdd_zsmul] at hk'
  refine ⟨(k : ZMod n), ?_⟩
  rw [← zsmul_eq_mul]; exact (Multiplicative.ofAdd.injective hk').symm

theorem freeT8_gen [IsTopologicalGroup G'] [CompactSpace G'] {be : G' → ProfiniteInteger} (hb : IsProfiniteDegree be) :
    ∃ g1 : G', ∀ (n : ℕ+) (g : G'), ∃ c : ZMod n, (be g).1 n = c * (be g1).1 n := by
  let S : ℕ+ → Set G' := fun n =>
    {g1 | (fun v : ZMod n => ∀ g : G', ∃ c : ZMod n, (be g).1 n = c * v) ((be g1).1 n)}
  have hcl : ∀ n, IsClosed (S n) := fun n =>
    freeT8_res_closed hb n (fun v : ZMod n => ∀ g : G', ∃ c : ZMod n, (be g).1 n = c * v)
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    have hi : (i : ℕ) ∣ ((i * j : ℕ+) : ℕ) := by rw [PNat.mul_coe]; exact dvd_mul_right _ _
    have hj : (j : ℕ) ∣ ((i * j : ℕ+) : ℕ) := by rw [PNat.mul_coe]; exact dvd_mul_left _ _
    refine ⟨i * j, ?_, ?_⟩
    · intro g1 hg1 g
      obtain ⟨c, hc⟩ := hg1 g
      refine ⟨ZMod.castHom hi (ZMod i) c, ?_⟩
      rw [← (be g).2 i (i * j) hi, ← (be g1).2 i (i * j) hi, hc, map_mul]
    · intro g1 hg1 g
      obtain ⟨c, hc⟩ := hg1 g
      refine ⟨ZMod.castHom hj (ZMod j) c, ?_⟩
      rw [← (be g).2 j (i * j) hj, ← (be g1).2 j (i * j) hj, hc, map_mul]
  obtain ⟨g1, hg1⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir
    (fun n => freeT8_gen_level hb n) (fun n => (hcl n).isCompact) hcl
  exact ⟨g1, fun n => Set.mem_iInter.mp hg1 n⟩

end G
end PadicSections
