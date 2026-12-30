import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaFixesConstants
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.CyclotomicFieldOrder

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusInertiaLevels

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem mem_GLa_of_fixes_rootsOfUnity {m b : ℕ} {g : GK K} (hg : g ∈ (D.Km m).fixingSubgroup)
    (hr : ∀ z : Cl K, z ^ (l ^ b) = 1 → g z = z) : g ∈ GLa l D m b := by
  rw [mem_levelGroup_iff_mem_fixingSubgroup, mem_fixingSubgroup_iff]
  rintro x (hx | hx)
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx
  · exact hr x hx

theorem pow_iter_eq {M : Type} [Monoid M] (q : ℕ) (z : M) (hz : z ^ q = z) :
    ∀ k : ℕ, z ^ (q ^ k) = z := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, hz]

theorem frob_root (hp : p.Prime) [CharP (Cl K) p] {g : GK K} {s : ValuationSubring (Cl K)}
    {N : ℕ} (hF : Fr p g s N) (b : ℕ) (hl : l.Prime) (hpl : p ≠ l)
    (hN : orderOf (p : ZMod (l ^ b)) ∣ N) (z : Cl K) (hz : z ^ (l ^ b) = 1) : g z = z := by
  have : Fact p.Prime := ⟨hp⟩
  have hz1 := CyclotomicLevelOrder.root_frob (l := l) hp b hz
  have hopos := OrderModPrimePower.ord_pos p l b hp hl hpl
  have hk : z ∈ kSet (K := K) p := ⟨_, hopos, hz1⟩
  rw [ConstantsValuationRigidity.fr_const hF hk]
  obtain ⟨k, rfl⟩ := hN
  rw [pow_mul]
  exact pow_iter_eq _ z hz1 k

theorem inert_root (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP (Cl K) p] {g : GK K}
    {s : ValuationSubring (Cl K)} (hg : InertAt g s) (b : ℕ) (z : Cl K) (hz : z ^ (l ^ b) = 1) :
    g z = z := by
  have hz1 := CyclotomicLevelOrder.root_frob (l := l) hp b hz
  have hopos := OrderModPrimePower.ord_pos p l b hp hl hpl
  exact inertia_fixes_constants p hp hg z ⟨_, hopos, hz1⟩

theorem conj_iter {G : Type} [Group G] (ph t : G) (q : ℕ) (h : ph * t * ph⁻¹ = t ^ q) :
    ∀ k : ℕ, ph ^ k * t * (ph ^ k)⁻¹ = t ^ (q ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ph ^ (k + 1) * t * (ph ^ (k + 1))⁻¹ = ph * (ph ^ k * t * (ph ^ k)⁻¹) * ph⁻¹ := by
      group
    rw [e, ih, ← _root_.conj_pow, h, ← pow_mul, pow_succ, mul_comm (q ^ k) q]

theorem closure_pow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {t z : G}
    (hz : z ∈ closure (Subgroup.zpowers t : Set G)) (k : ℕ) :
    z ^ k ∈ closure (Subgroup.zpowers t : Set G) := by
  have h : z ∈ (Subgroup.zpowers t).topologicalClosure := by
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]; exact hz
  have h2 := (Subgroup.zpowers t).topologicalClosure.pow_mem h k
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at h2
  exact h2

end FrobeniusInertiaLevels
end G
end PadicSections

end
