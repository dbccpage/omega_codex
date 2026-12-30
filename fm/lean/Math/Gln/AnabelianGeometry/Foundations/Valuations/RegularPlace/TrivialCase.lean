import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RegularPlace.RationalValuation
import Gln.AnabelianGeometry.Foundations.Valuations.RegularPlace.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace NormalisedValuationTameInertia

variable {K : Type} [Field K]

theorem primRoot (p : ℕ) [CharP (HE.Cl K) p] {N : ℕ} (hN : 0 < N) (hc : Nat.Coprime N p)
    (hp : p.Prime) : ∃ ze : HE.Cl K, IsPrimitiveRoot ze N := by
  haveI : NeZero (N : HE.Cl K) := ⟨by
    rw [Ne, CharP.cast_eq_zero_iff (HE.Cl K) p]
    intro hd
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hc) hd)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N (HE.Cl K))
    (Polynomial.degree_cyclotomic_pos N _ hN).ne'
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).1 hz⟩

theorem powIn (τ : HE.GK K) (U : Set (HE.GK K)) (hU : IsOpen U) (h1 : (1 : HE.GK K) ∈ U) :
    ∃ M0 : ℕ, 0 < M0 ∧ τ ^ M0 ∈ U := by
  obtain ⟨E, hfin, hnorm, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) U).1 (hU.mem_nhds h1)
  haveI := hfin
  haveI := hnorm
  let r := (AlgEquiv.restrictNormalHom (F := K) (K₁ := HE.Cl K) E) τ
  haveI : Finite (E ≃ₐ[K] E) := inferInstance
  refine ⟨orderOf r, orderOf_pos r, hEU ?_⟩
  rw [← IntermediateField.restrictNormalHom_ker E]
  show τ ^ orderOf r ∈ (AlgEquiv.restrictNormalHom E).ker
  rw [MonoidHom.mem_ker, map_pow]
  exact pow_orderOf_eq_one r

def HasTameNormalisedValuation (p : ℕ) (x c : HE.Cl K) (F0 : Finset (HE.Cl K)) : Prop :=
    ∃ v : HE.Cl K → ℚ, 0 < v (x - c) ∧ (∀ f ∈ F0, f ≠ 0 → 0 ≤ v f) ∧
      (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) ∧
      (∀ a b : HE.Cl K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v a) (v b) ≤ v (a + b)) ∧
      (∀ a ∈ HE.kSet (K := K) p, a ≠ 0 → v a = 0) ∧
      ∀ F1 : Finset (HE.Cl K), ∀ U : Set (HE.GK K), IsOpen U → (1 : HE.GK K) ∈ U →
      ∃ g ∈ U, (∀ a ∈ HE.kSet (K := K) p, g a = a) ∧ ∃ (M : ℕ) (nf : HE.Cl K → ℤ), 0 < M ∧
        (∀ f ∈ F1, f ≠ 0 → (nf f : ℚ) = M * v f) ∧
        ∀ N : ℕ, 0 < N → Nat.Coprime N p → ∃ ze : HE.Cl K, IsPrimitiveRoot ze N ∧
          ∀ f ∈ F1, f ≠ 0 → ∀ w : HE.Cl K, w ^ N = f → g w = ze ^ nf f * w

open Classical in
theorem triv (p : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (x c : HE.Cl K) (F0 : Finset (HE.Cl K))
    (hxc : x - c = 0) : HasTameNormalisedValuation p x c F0 := by
  refine ⟨fun f => if f = 0 then 1 else 0, by simp [hxc], fun f _ hf => by simp [hf],
    fun a b ha hb => by simp [ha, hb], fun a b ha hb hab => by simp [ha, hb, hab],
    fun a _ ha => by simp [ha], fun F1 U hU h1 => ⟨1, h1, fun a _ => rfl, 1, fun _ => 0, one_pos,
      fun f _ hf => by simp [hf], fun N hN hc => ?_⟩⟩
  obtain ⟨ze, hze⟩ := primRoot (K := K) p hN hc hp
  exact ⟨ze, hze, fun f _ _ w _ => by simp⟩

end NormalisedValuationTameInertia
end G
end PadicSections
