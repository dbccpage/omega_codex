import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.ConstantRoots
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia

noncomputable section

namespace PadicSections
namespace G
namespace GeometricInertiaUnitRoots

theorem constEq {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
    (u : ValuationSubring (HE.Cl K)) {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) (h : u.valuation (x - y) < 1) : x = y := by
  by_contra hne
  rw [HE.valuation_of_mem_kSet p u (HE.constants_closed_add_mul p hx hy).2.2 (sub_ne_zero.mpr hne)] at h
  exact lt_irrefl _ h

theorem inertGeo {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
    {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (hg : HE.InertAt g u) :
    ∀ c ∈ HE.kSet (K := K) p, g c = c := fun c hc =>
  constEq p u (HE.galois_apply_of_mem_kSet₃ p g hc) hc (hg.2 c (HE.mem_valuationSubring_of_mem_kSet₂ p u hc))

theorem valOne_of_pow {A : Type} [Field A] (u : ValuationSubring A) {y : A} {N : ℕ} (hN : 1 ≤ N)
    (h : u.valuation y ^ N = 1) : u.valuation y = 1 := by
  rcases lt_trichotomy (u.valuation y) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by omega)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by omega)))

theorem unitRoot {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
    {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (hg : HE.InertAt g u) {x : HE.Cl K}
    (hx : u.valuation x = 1) (hgx : g x = x) {N : ℕ} (hN : 1 ≤ N) (hpN : Nat.Coprime p N)
    {y : HE.Cl K} (hy : y ^ N = x) : g y = y := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hy; exact hx0 hy.symm
  set z := g y / y with hz
  have hzN : z ^ N = 1 := by
    rw [hz, div_pow, ← map_pow, hy, hgx, div_self hx0]
  obtain ⟨n, hn, hzn⟩ := exists_pow_pow_eq_self_of_pow_eq_one p N hN hpN z hzN
  have hzc : z ∈ HE.kSet (K := K) p := ⟨n, hn, hzn⟩
  have hyv : u.valuation y = 1 := valOne_of_pow u hN (by rw [← map_pow, hy, hx])
  have hyu : y ∈ u := by rw [← u.valuation_le_one_iff, hyv]
  have h1 : u.valuation (g y - y) < 1 := hg.2 y hyu
  have hgy : g y = z * y := by rw [hz, div_mul_cancel₀ _ hy0]
  have h2 : u.valuation (z - 1) < 1 := by
    have e : g y - y = (z - 1) * y := by rw [hgy]; ring
    rw [e, map_mul, hyv, mul_one] at h1; exact h1
  have h1c : (1 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, one_pow _⟩
  have := constEq p u hzc h1c h2
  rw [hgy, this, one_mul]

theorem openFin {K : Type} [Field K] (M : Subgroup (HE.GK K)) (hM : IsOpen (M : Set (HE.GK K))) :
    ∃ S : Finset (HE.Cl K), ∀ g : HE.GK K, (∀ a ∈ S, g a = a) → g ∈ M := by
  classical
  obtain ⟨E, hEfin, hEM⟩ :=
    (krullTopology_mem_nhds_one_iff K (HE.Cl K) (M : Set (HE.GK K))).1 (hM.mem_nhds M.one_mem)
  let b := Module.finBasis K E
  refine ⟨Finset.univ.image (fun i => ((b i : E) : HE.Cl K)), fun g hg => hEM ?_⟩
  have hb : ∀ i, g ((b i : E) : HE.Cl K) = (b i : E) := fun i =>
    hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  show g ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • ((b i : E) : HE.Cl K) := by
    calc x = ((⟨x, hx⟩ : E) : HE.Cl K) := rfl
      _ = ((∑ i, b.repr ⟨x, hx⟩ i • b i : E) : HE.Cl K) := by rw [b.sum_repr]
      _ = _ := by rw [IntermediateField.coe_sum]; rfl
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hb i]

end GeometricInertiaUnitRoots
end G
end PadicSections
