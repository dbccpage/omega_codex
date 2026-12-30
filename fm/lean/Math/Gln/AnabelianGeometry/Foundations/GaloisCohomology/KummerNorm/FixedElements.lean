import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem rootOfUnity_mem_constants₃ {K : Type} [Field K] {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    {x : Cl K} (hx : x ^ n = 1) : x ∈ kSet (K := K) p := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have hcop : p.Coprime n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have hmod : p ^ n.totient ≡ 1 [MOD n] := Nat.ModEq.pow_totient hcop
  refine ⟨n.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero hn0), ?_⟩
  have key : ∀ k : ℕ, x ^ k = x ^ (k % n) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hx, one_pow, one_mul]
  rw [key, hmod, ← key, pow_one]

theorem pow_mem_of_fixed_by_constantsFixing {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p] {x : Cl K}
    (hx : ∀ g : GK K, (∀ c ∈ kSet (K := K) p, g c = c) → g x = x) :
    ∃ e : ℕ, x ^ (p ^ e) ∈ IntermediateField.adjoin K (kSet (K := K) p) := by
  set E := IntermediateField.adjoin K (kSet (K := K) p)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have : ExpChar E p := ExpChar.prime hp
  have : Algebra.IsAlgebraic E (Cl K) := Algebra.IsAlgebraic.tower_top (K := K) E
  have : IsAlgClosure E (Cl K) := ⟨inferInstance, inferInstance⟩
  have : Normal E (Cl K) := IsAlgClosure.normal E (Cl K)
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  classical
  have hroots : ∀ r ∈ ((minpoly E x).map (algebraMap E (Cl K))).roots, r = x := by
    intro r hr
    have hr0 : Polynomial.aeval r (minpoly E x) = 0 := by
      rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hr
      exact hr.2
    have hmin : minpoly E r = minpoly E x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr0 (minpoly.monic hint)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (Cl K)).mp hmin
    have hfix : ∀ c ∈ kSet (K := K) p, (σ.restrictScalars K) c = c := by
      intro c hc
      have hcE : c ∈ E := IntermediateField.subset_adjoin K _ hc
      show σ c = c
      simpa using σ.commutes ⟨c, hcE⟩
    have := hx (σ.restrictScalars K) hfix
    rw [← hσ]
    exact this
  have hsd : (minpoly E x).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_splits (E := Cl K) _ (IsAlgClosed.splits _)]
    have hx0 : x ∈ ((minpoly E x).map (algebraMap E (Cl K))).roots := by
      rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact ⟨(Polynomial.map_ne_zero (minpoly.ne_zero hint)), minpoly.aeval E x⟩
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext r
    simp only [Multiset.mem_toFinset, Finset.mem_singleton]
    exact ⟨hroots r, fun h => h ▸ hx0⟩
  obtain ⟨e, he⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 hsd
  obtain ⟨y, hy⟩ := he
  refine ⟨e, ?_⟩
  rw [← hy]
  exact y.2

end KummerReductionSourceData
end G
end PadicSections
