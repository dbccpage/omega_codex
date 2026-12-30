import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.OpenSubgroups

noncomputable section

namespace PadicSections.G.InertiaSubgroupAtPlace

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent

variable {K : Type} [Field K]

theorem charP_cl {l p : ℕ} [Fact l.Prime] {ka : Type} [Field ka] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) :
    CharP K p ∧ CharP (Cl K) p := by
  obtain ⟨-, -, -, hc, -⟩ := hB
  have h1 : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact ⟨h1, charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p⟩

theorem fin_index (H : Subgroup (GK K)) (hO : IsOpenGaloisSubgroup₂ H) : H.FiniteIndex := by
  haveI : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  exact PadicSections.G.OpenSubgroupCore.finiteIndex_of_isOpen_subgroup₃ H hO

variable {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (Cl K) p]

theorem ex_fr (H : Subgroup (GK K)) (hO : IsOpenGaloisSubgroup₂ H) (s : ClosureValuationSubring K)
    [Finite (IsLocalRing.ResidueField (below s))] : ∃ n, ∃ g ∈ H, Fr p g s n := by
  have hp : p.Prime := Fact.out
  let R := IsLocalRing.ResidueField (below s)
  haveI : Fintype R := Fintype.ofFinite R
  have h0 : ((p : ℕ) : below s) = 0 := Subtype.ext (by simp)
  have hR0 : ((p : ℕ) : R) = 0 := by
    rw [← map_natCast (algebraMap (below s) R) p, h0, map_zero]
  haveI : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 hR0
  obtain ⟨a, -, ha⟩ := FiniteField.card R p
  obtain ⟨g, hg1, hg2⟩ := PadicSections.G.exists_frobenius_algClosure_pow_card (K := K) s 1
  have hq : Nat.card (IsLocalRing.ResidueField (below s)) ^ 1 = p ^ (a : ℕ) := by
    rw [pow_one, Nat.card_eq_fintype_card]; exact ha
  have hcg : IsFrobeniusCongruence p g s a := ⟨hg1, fun x hx => by rw [← hq]; exact hg2 x hx⟩
  have := fin_index H hO
  set m := H.normalCore.index
  have hm : m ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  refine ⟨a * m, g ^ m, H.normalCore_le (Subgroup.pow_index_mem _ g), ?_⟩
  refine fr_of_cg (cg_pow hcg m) ?_
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero a.ne_zero hm)

theorem frobeniusDegree_spec (H : Subgroup (GK K)) (s : ClosureValuationSubring K) (hex : ∃ n, ∃ g ∈ H, Fr p g s n) :
    1 ≤ dg p H s ∧ fr p H s ∈ H ∧ Fr p (fr p H s) s (dg p H s) := by
  have hne : {n | ∃ g ∈ H, Fr p g s n}.Nonempty := hex
  obtain ⟨g, hg, hF⟩ := Nat.sInf_mem hne
  have h2 : fr p H s ∈ H ∧ Fr p (fr p H s) s (dg p H s) :=
    Classical.epsilon_spec (p := fun g => g ∈ H ∧ Fr p g s (dg p H s)) ⟨g, hg, hF⟩
  exact ⟨h2.2.1, h2⟩

theorem frobeniusDegree_le (H : Subgroup (GK K)) (s : ClosureValuationSubring K) {g : GK K} {n : ℕ} (hg : g ∈ H) (hF : Fr p g s n) :
    dg p H s ≤ n :=
  Nat.sInf_le ⟨g, hg, hF⟩

theorem div_clause (H : Subgroup (GK K)) (s : ClosureValuationSubring K) (hex : ∃ n, ∃ g ∈ H, Fr p g s n) :
    ∀ g ∈ H, ∀ n, Fr p g s n → dg p H s ∣ n ∧ InertAt (g * (fr p H s ^ (n / dg p H s))⁻¹) s := by
  intro g hg n hF
  obtain ⟨hd1, hfH, hfF⟩ := frobeniusDegree_spec H s hex
  set d := dg p H s
  set f := fr p H s
  have hdn : d * (n / d) ≤ n := Nat.mul_div_le n d
  have hc : IsFrobeniusCongruence p (g * (f ^ (n / d))⁻¹) s (n - d * (n / d)) :=
    cg_div (cg_of_fr hF) (cg_pow (cg_of_fr hfF) (n / d)) hdn
  rw [← Nat.mod_eq_sub_mul_div] at hc
  have hmem : g * (f ^ (n / d))⁻¹ ∈ H := H.mul_mem hg (H.inv_mem (H.pow_mem hfH _))
  have hr : n % d = 0 := by
    by_contra hr
    have := frobeniusDegree_le H s hmem (fr_of_cg hc (Nat.one_le_iff_ne_zero.2 hr))
    exact absurd (Nat.mod_lt n (by omega)) (not_lt.2 this)
  rw [hr] at hc
  exact ⟨Nat.dvd_of_mod_eq_zero hr, cg_zero_iff.1 hc⟩

omit [Fact p.Prime] [CharP K p] [CharP (Cl K) p] in
theorem ramificationIdx_ne_zero_of_open (H : Subgroup (GK K)) (hO : IsOpenGaloisSubgroup₂ H) (s : ClosureValuationSubring K) : ee H s ≠ 0 := by
  have := fin_index H hO
  exact Subgroup.FiniteIndex.index_ne_zero (H := H.subgroupOf (InertiaGroupAt s))

def inS (s : ClosureValuationSubring K) : Subgroup (GK K) where
  carrier := {g | InertAt g s}
  mul_mem' {a b} ha hb := by
    have := cg_mul (p := p) (cg_zero_iff.2 ha) (cg_zero_iff.2 hb)
    exact cg_zero_iff.1 this
  one_mem' := cg_zero_iff.1 (cg_one (p := p) s)
  inv_mem' {a} ha := by
    have := cg_div (p := p) (cg_one (p := p) s) (cg_zero_iff.2 ha) le_rfl
    rw [one_mul] at this
    exact cg_zero_iff.1 this

include p in
theorem mem_inertia_iff_inertAt (s : ClosureValuationSubring K) (g : GK K) : g ∈ InertiaGroupAt s ↔ InertAt g s := by
  have : InertiaGroupAt s = inS (p := p) s := Subgroup.closure_eq (inS (p := p) s)
  rw [this]; rfl

end PadicSections.G.InertiaSubgroupAtPlace
