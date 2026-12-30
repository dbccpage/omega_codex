import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.FrobeniusExponent

noncomputable section

namespace PadicSections.G.FrobeniusDensity

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent PadicSections.G.InertiaSubgroupAtPlace PadicSections.G.ValuationActionOrbits PadicSections.G.ResidueFrobeniusExponent

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (Cl K) p]

theorem dens (s : ClosureValuationSubring K) [Finite (IsLocalRing.ResidueField (below s))] (U : Subgroup (GK K))
    [hUn : U.Normal] (hU : IsOpen (U : Set (GK K))) (g : GK K) (hg : ∀ a, g a ∈ s ↔ a ∈ s) :
    ∃ j : ℕ, ∃ u ∈ U, (∀ a, u a ∈ s ↔ a ∈ s) ∧ IsFrobeniusCongruence p (u⁻¹ * g) s j := by
  classical
  have hp : p.Prime := Fact.out
  let R0 := IsLocalRing.ResidueField (below s)
  haveI : Fintype R0 := Fintype.ofFinite R0
  have h0 : ((p : ℕ) : below s) = 0 := Subtype.ext (by simp)
  haveI : CharP R0 p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (algebraMap (below s) R0) p, h0, map_zero])
  obtain ⟨a, -, ha⟩ := FiniteField.card R0 p
  obtain ⟨f0, hf1, hf2⟩ := PadicSections.G.exists_frobenius_algClosure_pow_card (K := K) s 1
  have hq : Nat.card R0 ^ 1 = p ^ (a : ℕ) := by rw [pow_one, Nat.card_eq_fintype_card]; exact ha
  have hcf : IsFrobeniusCongruence p f0 s a := ⟨hf1, fun x hx => by rw [← hq]; exact hf2 x hx⟩
  haveI := fin_index U hU
  set t := U.index
  have ht : t ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hft : f0 ^ t ∈ U := Subgroup.pow_index_mem U f0
  set N := (a : ℕ) * t
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero a.ne_zero ht)
  have ha' : Nat.card R0 = p ^ (a : ℕ) := by rw [← hq, pow_one]
  obtain ⟨m, hm⟩ := exists_frobenius_exponent_on_residues (p := p) s g hg a a.pos ha' N hN ⟨t, rfl⟩
  set F := f0 ^ m
  have hF : IsFrobeniusCongruence p F s (a * m) := cg_pow hcf m
  set σ := g * F⁻¹
  have hσs : ∀ x, σ x ∈ s ↔ x ∈ s := by
    intro x
    rw [AlgEquiv.mul_apply, hg, ← hF.1 (F⁻¹ x), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hσA : ∀ b ∈ s, (∀ u ∈ U, u b = b) → s.valuation (σ b - b) < 1 := by
    intro b hb hbU
    set c := F.symm b
    have hFc : F c = b := F.apply_symm_apply b
    have hcs : c ∈ s := by rw [← hF.1 c, hFc]; exact hb
    have hcU : ∀ u ∈ U, u c = c := by
      intro u hu
      have h := hbU _ (hUn.conj_mem u hu F)
      have e : (F * u * F⁻¹) b = F (u c) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      rw [e, ← hFc] at h
      exact F.injective h
    have hcN : s.valuation (c ^ (p ^ N) - c) < 1 := by
      have h := (cg_pow hcf t).2 c hcs
      rw [hcU _ hft, ← neg_sub, Valuation.map_neg] at h
      exact h
    have h1 := hm c hcs hcN
    have h2 := hF.2 c hcs
    have e : σ b - b = (g c - c ^ (p ^ (a * m))) - (F c - c ^ (p ^ (a * m))) := by
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, ← hFc, AlgEquiv.symm_apply_apply]; ring
    rw [e]
    exact Valuation.map_sub_lt _ h1 h2
  haveI : CompactSpace (GK K) := PadicSections.G.absoluteGaloisCompact_holds K
  obtain ⟨u, hu, hus, hin⟩ := PadicSections.G.StabilizerRealization.realize (K := K) (E := Cl K) s U hU σ hσs hσA
  refine ⟨a * m, u, hu, hus, ?_⟩
  have hI : IsFrobeniusCongruence p (u⁻¹ * σ) s 0 := by
    refine ⟨fun x => ?_, fun x hx => by simpa using hin x hx⟩
    rw [AlgEquiv.mul_apply, ← hus (u⁻¹ (σ x)), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hσs]
  have h3 := cg_mul hI hF
  rw [zero_add] at h3
  have e : u⁻¹ * σ * F = u⁻¹ * g := by simp [σ, mul_assoc]
  rw [e] at h3
  exact h3

end PadicSections.G.FrobeniusDensity
