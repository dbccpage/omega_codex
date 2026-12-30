import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Part03
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.ResidueFieldTower
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.ConjugacyOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.PositiveOrder
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
section
variable {p : ℕ} [hp : Fact p.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] [CharP (Cl K) p]
def ClosureConstantSubfield₃ (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP (Cl K) p] : Subfield (Cl K) where
  carrier := kSet (K := K) p
  mul_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨n * m, Nat.mul_pos hn hm, by rw [mul_pow, pow_pow_mul_eq_self_of_pow_pow_eq_self₉ ha, mul_comm n, pow_pow_mul_eq_self_of_pow_pow_eq_self₉ hb]⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨n * m, Nat.mul_pos hn hm, by rw [add_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq_self₉ ha, mul_comm n, pow_pow_mul_eq_self_of_pow_pow_eq_self₉ hb]⟩
  one_mem' := ⟨1, le_rfl, by simp⟩
  zero_mem' := ⟨1, le_rfl, by simp [hp.out.ne_zero]⟩
  neg_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [neg_pow, neg_one_pow_char_pow, ha]; simp⟩
  inv_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [inv_pow, ha]⟩
theorem mem_of_mem_constantSubfield (s : ClosureValuationSubring K) {c : Cl K} (hc : c ∈ ClosureConstantSubfield₃ p K) : c ∈ s := by
  obtain ⟨n, hn, h⟩ := hc
  exact mem_valuationSubring_of_pow_prime_pow_eq_self hp.out s hn h
theorem constant_eq_of_valuation_sub_lt_one₃ (s : ClosureValuationSubring K) {c c' : Cl K} (hc : c ∈ ClosureConstantSubfield₃ p K) (hc' : c' ∈ ClosureConstantSubfield₃ p K)
    (h : s.valuation (c - c') < 1) : c = c' := by
  by_contra h0
  exact (valuation_lt_one_iff_inv_notMem₂ s _).1 h (sub_ne_zero.2 h0) (mem_of_mem_constantSubfield s (inv_mem (sub_mem hc hc')))
theorem constant_unique_of_valuation_sub_lt_one (s : ClosureValuationSubring K) {u c c' : Cl K} (hc : c ∈ ClosureConstantSubfield₃ p K) (hc' : c' ∈ ClosureConstantSubfield₃ p K)
    (h : s.valuation (u - c) < 1) (h' : s.valuation (u - c') < 1) : c = c' := by
  refine constant_eq_of_valuation_sub_lt_one₃ s hc hc' ?_
  rw [show c - c' = (u - c') - (u - c) by ring]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h' h)
omit hp [CharP (Cl K) p] in
theorem exists_card_eq_prime_pow_of_charP [Finite ka] [CharP ka p] : ∃ f, 1 ≤ f ∧ Nat.card ka = p ^ f := by
  have := Fintype.ofFinite ka
  obtain ⟨n, -, h⟩ := FiniteField.card ka p
  exact ⟨n, n.2, by rw [Nat.card_eq_fintype_card, h]⟩
theorem algebraMap_mem_constantSubfield [Finite ka] [CharP ka p] (c : ka) : algebraMap K (Cl K) (algebraMap ka K c) ∈ ClosureConstantSubfield₃ p K := by
  obtain ⟨f, hf, h⟩ := exists_card_eq_prime_pow_of_charP (p := p) (ka := ka)
  have := Fintype.ofFinite ka
  exact ⟨f, hf, by rw [← h, ← map_pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩
omit hp [CharP (Cl K) p] in
theorem exists_frobenius_above_of_isFrobeniusOverPlace [Finite ka] (hK : B.IsFunField ka K) {f : ℕ} (hf : 1 ≤ f) (hq : Nat.card ka = p ^ f)
    (x : B.HPlace ka K) (g : GK K) (h : IsFrobeniusOverPlace x g) : ∃ s : ClosureValuationSubring K, below s = x.1 ∧ Fr p g s (f * x.deg) := by
  obtain ⟨s, hs, h1, h2⟩ := h
  have h3 : Nat.card (IsLocalRing.ResidueField (below s)) = _ := PuncturedLineFrobeniusOrbits.residueFieldCardOverPlace_holds ka K hK x s hs
  rw [h3, hq, ← pow_mul] at h2
  exact ⟨s, hs, Nat.mul_pos hf ((base_holds ka K hK).2.2.2.2.2.2.1 x).1, h1, h2⟩
theorem exists_constant_valuation_sub_lt_one₃ [Finite ka] [CharP ka p] (hK : B.IsFunField ka K) (x : B.HPlace ka K) (s : ClosureValuationSubring K) (hs : below s = x.1)
    (u : x.1) : ∃ c ∈ ClosureConstantSubfield₃ p K, s.valuation (algebraMap K _ u - c) < 1 := by
  obtain ⟨f, hf, hq⟩ := exists_card_eq_prime_pow_of_charP (p := p) (ka := ka)
  have := finite_residueField_place (base_holds ka K hK) x
  have := Fintype.ofFinite (IsLocalRing.ResidueField x.1)
  have h3 : Nat.card (IsLocalRing.ResidueField (below s)) = _ := PuncturedLineFrobeniusOrbits.residueFieldCardOverPlace_holds ka K hK x s hs
  rw [hs, hq, ← pow_mul, Nat.card_eq_fintype_card] at h3
  have hN : 1 ≤ f * x.deg := Nat.mul_pos hf ((base_holds ka K hK).2.2.2.2.2.2.1 x).1
  have h1 : x.1.valuation ((u : K) ^ p ^ (f * x.deg) - u) < 1 :=
    (residue_eq_iff_valuation_sub_lt_one₆ x.1 (u ^ p ^ (f * x.deg)) u).1 (by rw [map_pow, ← h3, FiniteField.pow_card])
  have h2 := (valuation_comap_lt_one_iff₅ (algebraMap K (Cl K)) s _).1 (by
    have e : s.comap (algebraMap K (Cl K)) = x.1 := hs
    rw [e]; exact h1)
  set Q := p ^ (f * x.deg) with hQ
  have hQ1 : 1 < Q := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hm : (X ^ Q - X : (Cl K)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hQ1)
  have h4 := (IsAlgClosed.splits (X ^ Q - X : (Cl K)[X])).eval_eq_prod_roots_of_monic hm (algebraMap K _ u)
  simp only [eval_sub, eval_pow, eval_X] at h4
  rw [map_sub, map_pow, h4, map_multiset_prod] at h2
  by_contra hc
  push Not at hc
  refine absurd h2 (not_lt.2 (Multiset.one_le_prod_of_one_le fun y hy => ?_))
  simp only [Multiset.map_map, Multiset.mem_map, mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X] at hy
  obtain ⟨c, hc0, rfl⟩ := hy
  exact hc c ⟨_, hN, sub_eq_zero.1 hc0⟩
theorem exists_localHom_constantSubfield [Finite ka] [CharP ka p] (hK : B.IsFunField ka K) (x : B.HPlace ka K) (s : ClosureValuationSubring K) (hs : below s = x.1) :
    ∃ τ : x.1 →+* Cl K, IsLocalHom τ ∧ ∀ u, τ u ∈ ClosureConstantSubfield₃ p K ∧ s.valuation (algebraMap K _ u - τ u) < 1 := by
  let ι : ClosureConstantSubfield₃ p K →+* IsLocalRing.ResidueField s :=
    (IsLocalRing.residue s).comp ((ClosureConstantSubfield₃ p K).subtype.codRestrict s fun a => mem_of_mem_constantSubfield s a.2)
  let ρ : x.1 →+* IsLocalRing.ResidueField s := (IsLocalRing.residue s).comp
    (((algebraMap K (Cl K)).comp x.1.subtype).codRestrict s fun a => (by rw [hs]; exact a.2 : (a : K) ∈ below s))
  choose c hc hv using exists_constant_valuation_sub_lt_one₃ (p := p) hK x s hs
  let c' : x.1 → ClosureConstantSubfield₃ p K := fun u => ⟨c u, hc u⟩
  have h : ∀ u, ι (c' u) = ρ u := fun u => ((residue_eq_iff_valuation_sub_lt_one₆ s _ _).2 (hv u)).symm
  let τ : x.1 →+* ClosureConstantSubfield₃ p K :=
    { toFun := c'
      map_one' := ι.injective (by rw [h, map_one, map_one])
      map_mul' := fun a b => ι.injective (by rw [map_mul, h, h, h, map_mul])
      map_zero' := ι.injective (by rw [h, map_zero, map_zero])
      map_add' := fun a b => ι.injective (by rw [map_add, h, h, h, map_add]) }
  refine ⟨(ClosureConstantSubfield₃ p K).subtype.comp τ, ⟨fun u hu => ?_⟩, fun u => ⟨hc u, hv u⟩⟩
  by_contra h0
  have h1 : x.1.valuation (u : K) < 1 := (x.1.valuation_lt_one_iff u).1 h0
  have h2 := (valuation_comap_lt_one_iff₅ (algebraMap K (Cl K)) s _).1 (by
    have e : s.comap (algebraMap K (Cl K)) = x.1 := hs
    rw [e]; exact h1)
  exact hu.ne_zero (constant_unique_of_valuation_sub_lt_one s (hc u) (zero_mem _) (hv u) (by rwa [sub_zero]))
end

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
