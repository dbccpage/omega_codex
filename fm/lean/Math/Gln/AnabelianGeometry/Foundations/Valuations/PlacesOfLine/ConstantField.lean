import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ArithmeticStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsPolynomialPullback

open HE LineArithmeticStep Polynomial

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K) [CharP D.Om p]

abbrev kO : Subfield D.Om := FrobeniusPeriodicSubfield.sub (F := D.Om) p

theorem mem_kO_iff_mem_algebraicConstants {x : D.Om} : x ∈ kO p D ↔ x ∈ algebraicConstants p D := Iff.rfl

omit [CharP D.Om p] in
theorem e1_zero {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) : e1 0 = 0 := by
  have h0 : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩
  have := (he.2.2.2 0 h0 0 h0).1
  simp only [add_zero] at this
  have h2 : e1 0 + e1 0 - e1 0 = e1 0 - e1 0 := by rw [← this]
  simpa using h2

def phi {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) : kO p D →+* RatFuncZModClosure p where
  toFun x := e1 x
  map_one' := he.2.2.1
  map_mul' x y := (he.2.2.2 x x.2 y y.2).2
  map_zero' := e1_zero p D he
  map_add' x y := (he.2.2.2 x x.2 y y.2).1

def constantFieldImage {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) : Subfield (RatFuncZModClosure p) := (phi p D he).fieldRange

theorem kP_subset_kA {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) : (constantFieldImage p D he : Set (RatFuncZModClosure p)) ⊆ kA p := by
  rintro _ ⟨x, rfl⟩
  exact he.2.1 x.2

theorem e1_mem {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) {x : D.Om} (hx : x ∈ algebraicConstants p D) :
    e1 x ∈ constantFieldImage p D he := ⟨⟨x, hx⟩, rfl⟩

omit [CharP D.Om p] in
theorem cMap_coeff {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) (P : Polynomial D.Om) (n : ℕ) :
    (cMapE1 p D e1 P).coeff n = e1 (P.coeff n) := by
  classical
  unfold cMapE1
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, e1_zero p D he]

theorem cMap_map {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) (G : Polynomial (kO p D)) :
    cMapE1 p D e1 (G.map (kO p D).subtype) = G.map (phi p D he) := by
  ext n
  rw [cMap_coeff p D he, coeff_map, coeff_map]
  rfl

theorem exists_isPrimitiveRoot_mem_kP {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) (hl : l.Prime) (hpl : p ≠ l)
    (hOm : OmAx l D) (a : ℕ) : ∃ z ∈ constantFieldImage p D he, IsPrimitiveRoot z (l ^ a) := by
  obtain ⟨z, hz⟩ := hOm.1 a
  have hcop : Nat.Coprime p (l ^ a) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes (Fact.out) hl).2 hpl)
  set n := Nat.totient (l ^ a)
  have hn : 1 ≤ n := Nat.totient_pos.2 (pow_pos hl.pos a)
  have hmod : p ^ n ≡ 1 [MOD l ^ a] := Nat.ModEq.pow_totient hcop
  have hzk : z ∈ algebraicConstants p D := by
    refine ⟨n, hn, ?_⟩
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    obtain ⟨k, hk⟩ : l ^ a ∣ p ^ n - 1 := (Nat.modEq_iff_dvd' h1).1 hmod.symm
    calc z ^ (p ^ n) = z ^ (p ^ n - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel h1]
      _ = z := by rw [hk, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  refine ⟨e1 z, e1_mem p D he hzk, ?_⟩
  have hz' : IsPrimitiveRoot (⟨z, hzk⟩ : kO p D) (l ^ a) :=
    IsPrimitiveRoot.of_map_of_injective (f := (kO p D).subtype) hz Subtype.val_injective
  exact hz'.map_of_injective (phi p D he).injective

theorem eval_ne {P : Polynomial D.Om} (hP : P ≠ 0) (hc : ∀ n, P.coeff n ∈ algebraicConstants p D) {t : D.Om}
    (ht : t ∉ algebraicConstants p D) : P.eval t ≠ 0 := fun h => ht (FrobeniusPeriodicSubfield.mem_of_root (F := D.Om) p hP hc h)

end ConstantsPolynomialPullback
end G
end PadicSections
