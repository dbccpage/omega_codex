import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.FiniteLevels

noncomputable section

namespace PadicSections
namespace G

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP (HE.Cl K) p]

theorem autK_inv_mem_frobeniusFactorialFixedSet {s s' : HE.Cl K → HE.Cl K} (hs : HE.IsInverseConstantAutPair (K := K) p s s') {N : ℕ}
    {x : HE.Cl K} (hx : x ∈ FrobeniusFactorialFixedSet p K N) : s' x ∈ FrobeniusFactorialFixedSet p K N := by
  have hm : Set.MapsTo s (FrobeniusFactorialFixedSet p K N) (FrobeniusFactorialFixedSet p K N) := fun z hz => maps_T hs hz
  have hinj : Set.InjOn s (FrobeniusFactorialFixedSet p K N) := by
    intro a ha b hb hab
    have h1 := (hs.2.2.1 a (frobeniusFactorialFixedSet_sub N ha)).2
    have h2 := (hs.2.2.1 b (frobeniusFactorialFixedSet_sub N hb)).2
    rw [← h1, ← h2, hab]
  have hbij := ((frobeniusFactorialFixedSet_finite (p := p) (K := K) N).injOn_iff_bijOn_of_mapsTo hm).mp hinj
  obtain ⟨z, hz, rfl⟩ := hbij.surjOn hx
  rw [(hs.2.2.1 z (frobeniusFactorialFixedSet_sub N hz)).2]
  exact hz

theorem ultrafilterLimit_lim (U : Ultrafilter ℕ) (s : ℕ → HE.Cl K → HE.Cl K)
    (hs : ∀ n, ∀ N, ∀ x ∈ FrobeniusFactorialFixedSet p K N, s n x ∈ FrobeniusFactorialFixedSet p K N)
    {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) :
    ∃ v, ∀ᶠ n in (U : Filter ℕ), s n x = v := by
  obtain ⟨N, hN⟩ := mem_frobeniusFactorialFixedSet_of_mem_kSet hx
  have huniv : (⋃ v ∈ FrobeniusFactorialFixedSet p K N, {n | s n x = v}) ∈ U := by
    apply Filter.univ_mem'
    intro n
    simp only [Set.mem_iUnion]
    exact ⟨s n x, hs n N x hN, rfl⟩
  obtain ⟨v, -, hv⟩ := (Ultrafilter.finite_biUnion_mem_iff (frobeniusFactorialFixedSet_finite N)).mp huniv
  exact ⟨v, hv⟩

end

open Classical in
def UltrafilterLimitMap {K : Type} [Field K] (U : Ultrafilter ℕ) (s : ℕ → HE.Cl K → HE.Cl K)
    (d : HE.Cl K → HE.Cl K) (x : HE.Cl K) : HE.Cl K :=
  if h : ∃ v, ∀ᶠ n in (U : Filter ℕ), s n x = v then h.choose else d x

theorem ultrafilterLimitMap_spec {K : Type} [Field K] (U : Ultrafilter ℕ) (s : ℕ → HE.Cl K → HE.Cl K)
    (d : HE.Cl K → HE.Cl K) {x : HE.Cl K} (h : ∃ v, ∀ᶠ n in (U : Filter ℕ), s n x = v) :
    ∀ᶠ n in (U : Filter ℕ), s n x = UltrafilterLimitMap U s d x := by
  unfold UltrafilterLimitMap
  rw [dif_pos h]
  exact h.choose_spec

theorem mem_kSet_of_pow_prime_pow_eq_one₂ {p l : ℕ} [hp : Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {K : Type}
    [Field K] {z : HE.Cl K} {c : ℕ} (hz : z ^ (l ^ c) = 1) : z ∈ HE.kSet (K := K) p := by
  by_cases h1 : l ^ c = 1
  · rw [h1, pow_one] at hz
    exact ⟨1, le_rfl, by rw [hz, one_pow]⟩
  have hcop : Nat.Coprime p (l ^ c) :=
    Nat.Coprime.pow_right c ((Nat.coprime_primes hp.out hl).mpr hpl)
  have hmod := Nat.ModEq.pow_totient hcop
  refine ⟨Nat.totient (l ^ c), Nat.totient_pos.mpr (pow_pos hl.pos c), ?_⟩
  rw [← Nat.div_add_mod (p ^ Nat.totient (l ^ c)) (l ^ c), pow_add, pow_mul, hz, one_pow,
    one_mul, hmod, Nat.one_mod_eq_one.mpr h1, pow_one]

end G
end PadicSections
