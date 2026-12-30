import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem mem_of_forall_algebraMap_mem {K' : Type} [Field K'] (w : ValuationSubring (Cl K')) (x : Cl K')
    (hmem : ∀ c : K', algebraMap K' (Cl K') c ∈ w) : x ∈ w := by
  obtain ⟨p, hp, hpx⟩ := Algebra.IsIntegral.isIntegral (R := K') x
  let f : K' →+* w.toSubring := (algebraMap K' (Cl K')).codRestrict w.toSubring hmem
  have hI : IsIntegral w.toLocalSubring.toSubring x := by
    refine ⟨p.map f, hp.map f, ?_⟩
    exact (Polynomial.eval₂_map (p := p) (f := f) (g := algebraMap w.toSubring (Cl K')) (x := x)).trans hpx
  exact LocalSubring.mem_of_isMax_of_isIntegral w.isMax_toLocalSubring hI

theorem below_ne_top₃ {K' : Type} [Field K'] (w : ValuationSubring (Cl K')) (hw : w ≠ ⊤) :
    below w ≠ ⊤ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro x _
  apply mem_of_forall_algebraMap_mem w x
  intro c
  have : c ∈ below w := h ▸ ValuationSubring.mem_top c
  exact this

theorem algebraMap_mem_valuationSubring_of_finite₂ {ka K' : Type} [Field ka] [Finite ka] [Field K'] [Algebra ka K']
    (v : ValuationSubring K') (x : ka) : algebraMap ka K' x ∈ v := by
  have := Fintype.ofFinite ka
  set a := algebraMap ka K' x
  have hq : 1 < Fintype.card ka := Fintype.one_lt_card
  let P : Polynomial v.toLocalSubring.toSubring := Polynomial.X ^ Fintype.card ka - Polynomial.X
  have hP : P.Monic := Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]; exact_mod_cast hq)
  have hI : IsIntegral v.toLocalSubring.toSubring a := by
    refine ⟨P, hP, ?_⟩
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, a]
    rw [← map_pow, FiniteField.pow_card, sub_self]
  exact LocalSubring.mem_of_isMax_of_isIntegral v.isMax_toLocalSubring hI

theorem below_mem_Pl_of_ne_top {ka K' : Type} [Field ka] [Finite ka] [Field K'] [Algebra ka K']
    (w : ValuationSubring (Cl K')) (hw : w ≠ ⊤) : below w ∈ PlacesOverSubfield (K := K') ka :=
  ⟨below_ne_top₃ w hw, fun x => algebraMap_mem_valuationSubring_of_finite₂ _ x⟩

theorem mem_constants_of_pow_eq_one {K : Type} [Field K] {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) (hpN : ¬ p ∣ N)
    {z : Cl K} (hz : z ^ N = 1) : z ∈ kSet (K := K) p := by
  refine ⟨N.totient, Nat.totient_pos.2 (by omega), ?_⟩
  have hc : Nat.Coprime p N := (hp.coprime_iff_not_dvd).2 hpN
  have hm := Nat.ModEq.pow_totient hc
  have hd := Nat.div_add_mod (p ^ N.totient) N
  rcases Nat.lt_or_ge 1 N with h1 | h1
  · have h2 : p ^ N.totient % N = 1 := by
      rw [hm]; exact Nat.mod_eq_of_lt h1
    rw [h2] at hd
    rw [← hd, pow_add, pow_mul, hz, one_pow, one_mul, pow_one]
  · have : N = 1 := by omega
    subst this
    rw [pow_one] at hz
    rw [hz, one_pow]

end KummerReductionSourceData
end G
end PadicSections
