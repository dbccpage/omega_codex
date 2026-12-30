import Mathlib

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_monic_lift_of_dvd_map {k K : Type} [Field k] [Field K] [Algebra k K]
    (hK : ∀ a : K, IsAlgebraic k a → a ∈ Set.range (algebraMap k K)) {f : k[X]} (hm : f.Monic)
    {q : K[X]} (hq : q.Monic) (hd : q ∣ f.map (algebraMap k K)) :
    ∃ g : k[X], g.Monic ∧ g.map (algebraMap k K) = q ∧ g ∣ f := by
  have hc : ∀ n, q.coeff n ∈ Set.range (algebraMap k K) := fun n =>
    hK _ (Polynomial.isIntegral_coeff_of_dvd f q hm hq hd n).isAlgebraic
  have hl : q ∈ Polynomial.lifts (algebraMap k K) := (Polynomial.lifts_iff_coeff_lifts q).2 hc
  obtain ⟨g, hg, -, hgm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  refine ⟨g, hgm, hg, ?_⟩
  rw [← hg] at hd
  exact (Polynomial.map_dvd_map (algebraMap k K) (algebraMap k K).injective hgm).1 hd

theorem irreducible_map_of_algebraically_closed_in {k K : Type} [Field k] [Field K] [Algebra k K]
    (hK : ∀ a : K, IsAlgebraic k a → a ∈ Set.range (algebraMap k K)) {f : k[X]} (hm : f.Monic)
    (hi : Irreducible f) : Irreducible (f.map (algebraMap k K)) := by
  have hmm : (f.map (algebraMap k K)).Monic := hm.map _
  rw [hmm.irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h1
    have : f.map (algebraMap k K) = (1 : k[X]).map (algebraMap k K) := by simpa using h1
    have := Polynomial.map_injective _ (algebraMap k K).injective this
    exact hi.not_isUnit (this ▸ isUnit_one)
  · intro a b ha hb hab
    obtain ⟨g, hgm, hg, c, hc⟩ := exists_monic_lift_of_dvd_map hK hm ha ⟨b, hab.symm⟩
    have hdeg : (f.map (algebraMap k K)).natDegree = a.natDegree + b.natDegree := by
      rw [← hab, ha.natDegree_mul hb]
    rw [Polynomial.natDegree_map] at hdeg
    have hga : g.natDegree = a.natDegree := by rw [← hg, Polynomial.natDegree_map]
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hm.ne_zero hc
    rcases hi.isUnit_or_isUnit hc with h | h
    · left; rw [← hga]; exact Polynomial.natDegree_eq_zero_of_isUnit h
    · right
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit h
      have : f.natDegree = g.natDegree + c.natDegree := by
        rw [hc, Polynomial.natDegree_mul hgm.ne_zero hc0]
      omega

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
