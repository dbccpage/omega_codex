import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AlgebraicCountable

open Polynomial Cardinal

theorem alg_of_mono {K : Type} [Field K] (A : ℕ → Set K) (hA : Monotone A) (B : Set K)
    (hB : B ⊆ ⋃ N, A N) {c : K} (hc : IsAlgebraic (Subfield.closure B) c) :
    ∃ N, IsAlgebraic (Subfield.closure (A N)) c := by
  have hdir : Directed (· ≤ ·) (fun N => Subfield.closure (A N)) :=
    Monotone.directed_le (fun a b h => Subfield.closure_mono (hA h))
  have hle : Subfield.closure B ≤ ⨆ N, Subfield.closure (A N) := by
    rw [Subfield.closure_le]
    intro b hb
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (hB hb)
    exact le_iSup (fun N => Subfield.closure (A N)) N (Subfield.subset_closure hN)
  obtain ⟨p, hp0, hpc⟩ := hc
  have hcoef : ∀ n, ∃ N, ((p.coeff n : Subfield.closure B) : K) ∈ Subfield.closure (A N) :=
    fun n => (Subfield.mem_iSup_of_directed hdir).1 (hle (p.coeff n).2)
  choose Nf hNf using hcoef
  set M := p.support.sup Nf with hM
  have hlift : p.map (algebraMap (Subfield.closure B) K) ∈
      Polynomial.lifts (algebraMap (Subfield.closure (A M)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ p.support
    · exact ⟨⟨_, Subfield.closure_mono (hA (Finset.le_sup hn)) (hNf n)⟩, rfl⟩
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.1 hn]
      simp
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.1 hlift
  refine ⟨M, q, ?_, ?_⟩
  · intro h
    apply hp0
    rw [h, Polynomial.map_zero] at hq
    exact (Polynomial.map_eq_zero_iff (algebraMap (Subfield.closure B) K).injective).1 hq.symm
  · rw [aeval_def, ← eval_map, hq, eval_map, ← aeval_def]
    exact hpc

theorem alg_countable {K : Type} [Field K] (C : Set K) (hC : C.Countable) :
    {c : K | IsAlgebraic (Subfield.closure C) c}.Countable := by
  have h1 : #(Subfield.closure C) ≤ ℵ₀ := by
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.2 hC.to_subtype
  have h2 := Algebra.IsAlgebraic.cardinalMk_le_max (Subfield.closure C)
    (algebraicClosure (Subfield.closure C) K)
  have h3 : Countable (algebraicClosure (Subfield.closure C) K) :=
    Cardinal.mk_le_aleph0_iff.1 (h2.trans (max_le h1 le_rfl))
  refine (Set.countable_range (fun y : algebraicClosure (Subfield.closure C) K => (y : K))).mono ?_
  intro c hc
  exact ⟨⟨c, mem_algebraicClosure_iff.2 hc⟩, rfl⟩

end AlgebraicCountable
end G
end PadicSections
