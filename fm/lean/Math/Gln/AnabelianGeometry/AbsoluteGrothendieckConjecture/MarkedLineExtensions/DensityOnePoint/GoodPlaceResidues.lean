import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.UnitResidues

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity WithZero
noncomputable section

variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ}
  {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K] {y : Fin (m + 2) → K}
  {d : Fin (m + 2) → Fin (m + 2) → Hat k} {v : HeightOneSpectrum (𝓞 k)}
  {w : Valuation K (WithZero (Multiplicative ℤ))}

theorem go_res (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hd : Dcl pr ε x d) (hG : Good pr ε x v K w y)
    (hord : ∀ i j : Fin (m + 2), i < j → ∀ M : ℕ+, ((M : ℕ) : ℤ) ∣ ord v ((d i j).1 M)) :
    ∃ a : Fin (m + 2) → 𝓞 k, a 0 = 0 ∧ a 1 = 1 ∧ ∀ i j : Fin (m + 2), i < j → Res (d i j) v (a j - a i) := by
  obtain ⟨hI, hy, hlev, hu⟩ := hG
  have hdiv : ∀ i j : Fin (m + 2), i < j → ∀ M : ℕ+, ((M : ℕ) : ℤ) ∣ log (v.valuation k ((d i j).1 M : k)) :=
    fun i j hij M => by have := hord i j hij M; unfold ord at this; exact dvd_neg.1 this
  have hW : ∀ i j : Fin (m + 2), i < j → w (uu y i j) = 1 :=
    fun i j hij => valuation_coordinate_eq_one hL he hM hy hd hI hu i j hij (hdiv i j hij)
  choose a ha0 ha1 ha using exists_integer_residue_coordinate hI hy (fun j hj => hW 0 j hj)
  refine ⟨a, ha0 0 rfl, ha1 1 rfl, fun i j hij => ?_⟩
  have eT : algebraMap k K ((a j - a i : 𝓞 k) : k) = algebraMap k K (a j : k) - algebraMap k K (a i : k) := by
    simp
  have hT : w (uu y i j - algebraMap k K ((a j - a i : 𝓞 k) : k)) < 1 := by
    have e : uu y i j - algebraMap k K ((a j - a i : 𝓞 k) : k) =
        (uu y 0 j - algebraMap k K (a j : k)) - (uu y 0 i - algebraMap k K (a i : k)) := by
      rw [eT, uu_eq_sub y i j]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (ha j) (ha i))
  have hn : a j - a i ∉ v.asIdeal := by
    rw [← valuation_lt_one_iff_mem_asIdeal hI]
    have : w (algebraMap k K ((a j - a i : 𝓞 k) : k)) = w (uu y i j) :=
      Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap, hW i j hij]; exact hT)
    rw [this, hW i j hij]; exact lt_irrefl 1
  exact ⟨hord i j hij, hn, fun M hN => exists_valuation_mul_pow_sub_lt_one hL he hM hy hd hI i j hij (hW i j hij) _ hT M hN (hlev M hN)⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
