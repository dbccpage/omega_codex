import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EqualIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakTransferMultisetCounting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers

theorem pure (hbal : ComplexPlaces.SignedRootCountBalance) (r : ℕ) (Q : ℝ) (hQ : 1 < Q) (n : Fin r → ℕ) (α : Fin r → List ℂ) (p : Fin r → Multiset ℂ) (M : List ℂ) (o : Fin r → ℂ → ℤ)
    (h0 : ∀ j, (0 : ℂ) ∉ α j ∧ (0 : ℂ) ∉ p j ∧ (α j).length ≤ n j) (hM : (0 : ℂ) ∉ M) (hn : M.length = ∑ j, n j)
    (ho : ∀ j, ∀ z ≠ 0, o j z = ((α j).count z : ℤ) - (α j).count (z / Q) - (p j).count z)
    (hs : ∀ z ≠ 0, ∑ j, o j z = ((M.count z : ℕ) : ℤ) - M.count (z / Q)) :
    (∀ j, (α j).length = n j) ∧ ∑ j, (α j : Multiset ℂ) = (M : Multiset ℂ) := by
  obtain ⟨-, h2, h3⟩ := hbal (Fin r) Unit Finset.univ Finset.univ Q (fun _ => 1) (fun _ => 1) (fun j => (α j : Multiset ℂ)) p (fun _ => (M : Multiset ℂ)) hQ
    (fun j _ => ⟨one_pos, by simpa using (h0 j).1, (h0 j).2.1⟩) (fun _ _ => ⟨one_pos, by simpa using hM⟩)
    (by
      intro z hz
      simp only [pow_one, Finset.univ_unique, Finset.sum_singleton, Multiset.coe_count]
      rw [← hs z hz]
      exact Finset.sum_congr rfl fun j _ => (ho j z hz).symm)
  simp only [pow_one, one_mul, Finset.univ_unique, Finset.sum_singleton, Multiset.coe_count, Multiset.coe_card] at h2 h3
  constructor
  · have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => (α j).length) (g := n) fun j _ => (h0 j).2.2).1 (by rw [h3, hn])
    exact fun j => this j (Finset.mem_univ j)
  · ext z
    rw [Multiset.count_sum']
    by_cases hz : z = 0
    · subst hz
      rw [Multiset.coe_count, List.count_eq_zero_of_not_mem hM]
      exact Finset.sum_eq_zero fun j _ => by rw [Multiset.coe_count, List.count_eq_zero_of_not_mem (h0 j).1]
    · simpa only [Multiset.coe_count] using h2 z hz

end GeneralLinearForms.Proofs₂.WeakTransferMultisetCounting
