import Gln.ArtinConjecture.AllFields.EveryField.Operators.StraightCycle.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CurvedCycle.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.GaussianIntegralDefs
open Filter Topology NumberField
namespace ArtinAllFields.EF.Op.CurvedCycle
variable {k I D : Type} (L : Type) [Field k] [NumberField k] [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {σ : k →+* ℂ} (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) (δ : Module.Basis D ℚ (I → k))
include hk hσ

theorem straight_eq (o : L ⊕ I ⊕ I ≃ D ⊕ L) : ∃ e : ℤˣ, ∀ n : ℕ, n ≠ 0 → ∀ G : Data L σ (n • δ ·), ∀ c ≥ 1, G.curveThetaIntegral c o = e • G.straight 1 :=
  (StraightCycle.straight_eq o hk hσ).imp fun _ h _ _ G c l => h _ G c (one_pos.trans_le l)

theorem tendsto_curveThetaIntegral (o : L ⊕ I ⊕ I ≃ D ⊕ L) :
    ∃ e : ℤˣ, ∀ n : ℕ, n ≠ 0 → ∀ G : Data L σ (n • δ ·), Tendsto (G.curveThetaIntegral · o) atTop (𝓝 (e • G.value)) := Cv.tendsto_curveThetaIntegral o hk hσ δ

theorem main : ∃ e : ℤˣ, ∀ n : ℕ, n ≠ 0 → ∀ G : Data L σ (n • δ ·), G.straight 1 = e • G.value := by
  have o : L ⊕ I ⊕ I ≃ D ⊕ L := Fintype.equivOfCardEq (by
    simp [← Module.finrank_eq_card_basis δ, Module.finrank_pi_fintype, hk]; omega)
  obtain ⟨e, h⟩ := straight_eq L hk hσ δ o
  obtain ⟨e', h'⟩ := tendsto_curveThetaIntegral L hk hσ δ o
  refine ⟨e⁻¹ * e', fun n hn G => ?_⟩
  rw [mul_smul, eq_inv_smul_iff]
  exact tendsto_nhds_unique (tendsto_atTop_of_eventually_const (h n hn G)) (h' n hn G)

end ArtinAllFields.EF.Op.CurvedCycle
