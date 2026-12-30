import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitsOfForms.Supports
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.Descent

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open AbsoluteGrothendieck.L0 Filter Topology MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [NontriviallyNormedField Ω] [Algebra ℂ_[p] Ω] {n δ : ℕ}
  {U : Ultrafilter ℕ} {Cht : ℕ → BigradedPolynomial p n} {Ch : BigradedPolynomial p n}

omit [Fact p.Prime] [Algebra ℂ_[p] Ω] in
theorem lm_dot_tend {F : Filter ℕ} {at' bt : ℕ → Fin n → Ω} {a b : Fin n → Ω} (ha : Tendsto at' F (𝓝 a))
    (hb : Tendsto bt F (𝓝 b)) : Tendsto (fun t => ∑ j, at' t j * bt t j) F (𝓝 (∑ j, a j * b j)) :=
  tendsto_finsetSum _ fun j _ => ((tendsto_pi_nhds.mp ha) j).mul ((tendsto_pi_nhds.mp hb) j)

theorem isSymmetricUpToScalar_of_tendsto (hiso : ∀ a, ‖algebraMap ℂ_[p] Ω a‖ = ‖a‖) (hF : ∀ᶠ t in (U : Filter ℕ), SplitsOnHyperplanes p Ω δ (Cht t))
    (hco : ∀ m, Tendsto (fun t => (Cht t).coeff m) (U : Filter ℕ) (𝓝 (Ch.coeff m))) : IsSymmetricUpToScalar p Ch := by
  have hB : ∀ᶠ t in (U : Filter ℕ), IsBihomogeneous₂ p δ (Cht t) := hF.mono fun _ h => h.2.1
  have key : ∀ σ : ℂ_[p], σ ≠ 0 →
      (∀ᶠ t in (U : Filter ℕ), MvPolynomial.rename Sum.swap (Cht t) = MvPolynomial.C σ * Cht t) → IsSymmetricUpToScalar p Ch := by
    intro σ hσ hev
    refine ⟨σ, hσ, ?_⟩
    have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
    apply MvPolynomial.map_injective (algebraMap ℂ_[p] Ω) (algebraMap ℂ_[p] Ω).injective
    apply MvPolynomial.funext; intro x
    simp only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    rw [MvPolynomial.aeval_rename, map_mul, MvPolynomial.aeval_C]
    have h1 := tendsto_aeval_ultrafilter hiso hB hco (tendsto_const_nhds : Tendsto (fun _ : ℕ => x ∘ Sum.swap) _ _)
    have h2 := (tendsto_aeval_ultrafilter hiso hB hco (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) _ _)).const_mul
      (algebraMap ℂ_[p] Ω σ)
    refine tendsto_nhds_unique h1 (h2.congr' (hev.mono fun t ht => ?_))
    have := congrArg (MvPolynomial.aeval x) ht
    rw [MvPolynomial.aeval_rename, map_mul, MvPolynomial.aeval_C] at this
    exact this.symm
  have hs : ∀ᶠ t in (U : Filter ℕ),
      (MvPolynomial.rename Sum.swap (Cht t) = MvPolynomial.C 1 * Cht t) ∨
      (MvPolynomial.rename Sum.swap (Cht t) = MvPolynomial.C (-1) * Cht t) := by
    refine hF.mono fun t h => ?_
    obtain ⟨c0, -, he⟩ := h.2.2.1
    rcases lm_sq h.1 he with rfl | rfl
    exacts [Or.inl he, Or.inr he]
  rcases Ultrafilter.eventually_or.mp hs with h | h
  · exact key 1 one_ne_zero h
  · exact key (-1) (neg_ne_zero.mpr one_ne_zero) h

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
