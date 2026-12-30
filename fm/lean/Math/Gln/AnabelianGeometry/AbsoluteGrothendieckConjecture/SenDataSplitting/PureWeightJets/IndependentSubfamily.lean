import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.VanishingOrder

namespace AbsoluteGrothendieck.W71.Js
noncomputable section

theorem exists_subfamily_unique_coefficients {CC : Type} [Field CC] {V : Type} [AddCommGroup V] [Module CC V] {N : ℕ} (x : Fin N → V)
    (y : V) (hy : y ∈ Submodule.span CC (Set.range x)) :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ → Fin N) (lam : κ → CC), ∑ t, lam t • x (b t) = y ∧
      ∀ (a : CC) (mu : κ → CC), ∑ t, mu t • x (b t) = a • y → ∀ t, mu t = a * lam t := by
  obtain ⟨κ, b, hb, hsp, hli⟩ := exists_linearIndependent' CC x
  have : Finite κ := Finite.of_injective b hb
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [← hsp, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨lam, hlam⟩ := hy
  refine ⟨κ, inferInstance, b, lam, hlam, fun a mu h1 t => ?_⟩
  have e : ∑ t, (a * lam t) • x (b t) = a • y := by
    rw [← hlam, Finset.smul_sum]
    simp only [mul_smul, Function.comp_apply]
  have h2 : ∑ t, (mu t - a * lam t) • (x ∘ b) t = 0 := by
    simp only [Function.comp_apply, sub_smul, Finset.sum_sub_distrib]
    rw [h1, e, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h2 t)

end
end AbsoluteGrothendieck.W71.Js
