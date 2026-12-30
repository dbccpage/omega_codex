import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.FourierSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.St_four → ReductionTheory.St_mat → ReductionTheory.St_rep → St_co1 → St_co2 → CoefficientColumnMeanZero → AsaiCoefficientTower := by
  intro hpsi havg hfour hmat hrep h1 h2 h3 k k' _ _ _ _ _ _ _ n X Φ cΦ hΦ hc Hav
  have hmA := hmat (Ad k) n
  have hmA' := hmat (Ad k') n
  have hmk := hmat k n
  have eA : ∀ (p : ℕ) (g : G k n), co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g) = co X.c p (Φ (lastRow₄ g)) (J X.toExt n g) :=
    fun p g => by rw [j_eq hmA']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _
    obtain ⟨L, -, hL⟩ := (h1 k' n X.c).clm p
    have : Continuous fun g : G k n => (L (Φ (lastRow₄ g))) (J X.toExt n g) :=
      Continuous.eval (L.continuous.comp (cΦ.comp continuous_adelic_lastRow)) (cont_J _)
    refine Continuous.measurable ?_
    simpa only [hL, eA] using this
  · intro p hp γ g hγ
    show co X.c p (Φ (lastRow₄ (rat γ * g))) (X.j le_rfl (rat γ * g)) = co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)
    rw [eA, eA, lastRow_mul_of_qs hmA hp (qs_rational hmk hγ), map_mul, J_rat]
    exact (h2 k' n X.c _ (hΦ _).1 p).1 _ _ (((hmk.map k' (algebraMap k k')).2.2.2 γ).2.2.1 p hγ)
  · intro p hp y g hy
    show co X.c p (Φ (lastRow₄ (y * g))) (X.j le_rfl (y * g)) = co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)
    rw [eA, eA, lastRow_mul_of_qs hmA hp (mirabolic_zs hmA hy), map_mul,
      (h2 k' n X.c _ (hΦ _).1 p).2.1 _ _ (((hmA.map (Ad k') X.ι).2.2.2 y).2.2.2 (p + 1) hy),
      ((hmA.map (Ad k') X.ι).2.2.2 y).2.1 p, hc, one_mul]
  · intro p hp hp0 g hs
    have e1 : ∀ ξ : NonzeroVector k p, co X.c (p - 1) (Φ (lastRow₄ (rat (up hp.le (rep ξ.1)) * g))) (X.j le_rfl (rat (up hp.le (rep ξ.1)) * g)) =
        co X.c (p - 1) (Φ (lastRow₄ g)) (rat (up hp.le (GeneralLinearFieldInclusion k k' p (rep ξ.1))) * J X.toExt n g) := by
      intro ξ
      rw [eA, lastRow_mul_of_qs hmA hp (qs_rational hmk (qs_upperLeft_embedding hmk (hmat k p) hp.le _)), map_mul, J_rat, Jk_up_eq_up_Jk hmk]
    have e2 : ∀ x : Fin p → Ad k, co X.c p (Φ (lastRow₄ (col p x * g))) (X.j le_rfl (col p x * g)) =
        co X.c p (Φ (lastRow₄ g)) (col p (X.ι ∘ x) * J X.toExt n g) := by
      intro x
      rw [eA, lastRow_mul_of_qs hmA hp (mirabolic_zs hmA (hmA.col p x 0).1), map_mul, J_col hmA]
    simp only [e1, e2] at hs ⊢
    exact core hpsi havg hfour hmat hrep h1 h2 h3 X hc Hav _ (hΦ _) p hp hp0 _ hs

end GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
