import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open MeasureTheory

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicUnfoldingChain
open RamanujanSelberg GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SymmetricFunctions

theorem rel_mul {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n p : ℕ} (h : p ≤ n) (A B : G k n → ℂ) (c : G k n → ℂ)
    (hc : ∀ ξ : NonzeroVector k p, ∀ g, c (rat (up h (rep ξ.1)) * g) = c g) (hr : Rel p h A B) :
    Rel p h (fun g => A g * c g) (fun g => B g * c g) := by
  intro g hs
  simp_rw [hc] at hs ⊢
  by_cases h0 : c g = 0
  · simp only [h0, mul_zero]; exact hasSum_zero
  · have hs' : Summable (fun ξ : NonzeroVector k p => ‖B (rat (up h (rep ξ.1)) * g)‖) := by
      have := hs.mul_right (‖c g‖⁻¹)
      have hn : ‖c g‖ ≠ 0 := norm_ne_zero_iff.2 h0
      simpa [norm_mul, mul_assoc, mul_inv_cancel₀ hn] using this
    exact (hr g hs').mul_right (c g)

theorem main : ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_unf → ReductionTheory.ReductionTheoryDef1 → St_chain := by
  intro hM hO hU hV k _ _ _ m A ρ hA hρ hI
  have hl := (hO k m).lnd
  have lnd1 : lnd (1 : G k m) = 0 := by
    have := hl.2.2 1; rwa [map_one] at this
  have lndU : ∀ l (y : G k m), IsUnipotentTrivialColumns₂ l y → lnd y = 0 := by
    intro l y hy
    have hd : Matrix.GeneralLinearGroup.det y = 1 := ((hM (Ad k) m).z0 y).2.2.2.2.2.2 hy.1
    rw [← lnd1]; show ln (Matrix.GeneralLinearGroup.det y) = ln (Matrix.GeneralLinearGroup.det 1); rw [hd, map_one]
  have lndQ : ∀ (γ : GL (Fin m) k) g, lnd (rat γ * g) = lnd g := by
    intro γ g; rw [hl.2.1, hl.2.2, zero_add]
  have lndZ : ∀ l (y : G k m) g, IsUnipotentTrivialColumns₂ l y → lnd (y * g) = lnd g := by
    intro l y g hy; rw [hl.2.1, lndU l y hy, zero_add]
  set F : ℕ → G k m → ℂ := fun p g => A p g * ρ (lnd g) with hF
  have hmeas : ∀ p < m, Measurable (F p) := fun p hp => (hA.meas p hp).mul (hρ.comp hl.1.measurable)
  have hstep : ∀ p, 0 < p → p < m → ∫ g, F p g ∂qm k m p = ∫ g, F (p - 1) g ∂qm k m (p - 1) := by
    intro p hp0 hpm
    have hq : IsInvariantRationalUnipotentFromRow p (F p) := by
      intro γ g hγ; simp only [hF]; rw [hA.invq p hpm γ g hγ, lndQ]
    have hz : IsInvariantUnipotentTrivialColumns (p + 1) (F p) := by
      intro y g hy; simp only [hF]; rw [hA.invariantZ p hpm y g hy, lndZ _ y g hy]
    rw [hV k m p (F p) hpm (hmeas p hpm) hq hz (hI p hpm)]
    have e : ∀ g, avg (fun x : Fin p → Ad k => F p (col p x * g)) =
        (fun g => avg (fun x : Fin p → Ad k => A p (col p x * g)) * ρ (lnd g)) g := by
      intro g
      have : (fun x : Fin p → Ad k => F p (col p x * g)) = fun x => A p (col p x * g) * ρ (lnd g) := by
        funext x; simp only [hF]; rw [lndZ p _ g (((hM (Ad k) m).col p x x).1)]
      rw [this]; unfold avg; exact integral_mul_const _ _
    simp_rw [e]
    have hp1 : p - 1 < m := by omega
    have hB : Measurable (F (p - 1)) := hmeas (p - 1) hp1
    have hBq : IsInvariantRationalUnipotentFromRow (p - 1) (F (p - 1)) := by
      intro γ g hγ; simp only [hF]; rw [hA.invq (p - 1) hp1 γ g hγ, lndQ]
    have hrel := rel_mul hpm.le _ _ (fun g => ρ (lnd g)) (fun ξ g => by show ρ (lnd _) = ρ (lnd g); rw [lndQ]) (hA.rel p hpm hp0)
    exact ((hU k m p hpm.le hp0).2 _ (F (p - 1)) hB hBq (hI (p - 1) hp1) hrel).2
  have hall : ∀ p, p < m → ∫ g, F p g ∂qm k m p = ∫ g, F 0 g ∂qm k m 0 := by
    intro p
    induction p with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [hstep (j + 1) (Nat.succ_pos j) hj, Nat.add_sub_cancel]
      exact ih (by omega)
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; rfl
  · exact hall (m - 1) (by omega)

end GeneralLinearForms.Proofs₂.MirabolicUnfoldingChain
