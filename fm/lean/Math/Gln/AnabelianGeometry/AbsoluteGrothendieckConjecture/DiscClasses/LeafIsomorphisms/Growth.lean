import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.RowConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TwistNorm

namespace AbsoluteGrothendieck.DiscClassDeformation.LeafIsomorphisms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ}

def isRestrictedOverPowNormLe (r : Fin (m + 1) → ℝ) (c : LeafSeriesFractionField m CC) (B : ℝ) : Prop :=
  ∃ (A : ℕ) (g : PS m CC), c * sK m CC ^ A = ik g ∧ HasGaussNormLe r g (B * r 0 ^ A)

theorem euler_s_pow₂ {w : Fin (m + 1) → ℤ} (hw : w 0 = 1) (A : ℕ) :
    EulerDerivationFractionField w (sK m CC ^ A) = (A : LeafSeriesFractionField m CC) * sK m CC ^ A := by
  induction A with
  | zero => simp [fractionEuler_one]
  | succ n ih => rw [pow_succ, fractionEuler_mul, ih, fractionEuler_sK w hw]; push_cast; ring

theorem isRestrictedOverPowNormLe_inv_s_mul_euler {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 < r i) {w : Fin (m + 1) → ℤ} (hw : w 0 = 1) {μ : ℝ}
    (h1 : 1 ≤ μ * r 0) {c : LeafSeriesFractionField m CC} {B : ℝ} (hc : isRestrictedOverPowNormLe r c B) : isRestrictedOverPowNormLe r ((sK m CC)⁻¹ * EulerDerivationFractionField w c) (B * μ) := by
  obtain ⟨A, g, e, hg⟩ := hc
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  have h0 := Le_nonneg (fun i => (hr i).le) hg
  refine ⟨A + 1, WeightedEulerOperator w g - MvPowerSeries.C (A : CC) * g, ?_, ?_⟩
  · have e2 := congrArg (EulerDerivationFractionField w) e
    rw [fractionEuler_mul, euler_s_pow₂ hw, fractionEuler_toFraction] at e2
    rw [map_sub, map_mul, ← e2, ← e, map_natCast, map_natCast, pow_succ]
    field_simp
    ring
  · have a1 := le_seriesEuler_of_le w (fun i => (hr i).le) hg
    have a2 := gaussLe_mul (fun i => (hr i).le) (gaussLe_C (r := r) (A : CC)) hg
    refine gaussLe_mono (gaussLe_sub (fun i => (hr i).le) a1 a2) ?_
    have a3 : ‖(A : CC)‖ * (B * r 0 ^ A) ≤ B * r 0 ^ A :=
      mul_le_of_le_one_left h0 (IsUltrametricDist.norm_natCast_le_one CC A)
    rw [max_eq_left a3]
    calc B * r 0 ^ A ≤ (B * r 0 ^ A) * (μ * r 0) := le_mul_of_one_le_right h0 h1
      _ = _ := by ring

theorem isRestrictedOverPowNormLe_mul {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 < r i) {c c' : LeafSeriesFractionField m CC} {B B' : ℝ} (hc : isRestrictedOverPowNormLe r c B)
    (hc' : isRestrictedOverPowNormLe r c' B') : isRestrictedOverPowNormLe r (c * c') (B * B') := by
  obtain ⟨A, g, e, hg⟩ := hc
  obtain ⟨A', g', e', hg'⟩ := hc'
  refine ⟨A + A', g * g', by rw [map_mul, ← e, ← e']; ring, ?_⟩
  convert gaussLe_mul (fun i => (hr i).le) hg hg' using 1
  ring

theorem is_grow (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 < r i)
    (ha : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (hw : L.w 0 = 1) {μ : ℝ} (hμ : 0 < μ) (h1 : 1 ≤ μ * r 0)
    (hW : ∀ ψ ∈ L.W0, L.LeafThetaConnection ψ ∈ L.W0) (y : CC) (u η : LeafSeriesFractionField m CC) (hu : isRestrictedOverPowNormLe r u 1) (hη : isRestrictedOverPowNormLe r η μ) (K : ℝ)
    (hK : 0 ≤ K) (w : ℕ → Fin R → LeafSeriesFractionField m CC) (hb : ∀ l, L.Bd r (w l) (K * μ ^ l))
    (hs : ∀ l, L.na (w l) - (ik (MvPowerSeries.C y) : LeafSeriesFractionField m CC) • w l - u • w (l + 1) - η • w l ∈ L.W0) (k : ℕ) :
    L.Bd r (L.pol ((Polynomial.X - Polynomial.C y) ^ k) (w 0)) (K * μ ^ k) := by
  let S : ℕ → AddSubgroup (Fin R → LeafSeriesFractionField m CC) := fun k => AddSubgroup.closure
    {ψ | ψ ∈ L.W0 ∨ ∃ (l j : ℕ) (c : LeafSeriesFractionField m CC), l + j = k ∧ isRestrictedOverPowNormLe r c (μ ^ j) ∧ ψ = c • w l}
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hD : ∀ ψ, L.pol (Polynomial.X - Polynomial.C y) ψ = L.na ψ - (ik (MvPowerSeries.C y) : LeafSeriesFractionField m CC) • ψ :=
    fun ψ => by
      rw [sub_eq_add_neg, ← map_neg, connectionPolynomial_add, connectionPolynomial_X, connectionPolynomial_C, map_neg, map_neg, neg_smul, ← sub_eq_add_neg]
  have b1 : ∀ k, ∀ ψ ∈ S k, L.Bd r ψ (K * μ ^ k) := fun k ψ hψ => by
    induction hψ using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨l, j, c, rfl, ⟨A, g, e, hg⟩, rfl⟩
      · exact Bd_of_mem_W0 L hx _
      · have := classNormLe_smul L hr' expSeries_mul_expSeries ha ⟨A, g, e, HLe_of_Le (additiveForm_apply_zero ha) hg⟩ (hb l)
        convert this using 1
        ring
    | zero => exact Bd_of_mem_W0 L L.W0.zero_mem _
    | add x y _ _ hx hy => simpa using classNormLe_add L hr' hx hy
    | neg x _ hx => exact classNormLe_neg L hx
  have b2 : ∀ k, ∀ ψ ∈ S k, L.pol (Polynomial.X - Polynomial.C y) ψ ∈ S (k + 1) := fun k ψ hψ => by
    induction hψ using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨l, j, c, rfl, hc, rfl⟩
      · exact AddSubgroup.subset_closure (Or.inl (connectionPolynomial_mem_of_stable L L.W0 (fun ψ h => nabla_mem_of_theta_stable L _ hW h) _ hx))
      · have e : L.pol (Polynomial.X - Polynomial.C y) (c • w l) = ((sK m CC)⁻¹ * EulerDerivationFractionField L.w c) • w l +
            (c * u) • w (l + 1) + (c * η) • w l +
            c • (L.na (w l) - (ik (MvPowerSeries.C y) : LeafSeriesFractionField m CC) • w l - u • w (l + 1) - η • w l) := by
          rw [hD]
          unfold LeafModule₂.na
          rw [rowTheta_smul]
          funext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e]
        refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> apply AddSubgroup.subset_closure
        · exact Or.inr ⟨l, j + 1, _, rfl, by rw [pow_succ]; exact isRestrictedOverPowNormLe_inv_s_mul_euler hr hw h1 hc, rfl⟩
        · exact Or.inr ⟨l + 1, j, _, by ring, by simpa using isRestrictedOverPowNormLe_mul hr hc hu, rfl⟩
        · exact Or.inr ⟨l, j + 1, _, rfl, by rw [pow_succ]; exact isRestrictedOverPowNormLe_mul hr hc hη, rfl⟩
        · exact Or.inl (L.W0.smul_mem _ (hs l))
    | zero =>
      exact AddSubgroup.subset_closure
        (Or.inl (connectionPolynomial_mem_of_stable L L.W0 (fun ψ h => nabla_mem_of_theta_stable L _ hW h) _ L.W0.zero_mem))
    | add x y _ _ hx hy => rw [pol_add_right]; exact add_mem hx hy
    | neg x _ hx =>
      have e : -x = (ik (MvPowerSeries.C (-1 : CC)) : LeafSeriesFractionField m CC) • x := by simp
      rw [e, pol_smulC, map_neg, map_neg, map_one, map_one, neg_one_smul]
      exact neg_mem hx
  refine b1 k _ ?_
  induction k with
  | zero =>
    rw [pow_zero, connectionPolynomial_one]
    exact AddSubgroup.subset_closure (Or.inr ⟨0, 0, 1, rfl, ⟨0, 1, by simp, by simpa using gaussLe_one₂ r⟩, by simp⟩)
  | succ n ih => rw [pow_succ', connectionPolynomial_mul]; exact b2 n _ ih

end
end AbsoluteGrothendieck.DiscClassDeformation.LeafIsomorphisms
