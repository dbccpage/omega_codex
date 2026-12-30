import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

theorem th_Bd_zero (K : ℝ) : L.Bd r 0 K := Bd_zero_of L 0 (fun i j => by simp) K

theorem th_Bd_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → Fin R → LeafSeriesFractionField m CC) (K : ℝ)
    (hF : ∀ i ∈ s, L.Bd r (F i) K) : L.Bd r (∑ i ∈ s, F i) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using th_Bd_zero L K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := classNormLe_add L hr (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    rwa [max_self] at h1

theorem localizedNormLe_C (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (c : CC) :
    NLe L.β r (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) ‖c‖ :=
  NLe_of_HLe (HLe_C (additiveForm_apply_zero hβ) c)

theorem th_Bd_C_smul (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (c : CC)
    {ψ : Fin R → LeafSeriesFractionField m CC} {K : ℝ} (hψ : L.Bd r ψ K) :
    L.Bd r ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ) (‖c‖ * K) :=
  classNormLe_smul L hr expSeries_mul_expSeries hβ (localizedNormLe_C L hβ c) hψ

theorem th_Bd_pol_sum (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b)
    {γ : CC} {μ K B0 : ℝ} (hK : 0 ≤ K) {v : Fin R → LeafSeriesFractionField m CC}
    (hv : ∀ j : ℕ, L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ) ^ j) v) (K * μ ^ j))
    {ι : Type} (s : Finset ι) (c : ι → CC) (e : ι → ℕ) (hc : ∀ i ∈ s, ‖c i‖ * μ ^ e i ≤ B0) :
    L.Bd r (L.pol (∑ i ∈ s, Polynomial.C (c i) * (Polynomial.X - Polynomial.C γ) ^ e i) v) (B0 * K) := by
  rw [connectionPolynomial_sum]
  refine th_Bd_sum L hr s _ _ fun i hi => ?_
  rw [pol_C_mul]
  refine classNormLe_mono L (hr 0) (th_Bd_C_smul L hr hβ (c i) (hv (e i))) ?_
  calc ‖c i‖ * (K * μ ^ e i) = (‖c i‖ * μ ^ e i) * K := by ring
    _ ≤ B0 * K := mul_le_mul_of_nonneg_right (hc i hi) hK

theorem th_Bd_pol_taylor (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b)
    {γ : CC} {μ K B0 : ℝ} (hK : 0 ≤ K) {v : Fin R → LeafSeriesFractionField m CC}
    (hv : ∀ j : ℕ, L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ) ^ j) v) (K * μ ^ j))
    (P : Polynomial CC) (hP : ∀ k, ‖(Polynomial.taylor γ P).coeff k‖ * μ ^ k ≤ B0) :
    L.Bd r (L.pol P v) (B0 * K) := by
  have e := Polynomial.sum_taylor_eq P γ
  rw [Polynomial.sum_def] at e
  rw [← e]
  exact th_Bd_pol_sum L hr hβ hK hv _ _ (fun k => k) fun k _ => hP k

theorem th_norm_nat_le (n : ℕ) : ‖(n : CC)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance) n

theorem th_shift_poly (γ γ' : CC) (k : ℕ) :
    (Polynomial.X - Polynomial.C γ') ^ k = ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((γ - γ') ^ (k - j) * ((k.choose j : ℕ) : CC)) * (Polynomial.X - Polynomial.C γ) ^ j := by
  have e : (Polynomial.X - Polynomial.C γ' : Polynomial CC) = (Polynomial.X - Polynomial.C γ) + Polynomial.C (γ - γ') := by
    rw [Polynomial.C_sub]; ring
  rw [e, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_natCast]
  ring

theorem th_Bd_shift (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b)
    {γ γ' : CC} {μ K : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K) (hγ : ‖γ' - γ‖ ≤ μ) {v : Fin R → LeafSeriesFractionField m CC}
    (hv : ∀ j : ℕ, L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ) ^ j) v) (K * μ ^ j)) (k : ℕ) :
    L.Bd r (L.pol ((Polynomial.X - Polynomial.C γ') ^ k) v) (K * μ ^ k) := by
  rw [th_shift_poly γ γ' k, mul_comm K]
  refine th_Bd_pol_sum L hr hβ hK hv _ _ (fun j => j) fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : ‖γ - γ'‖ ≤ μ := by rw [norm_sub_rev]; exact hγ
  calc ‖(γ - γ') ^ (k - j) * ((k.choose j : ℕ) : CC)‖ * μ ^ j
      = ‖γ - γ'‖ ^ (k - j) * ‖((k.choose j : ℕ) : CC)‖ * μ ^ j := by rw [norm_mul, norm_pow]
    _ ≤ μ ^ (k - j) * 1 * μ ^ j := by
        gcongr
        exact th_norm_nat_le _
    _ = μ ^ k := by rw [mul_one, ← pow_add, Nat.sub_add_cancel hjk]

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
