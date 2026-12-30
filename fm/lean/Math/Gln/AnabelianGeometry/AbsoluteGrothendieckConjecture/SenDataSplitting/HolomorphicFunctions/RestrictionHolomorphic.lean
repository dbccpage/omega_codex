import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.MaximalIdealPowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.TorsionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Lemmas

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.W71.Ch Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {Ξ : Finset (Fin h → ℤ_[p])}

theorem fn_lim {K : ℕ} (hK : 0 < K) (f : padicComplexPowerSeries p h)
    (hf : ∀ ρ ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) :
    Tendsto (fun d : Fin h →₀ ℕ => ‖MvPowerSeries.coeff d f‖ * ((1 : ℝ) / 2) ^ (d.degree / K)) cofinite (𝓝 0) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have ha : (0 : ℝ) < 1 / (2 * K) := by positivity
  have ha1 : (1 : ℝ) / (2 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨ρ, hρ, hle⟩ := AbsoluteGrothendieck.SenFunctionGaussPoints.U.a4_radius_above (p := p) (r := 1 + -(1 / (2 * K))) (by linarith)
  have hρ1 : ρ ≤ 1 := hρ.2.1.le
  have hρ0 : 0 ≤ ρ := le_trans (by linarith) hle
  have hK2 : 1 / 2 ≤ ρ ^ K := by
    have h1 := one_add_mul_le_pow (a := -(1 / (2 * (K : ℝ)))) (by linarith) K
    have h2 : 1 + (K : ℝ) * -(1 / (2 * K)) = 1 / 2 := by field_simp; ring
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) hle K)
  have hT : Tendsto (fun d : Fin h →₀ ℕ => ‖MvPowerSeries.coeff d f‖ * d.prod fun _ e => ρ ^ e) cofinite (𝓝 0) :=
    hf ρ hρ
  have h3 := hT.const_mul 2
  rw [mul_zero] at h3
  refine squeeze_zero (fun d => by positivity) (fun d => ?_) h3
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  obtain ⟨n, hn⟩ : ∃ n, n = d.degree := ⟨_, rfl⟩
  rw [← hn]
  have h4 : ((1 : ℝ) / 2) ^ (n / K) ≤ (ρ ^ K) ^ (n / K) := pow_le_pow_left₀ (by norm_num) hK2 _
  have h5 : ρ ^ n = (ρ ^ K) ^ (n / K) * ρ ^ (n % K) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h6 : 1 / 2 ≤ ρ ^ (n % K) := hK2.trans (pow_le_pow_of_le_one hρ0 hρ1 (Nat.mod_lt n hK).le)
  have h7 : 0 ≤ (ρ ^ K) ^ (n / K) := by positivity
  rw [h5]
  nlinarith

theorem exists_rep_onS_hasSum [CompleteSpace CC] (hio : ∀ a, ‖io a‖ = ‖a‖) (S : fn_Set io β r Ξ) (f : padicComplexPowerSeries p h)
    (hf : ∀ ρ ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) :
    ∃ G, Rep β r (onS io β f) Ξ G ∧
      ∃ R : (Fin h →₀ ℕ) → (Fin h → ℤ_[p]) → PowerSeries CC, (∀ d, Rep β r (fn_M β d) Ξ (R d)) ∧
        ∀ ξ ∈ Ξ, HasSum (fun d => io (MvPowerSeries.coeff d f) * PowerSeries.coeff 0 (R d ξ))
          (PowerSeries.coeff 0 (G ξ)) := by
  obtain ⟨K, hK, hM⟩ := exists_hasBoundedRep_monomial_degree S
  have hl := fn_lim hK f hf
  obtain ⟨B, hB⟩ := hl.bddAbove_range_of_cofinite
  obtain ⟨G, h1, -, h2⟩ := fn_series S (fun d => io (MvPowerSeries.coeff d f)) _ hM
    (hl.congr fun d => by rw [hio]) (le_max_right B 0)
    (fun d => by rw [hio]; exact (hB ⟨d, rfl⟩).trans (le_max_left _ _)) (onS io β f) (coeff_onS_eq_finsum io β f)
  exact ⟨G, h1, h2⟩

theorem fn_hol [CompleteSpace CC] [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (f : padicComplexPowerSeries p h)
    (hf : ∀ ρ ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) : Hol β (onS io β f) := by
  intro r' hr'
  obtain ⟨r, hle, hr, -, hrω⟩ := fn_radius hio hβ r'
  obtain ⟨Ξ, -, hΞ⟩ := fn_Xi hio hβ hr
  obtain ⟨G, hG, -⟩ := exists_rep_onS_hasSum hio ⟨fn_padic io hio, hβ, hr, hrω, hΞ⟩ f hf
  exact ⟨Ξ, G, hG.1, fun a ha => fn_conv_mono hr'.le hle (hG.2 a ha)⟩

theorem fn_val_M [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {ψ : AddChar (Fin h → ℤ_[p]) CC}
    (hψ : Tors β ψ) (d : Fin h →₀ ℕ) :
    Hol β (fn_M β d) ∧ val β ψ (fn_M β d) = ∏ i, (ψ (Pi.single i 1) - 1) ^ d i := by
  classical
  obtain ⟨l0, l1, -⟩ := pointMap_padicInt_linear hβ
  obtain ⟨-, -, hv, hC, -, hE⟩ := val_add_mul_C_X_es hio hβ ψ hψ
  have h1 : Hol β (1 : PowerSeries CC) ∧ val β ψ (1 : PowerSeries CC) = 1 := by
    have := And.intro (hol_C₂ l0 1) (hC 1)
    rwa [map_one] at this
  have hm : ∀ {F H : PowerSeries CC} {a b : CC}, Hol β F ∧ val β ψ F = a → Hol β H ∧ val β ψ H = b →
      Hol β (F * H) ∧ val β ψ (F * H) = a * b := fun hF hH =>
    ⟨fun r hr => (holR_add_mul_derivative l1 r hr _ _ (hF.1 r hr) (hH.1 r hr)).2.1, by rw [(hv _ _ hF.1 hH.1).2, hF.2, hH.2]⟩
  have hY : ∀ i, Hol β (fn_Y β i) ∧ val β ψ (fn_Y β i) = ψ (Pi.single i 1) - 1 := by
    intro i
    have e : fn_Y β i = es (β (Pi.single i 1)) + PowerSeries.C (-1) := by rw [fn_Y, map_neg, map_one, sub_eq_add_neg]
    rw [e]
    exact ⟨fun r hr => (holR_add_mul_derivative l1 r hr _ _ (eigensection_hol_es _ r hr) (hol_C₂ l0 _ r hr)).1, by
      rw [(hv _ _ (eigensection_hol_es _) (hol_C₂ l0 _)).1, hE, hC, sub_eq_add_neg]⟩
  have hP : ∀ i n, Hol β (fn_Y β i ^ n) ∧ val β ψ (fn_Y β i ^ n) = (ψ (Pi.single i 1) - 1) ^ n := by
    intro i n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact h1
    | succ n ih => rw [pow_succ, pow_succ]; exact hm ih (hY i)
  rw [fn_M_eq]
  induction (Finset.univ : Finset (Fin h)) using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact h1
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact hm (hP i _) ih
end
end AbsoluteGrothendieck.W71.Fn
