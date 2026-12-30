import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.HeatEquation.KeyIdentity


open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem partialDeriv_fin_eq_partialDeriv (k : Fin g) (f : (Fin g → ℂ) → ℂ) : pd k f = partialDerivAt k f := rfl

section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem factorial_mul_coeff_taylorSeries (β : σ →₀ ℕ) (G : (σ → ℂ) → ℂ) :
    ((∏ j, (β j).factorial : ℕ) : ℂ) * MvPowerSeries.coeff β (tc G) = β.toMultiset.toList.foldr partialDerivAt G 0 := by
  rw [coeff_taylorSeries_apply, Nat.cast_prod]
  have hne := prod_factorial_cast_ne_zero β
  field_simp

theorem foldr_partialDeriv_add_at_zero {A B : (σ → ℂ) → ℂ} (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (L : List σ) :
    L.foldr partialDerivAt (fun z => A z + B z) 0 = L.foldr partialDerivAt A 0 + L.foldr partialDerivAt B 0 := foldr_partialDeriv_add A B L ⟨hA, hB⟩

theorem foldr_partialDeriv_sub_at_zero {A B : (σ → ℂ) → ℂ} (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (L : List σ) :
    L.foldr partialDerivAt (fun z => A z - B z) 0 = L.foldr partialDerivAt A 0 - L.foldr partialDerivAt B 0 := foldr_partialDeriv_sub A B L ⟨hA, hB⟩

theorem foldr_partialDeriv_const_mul_at_zero (c : ℂ) (A : (σ → ℂ) → ℂ) (L : List σ) :
    L.foldr partialDerivAt (fun z => c * A z) 0 = c * L.foldr partialDerivAt A 0 := congrFun (foldr_partialDeriv_const_mul c A L) 0

theorem foldr_partialDeriv_sum_at_zero {J : Type} (s : Finset J) (c : J → ℂ) (H : J → (σ → ℂ) → ℂ) (L : List σ)
    (h : ∀ j ∈ s, AnalyticAt ℂ (H j) 0) :
    L.foldr partialDerivAt (fun z => ∑ j ∈ s, c j * H j z) 0 = ∑ j ∈ s, c j * L.foldr partialDerivAt (H j) 0 := foldr_partialDeriv_sum s c H L h

theorem analyticAt_coord_mul (k : σ) {F : (σ → ℂ) → ℂ} (hF : ∀ w, AnalyticAt ℂ F w) (w : σ → ℂ) :
    AnalyticAt ℂ (fun w => w k * F w) w :=
  ((ContinuousLinearMap.proj k : (σ → ℂ) →L[ℂ] ℂ).analyticAt w).mul (hF w)

end

theorem exists_thetaJet_heat_equation (h : Std Φ K l) : ∃ c₀ c₁ c₂ c₃, (∀ ν i, c₀ ν i ∈ RegK Φ K) ∧ (∀ ν i s, c₁ ν i s ∈ RegK Φ K) ∧
    (∀ ν s, c₂ ν s ∈ RegK Φ K) ∧ (∀ ν s, c₃ ν s ∈ RegK Φ K) ∧ ∀ N, TableHeatEquation Φ N c₀ c₁ c₂ c₃ := by
  choose A c hheat using h.fam.heat
  choose C hC using h.fam.conn
  obtain ⟨u, hu, hu2⟩ := inv_reg (K := K) h.fam 0
  have hu' : ∀ τ : Φ.T, u τ = 1 / 2 := by
    intro τ
    have e := congrFun hu2 τ
    norm_num at e
    first | linear_combination e / 2 | linear_combination e
  refine ⟨fun ν i τ => (c ν i).1 τ, fun ν i s τ => (A ν i s).1 τ,
    fun ν s => -(fun τ : Φ.T => (C ν (Fin.castAdd g s.1) (Fin.castAdd g s.2)).1 τ),
    fun ν s => u * fun τ : Φ.T => (C ν (Fin.natAdd g s.1) (Fin.castAdd g s.2)).1 τ,
    fun ν i => reg_mem h (c ν i), fun ν i s => reg_mem h (A ν i s),
    fun ν s => neg_mem (reg_mem h _), fun ν s => mul_mem hu (reg_mem h _), ?_⟩
  intro N ν m i α
  funext τ
  have hΨ : ∀ w, AnalyticAt ℂ (Φ.Ψ i (rq N (8 • m)) τ) w := fun w => analyticOnNhd_flatTheta_univ h.fam i _ τ.2 w (Set.mem_univ _)
  have hd1 : ∀ k w, AnalyticAt ℂ (partialDerivAt k (Φ.Ψ i (rq N (8 • m)) τ)) w := fun k w => partialDeriv_analyticAt (hΨ w) k
  have hd2 : ∀ k k' w, AnalyticAt ℂ (partialDerivAt k (partialDerivAt k' (Φ.Ψ i (rq N (8 • m)) τ))) w :=
    fun k k' w => partialDeriv_analyticAt (hd1 k' w) k
  have hdz : ∀ β, dz Φ N m i β τ = β.toMultiset.toList.foldr partialDerivAt (Φ.Ψ i (rq N (8 • m)) τ) 0 :=
    fun β => factorial_mul_coeff_taylorSeries β _
  have hL : dy Φ (Finsupp.single ν 1) (dz Φ N m i α) τ =
      partialDerivAt ν (fun ξ => α.toMultiset.toList.foldr partialDerivAt (fun w => psiAlongChart Φ i (rq N (8 • m)) τ (ξ, w)) 0) 0 := by
    refine (coordDeriv_single_restrict h.fam ν (fun y => ((∏ j, (α j).factorial : ℕ) : ℂ) *
      MvPowerSeries.coeff α (tc (Φ.Ψ i (rq N (8 • m)) y))) τ).trans ?_
    congr 1
    funext ξ
    exact factorial_mul_coeff_taylorSeries α _
  rw [hL, partialDeriv_foldr_partialDeriv_slice_comm (G := psiAlongChart Φ i (rq N (8 • m)) τ) (analyticAt_flatTheta_section h.fam τ.2 i _) ν]
  have hK : (fun w => partialDerivAt ν (fun ξ => psiAlongChart Φ i (rq N (8 • m)) τ (ξ, w)) 0) = fun w =>
      (c ν i).1 τ * Φ.Ψ i (rq N (8 • m)) τ w + ∑ s, (A ν i s).1 τ * pd s.1 (pd s.2 (Φ.Ψ i (rq N (8 • m)) τ)) w
      - ∑ s : Fin g × Fin g, (C ν (Fin.castAdd g s.1) (Fin.castAdd g s.2)).1 τ * (w s.2 * pd s.1 (Φ.Ψ i (rq N (8 • m)) τ) w)
      + (1 / 2 : ℂ) * ∑ s : Fin g × Fin g,
        (C ν (Fin.natAdd g s.1) (Fin.castAdd g s.2)).1 τ * (w s.1 * (w s.2 * Φ.Ψ i (rq N (8 • m)) τ w)) :=
    funext fun w => lmLa03_key h.fam ν i (hheat ν i) (hC ν) τ.2 _ w
  rw [hK]
  simp only [partialDeriv_fin_eq_partialDeriv]
  have hF1 : AnalyticAt ℂ (fun w => (c ν i).1 τ * Φ.Ψ i (rq N (8 • m)) τ w) 0 := analyticAt_const.mul (hΨ 0)
  have hF2 : AnalyticAt ℂ (fun w => ∑ s, (A ν i s).1 τ * partialDerivAt s.1 (partialDerivAt s.2 (Φ.Ψ i (rq N (8 • m)) τ)) w) 0 :=
    Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (hd2 s.1 s.2 0)
  have hF3 : AnalyticAt ℂ (fun w => ∑ s : Fin g × Fin g, (C ν (Fin.castAdd g s.1) (Fin.castAdd g s.2)).1 τ *
      (w s.2 * partialDerivAt s.1 (Φ.Ψ i (rq N (8 • m)) τ) w)) 0 :=
    Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (analyticAt_coord_mul s.2 (hd1 s.1) 0)
  have hF4 : AnalyticAt ℂ (fun w => (1 / 2 : ℂ) * ∑ s : Fin g × Fin g, (C ν (Fin.natAdd g s.1) (Fin.castAdd g s.2)).1 τ *
      (w s.1 * (w s.2 * Φ.Ψ i (rq N (8 • m)) τ w))) 0 :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun s _ =>
      analyticAt_const.mul (analyticAt_coord_mul s.1 (analyticAt_coord_mul s.2 hΨ) 0))
  rw [foldr_partialDeriv_add_at_zero, foldr_partialDeriv_sub_at_zero, foldr_partialDeriv_add_at_zero, foldr_partialDeriv_const_mul_at_zero, foldr_partialDeriv_const_mul_at_zero, foldr_partialDeriv_sum_at_zero, foldr_partialDeriv_sum_at_zero, foldr_partialDeriv_sum_at_zero]
  · have m1 : ∀ (k k' : Fin g) (β : Fin g →₀ ℕ),
        β.toMultiset.toList.foldr partialDerivAt (fun z => z k' * partialDerivAt k (Φ.Ψ i (rq N (8 • m)) τ) z) 0 =
          (β k' : ℂ) * (β - Finsupp.single k' 1 + Finsupp.single k 1).toMultiset.toList.foldr partialDerivAt
            (Φ.Ψ i (rq N (8 • m)) τ) 0 := by
      intro k k' β
      rw [multiDeriv_coord_mul_at_zero (hd1 k) k' β, multiDeriv_partialDeriv_at_zero (hΨ 0) k]
    have m2 : ∀ (k k' : Fin g) (β : Fin g →₀ ℕ),
        β.toMultiset.toList.foldr partialDerivAt (fun z => z k * (z k' * Φ.Ψ i (rq N (8 • m)) τ z)) 0 =
          (β k : ℂ) * ((β - Finsupp.single k 1 : Fin g →₀ ℕ) k' : ℂ) *
            (β - Finsupp.single k 1 - Finsupp.single k' 1).toMultiset.toList.foldr partialDerivAt (Φ.Ψ i (rq N (8 • m)) τ) 0 := by
      intro k k' β
      rw [multiDeriv_coord_mul_at_zero (analyticAt_coord_mul k' hΨ) k β, multiDeriv_coord_mul_at_zero hΨ k' (β - Finsupp.single k 1)]
      ring
    simp only [multiDeriv_partialDeriv_partialDeriv_at_zero (hΨ 0), m1, m2]
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.neg_apply, Pi.natCast_apply, sh, hdz, hu' τ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
    all_goals
      refine Finset.sum_congr rfl fun s _ => ?_
      (try push_cast)
      ring
  all_goals first
    | exact (hF1.add hF2).sub hF3
    | exact hF4
    | exact hF1.add hF2
    | exact hF3
    | exact hF1
    | exact hF2
    | (intro s _
       first
        | exact hd2 s.1 s.2 0
        | exact analyticAt_coord_mul s.2 (hd1 s.1) 0
        | exact analyticAt_coord_mul s.1 (analyticAt_coord_mul s.2 hΨ) 0)

end MumfordTateTateForms.LG
