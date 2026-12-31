import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CosetComponents
import Mathlib.RingTheory.MvPowerSeries.Equiv

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

def tailSeriesInclusion : MvPowerSeries (Fin m) CC →+* PS m CC :=
  (finSuccEquiv CC m).symm.toRingEquiv.toRingHom.comp PowerSeries.C
def firstVariableCoeff (n : ℕ) (f : PS m CC) : MvPowerSeries (Fin m) CC := PowerSeries.coeff n (finSuccEquiv CC m f)
def fg_ex (y : Fin m → CC) : MvPowerSeries (Fin m) CC := fun I => ∏ i, y i ^ I i / ((I i).factorial : CC)
def fg_Le (r : Fin m → ℝ) (g : MvPowerSeries (Fin m) CC) (K : ℝ) : Prop :=
  Tendsto (fun I : Fin m →₀ ℕ => ‖coeff I g‖ * ∏ i, r i ^ I i) cofinite (𝓝 0) ∧
    ∀ I : Fin m →₀ ℕ, ‖coeff I g‖ * ∏ i, r i ^ I i ≤ K

theorem fg_Le_iff (r : Fin (m + 1) → ℝ) (g : PS m CC) (K : ℝ) : HasGaussNormLe r g K ↔ fg_Le r g K := by
  simp only [HasGaussNormLe, fg_Le, IsRestricted, finsupp_prod_pow_eq_prod]

theorem finSuccEquiv_tailSeriesInclusion (g : MvPowerSeries (Fin m) CC) : finSuccEquiv CC m (tailSeriesInclusion g) = PowerSeries.C g :=
  (finSuccEquiv CC m).apply_symm_apply _

theorem tailSeriesInclusion_injective : Function.Injective (tailSeriesInclusion : MvPowerSeries (Fin m) CC → PS m CC) := fun a b e =>
  PowerSeries.C_injective (by rw [← finSuccEquiv_tailSeriesInclusion, e, finSuccEquiv_tailSeriesInclusion])

theorem coeff_firstVariableCoeff (n : ℕ) (f : PS m CC) (I : Fin m →₀ ℕ) : coeff I (firstVariableCoeff n f) = coeff (I.cons n) f :=
  coeff_coeff_finSuccEquiv f

theorem firstVariableCoeff_tailSeriesInclusion_mul (n : ℕ) (g : MvPowerSeries (Fin m) CC) (f : PS m CC) :
    firstVariableCoeff n (tailSeriesInclusion g * f) = g * firstVariableCoeff n f := by
  rw [firstVariableCoeff, map_mul, finSuccEquiv_tailSeriesInclusion, PowerSeries.coeff_C_mul, firstVariableCoeff]

theorem coeff_tailSeriesInclusion (g : MvPowerSeries (Fin m) CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (tailSeriesInclusion g) = if I 0 = 0 then coeff I.tail g else 0 := by
  conv_lhs => rw [← I.cons_tail, ← coeff_coeff_finSuccEquiv, finSuccEquiv_tailSeriesInclusion, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem tailSeriesInclusion_C (c : CC) : tailSeriesInclusion (C c : MvPowerSeries (Fin m) CC) = C c :=
  (finSuccEquiv CC m).injective (by rw [finSuccEquiv_tailSeriesInclusion, finSuccEquiv_C])

theorem firstVariableCoeff_euler (n : ℕ) (f : PS m CC) : firstVariableCoeff n (WeightedEulerOperator (Fin.cons 1 0) f) = n * firstVariableCoeff n f := by
  ext I
  rw [coeff_firstVariableCoeff, coeff_seriesEuler, ← nsmul_eq_mul, map_nsmul, coeff_firstVariableCoeff, Fin.sum_univ_succ]
  simp

theorem euler_tailSeriesInclusion (g : MvPowerSeries (Fin m) CC) : WeightedEulerOperator (Fin.cons 1 0) (tailSeriesInclusion g) = 0 := by
  ext I
  rw [coeff_seriesEuler, coeff_tailSeriesInclusion, Fin.sum_univ_succ]
  split_ifs with h1 <;> simp [h1]

theorem series_bound_firstVariableCoeff {r : Fin (m + 1) → ℝ} (hr : 0 < r 0) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) (n : ℕ) :
    fg_Le (fun i => r i.succ) (firstVariableCoeff n g) (K * (r 0)⁻¹ ^ n) := by
  rw [fg_Le_iff] at hg
  have e : ∀ I : Fin m →₀ ℕ, ‖coeff I (firstVariableCoeff n g)‖ * ∏ i : Fin m, r i.succ ^ I i =
      (‖coeff (I.cons n) g‖ * ∏ i, r i ^ (I.cons n) i) * (r 0)⁻¹ ^ n := fun I => by
    rw [coeff_firstVariableCoeff, Fin.prod_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ, inv_pow]
    field_simp
  refine ⟨?_, fun I => ?_⟩
  · simp only [e]
    simpa using (hg.1.comp (Finsupp.cons_right_injective n).tendsto_cofinite).mul_const ((r 0)⁻¹ ^ n)
  · rw [e]
    exact mul_le_mul_of_nonneg_right (hg.2 _) (by positivity)

theorem series_bound_tailSeriesInclusion {r : Fin (m + 1) → ℝ} {g : MvPowerSeries (Fin m) CC} {K : ℝ} (hK : 0 ≤ K)
    (hg : fg_Le (fun i => r i.succ) g K) : HasGaussNormLe r (tailSeriesInclusion g) K := by
  rw [fg_Le_iff]
  have e : ∀ I : Fin (m + 1) →₀ ℕ, ‖coeff I (tailSeriesInclusion g)‖ * ∏ i, r i ^ I i =
      if I 0 = 0 then ‖coeff I.tail g‖ * ∏ i : Fin m, r i.succ ^ I.tail i else 0 := fun I => by
    rw [coeff_tailSeriesInclusion, Fin.prod_univ_succ]
    split_ifs with h1 <;> simp [h1, Finsupp.tail_apply]
  refine ⟨fun s hs => ?_, fun I => ?_⟩
  · have h1 := hg.1 hs
    rw [mem_map, mem_cofinite] at h1 ⊢
    refine (h1.image (Finsupp.cons 0)).subset fun I hI => ?_
    rw [Set.mem_compl_iff, Set.mem_preimage, e] at hI
    split_ifs at hI with h2
    · exact ⟨I.tail, hI, by rw [← h2, I.cons_tail]⟩
    · exact absurd (mem_of_mem_nhds hs) hI
  · rw [e]
    split_ifs
    · exact hg.2 _
    · exact hK

theorem firstVariableCoeff_exp (n : ℕ) (y : Fin (m + 1) → CC) :
    firstVariableCoeff n (ex y) = C (y 0 ^ n / (n.factorial : CC)) * fg_ex fun i => y i.succ := by
  ext I
  rw [coeff_firstVariableCoeff, coeff_expSeries, coeff_C_mul, Fin.prod_univ_succ]
  rfl

theorem tailSeriesInclusion_exp (y : Fin m → CC) : tailSeriesInclusion (fg_ex y) = ex (Fin.cons 0 y) := by
  ext I
  rw [coeff_tailSeriesInclusion, coeff_expSeries, Fin.prod_univ_succ]
  split_ifs with h1
  · rw [h1]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Fin.cons_succ]
    rfl
  · simp [h1]

variable [IsUltrametricDist CC] [CharZero CC] {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem exists_holomorphic_bound_firstVariableCoeff (hr : ∀ i, 0 < r i) (h0 : β 0 0 = 0) {B : ℝ} (hB : ∀ a, ‖β 0 a‖ ≤ B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : PS m CC) (K : ℝ), 0 ≤ K → HLe β r f K → HLe β r (tailSeriesInclusion (firstVariableCoeff n f)) (C * K) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hr0 := hr 0
  let c : ℕ × ℕ → ℝ := fun q => B ^ q.1 / ‖(q.1.factorial : CC)‖ * (r 0)⁻¹ ^ q.2
  have hc : ∀ q, 0 ≤ c q := fun q => by positivity
  refine ⟨∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, c q, Finset.sum_nonneg fun q _ => hc q, ?_⟩
  rintro f K hK ⟨T, g, rfl, hg⟩
  rw [firstVariableCoeff, map_sum, map_sum, map_sum]
  refine HLe_sum (fun i => (hr i).le) _ _ fun a ha => ?_
  rw [map_mul, PowerSeries.coeff_mul, map_sum]
  refine HLe_sum (fun i => (hr i).le) _ _ fun q hq => ?_
  have e : (Fin.cons 0 fun i : Fin m => β i.succ (a i.succ) : Fin (m + 1) → CC) =
      fun i => β i ((Fin.cons 0 fun i : Fin m => a i.succ : Fin (m + 1) → Fin h → ℤ_[p]) i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [h0]
  change HLe β r (tailSeriesInclusion (firstVariableCoeff q.1 _ * firstVariableCoeff q.2 _)) _
  rw [firstVariableCoeff_exp, map_mul, map_mul, tailSeriesInclusion_C, tailSeriesInclusion_exp, e, mul_comm (C _), mul_assoc]
  refine HLe_ex _ (gaussLe_mono (gaussLe_mul (fun i => (hr i).le) (gaussLe_C _)
    (series_bound_tailSeriesInclusion (by positivity) (series_bound_firstVariableCoeff hr0 (hg a ha) q.2))) ?_)
  calc _ ≤ c q * K := by
        rw [norm_div, norm_pow, mul_comm K, ← mul_assoc]
        have := hB (a 0)
        simp only [c]
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ => hc q) hq) hK

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
