import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.CoefficientBound
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.PolynomialNormalization
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.LargeDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace ClearPolesInDiscs
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
theorem disc_on (X : DiscExpansionDatum M k τ r) (i : Fin M.n) : ∃ j, (X.w j).1 = i := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have htr := transcendental_reduction_coordinate₂ (M := M) (i := i)
  have hnot : M.red i M.t ∉ Set.range (algebraMap κ (M.Fb i)) := by
    rintro ⟨c, hc⟩
    exact htr (hc ▸ isAlgebraic_algebraMap c)
  have hne : M.red i M.t ≠ 0 := fun h => hnot ⟨0, by rw [h, map_zero]⟩
  obtain ⟨-, hU, hD, -, -, -, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  obtain ⟨E, hE⟩ := hD _ hne
  have hpos := PadicSections.V.deg_poleDivisor_pos PadicSections.V.CBaseT_base (M.rd i).1 hnot hE
  obtain ⟨W, hW⟩ : ∃ W, 0 < PadicSections.V.PoleDivisor₅ E W := by
    by_contra hc
    push_neg at hc
    have h0 : PadicSections.V.PoleDivisor₅ E = 0 := Finsupp.ext fun W =>
      le_antisymm (hc W) (by rw [PadicSections.V.poleDivisor_apply₂]; exact le_max_right _ _)
    rw [h0] at hpos
    simp [HDiv.deg] at hpos
  rw [PadicSections.V.poleDivisor_apply₂] at hW
  have hEW : E W < 0 := by
    by_contra h
    push_neg at h
    have : max (-E W) 0 = 0 := max_eq_right (by omega)
    omega
  obtain ⟨s, hs⟩ := hU W
  have hv := hE W s hs
  have hnm : M.red i M.t ∉ W.1 := by
    intro hm
    have h1 : W.1.valuation (M.red i M.t) ≤ 1 := (W.1.valuation_le_one_iff _).2 hm
    rw [hv, ← zpow_zero (W.1.valuation s), valuation_zpow_le_zpow_iff_of_isUnif₂ hs] at h1
    omega
  obtain ⟨j, hj⟩ := (X.pl.2.2.1 ⟨i, W⟩).1 hnm
  exact ⟨j, by rw [hj]⟩
theorem mem_gaussValuations_of_norm_coeff_le_one (X : DiscExpansionDatum M k τ r) {a : F} (ha : ∀ j n, ‖X.e a j n‖ ≤ 1) : M.IsIntegralOnAllComponents a := by
  intro i
  obtain ⟨j, hj⟩ := disc_on X i
  have h := ((X.xp.2 a).2.2 j).1.2 (ha j)
  rwa [hj] at h
theorem t_mem (i : Fin M.n) : M.t ∈ M.V i := by
  have h := (Gs_t_V M i).2 0 (b.O.zero_mem)
  rw [map_zero, sub_zero] at h
  exact ((M.V i).valuation_le_one_iff _).1 h.le
theorem fin_of {g : ℤ → ℂ_[l]} (A B : ℤ) (hA : ∀ i < A, ‖g i‖ < 1 / 2) (hB : ∀ i > B, ‖g i‖ < 1 / 2) :
    {i | (1 / 2 : ℝ) ≤ ‖g i‖}.Finite := by
  refine (Set.finite_Icc A B).subset fun i hi => ?_
  simp only [Set.mem_setOf_eq] at hi
  simp only [Set.mem_Icc]
  by_contra hc
  rcases not_and_or.1 hc with hc | hc
  · exact absurd (hA i (by omega)) (not_lt.2 hi)
  · exact absurd (hB i (by omega)) (not_lt.2 hi)
def ExpansionCongruentToOne (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) (x : F) : Prop :=
  ∀ i : ℤ, ‖X.e x j i - (if i = 0 then 1 else 0)‖ < 1
theorem norm_ite_one_zero_le_one₂ (i : ℤ) : ‖(if i = 0 then (1 : ℂ_[l]) else 0)‖ ≤ 1 := by
  split_ifs <;> simp
theorem nr_le (X : DiscExpansionDatum M k τ r) {j : Fin (r + 1)} {x : F} (hx : ExpansionCongruentToOne X j x) (i : ℤ) : ‖X.e x j i‖ ≤ 1 :=
  LeadingPivotNormComparison.le_one_of (hx i) (norm_ite_one_zero_le_one₂ i)
theorem tail (h0 : L0) (X : DiscExpansionDatum M k τ r) (x : F) (j : Fin (r + 1)) :
    ∃ N : ℤ, N < 0 ∧ ∀ i ≤ N, ‖X.e x j i‖ < 1 / 2 := by
  have hT := (echelonSpanning_dec h0 X x).2 j
  have := hT.eventually (Metric.ball_mem_nhds (0 : ℂ_[l]) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atBot.1 this
  exact ⟨min N (-1), by omega, fun i hi => by simpa using hN i (le_trans hi (min_le_left _ _))⟩
theorem one_nr (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) : ExpansionCongruentToOne X j 1 := by
  intro i
  have h := X.xp.1 1
  rw [map_one] at h
  rw [h, map_one, sub_self, norm_zero]; exact one_pos
theorem mul_nr (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) {x y : F} (hx : ExpansionCongruentToOne X j x) (hy : ExpansionCongruentToOne X j y) :
    ExpansionCongruentToOne X j (x * y) := by
  have := (ul_padicComplex l).1
  intro n
  have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X x y j n
  have hd : HasSum (fun i : ℤ => (if i = 0 then (1 : ℂ_[l]) else 0) * (if n - i = 0 then 1 else 0))
      (if n = 0 then 1 else 0) := by
    have e : (fun i : ℤ => (if i = 0 then (1 : ℂ_[l]) else 0) * (if n - i = 0 then 1 else 0)) =
        fun i => if i = 0 then (if n = 0 then (1 : ℂ_[l]) else 0) else 0 := by
      funext i; by_cases hi : i = 0 <;> simp [hi]
    rw [e]; exact hasSum_ite_eq 0 _
  have hsub := hs.sub hd
  have key : ∀ i, X.e x j i * X.e y j (n - i) - (if i = 0 then (1 : ℂ_[l]) else 0) * (if n - i = 0 then 1 else 0) =
      (X.e x j i - if i = 0 then 1 else 0) * X.e y j (n - i) +
        (if i = 0 then (1 : ℂ_[l]) else 0) * (X.e y j (n - i) - if n - i = 0 then 1 else 0) := fun i => by ring
  obtain ⟨Nx, hNx0, hNx⟩ := tail h0 X x j
  obtain ⟨Ny, hNy0, hNy⟩ := tail h0 X y j
  refine SmallPolarReductionRegular.sum_lt hsub (fun i => ?_) (fin_of Nx (n - Ny) (fun i hi => ?_) (fun i hi => ?_))
  · rw [key]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_) <;> rw [norm_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hx i) (nr_le X hy _)
    · exact mul_lt_one_of_nonneg_of_lt_one_right (norm_ite_one_zero_le_one₂ i) (norm_nonneg _) (hy _)
  · rw [key]
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, if_false, sub_zero, zero_mul, add_zero, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (nr_le X hy _)) (hNx i hi.le)
  · rw [key]
    have hi0 : n - i ≠ 0 := by omega
    simp only [hi0, if_false, sub_zero]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_) <;> rw [norm_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (le_of_lt (hx i))) (hNy _ (by omega))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_ite_one_zero_le_one₂ i)) (hNy _ (by omega))
theorem pow_nr (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) {x : F} (hx : ExpansionCongruentToOne X j x) (N : ℕ) : ExpansionCongruentToOne X j (x ^ N) := by
  induction N with
  | zero => rw [pow_zero]; exact one_nr X j
  | succ N ih => rw [pow_succ]; exact mul_nr h0 X j ih hx
theorem prod_nr (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, ExpansionCongruentToOne X j (f i)) : ExpansionCongruentToOne X j (∏ i ∈ s, f i) :=
  Finset.prod_induction f (ExpansionCongruentToOne X j) (fun _ _ ha hb => mul_nr h0 X j ha hb) (one_nr X j) hf
theorem lin_nr (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) (c : Ω) (hc : ‖b.j c‖ < 1) :
    ExpansionCongruentToOne X j (1 - algebraMap Ω F c * M.t) := by
  intro i
  have h1 := X.xp.1 1
  rw [map_one] at h1
  rw [echelonSpanning_sub h0, Pi.sub_apply, Pi.sub_apply, echelonSpanning_smul h0, h1, map_one, sub_sub_cancel_left, norm_neg, norm_mul]
  have ht : ‖X.e M.t j i‖ ≤ 1 := ((X.xp.2 M.t).2.2 j).1.1 (t_mem _) i
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hc ht
theorem close (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) {d a : F} (hd : ExpansionCongruentToOne X j d)
    (ha : ∀ n, ‖X.e a j n‖ ≤ 1) (n : ℤ) : ‖X.e (d * a) j n - X.e a j n‖ < 1 := by
  have := (ul_padicComplex l).1
  have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X d a j n
  have hδ : HasSum (fun i : ℤ => (if i = 0 then (1 : ℂ_[l]) else 0) * X.e a j (n - i)) (X.e a j n) := by
    have e : (fun i : ℤ => (if i = 0 then (1 : ℂ_[l]) else 0) * X.e a j (n - i)) =
        fun i => if i = 0 then X.e a j n else 0 := by
      funext i; by_cases hi : i = 0 <;> simp [hi]
    rw [e]; exact hasSum_ite_eq 0 _
  have hsub := hs.sub hδ
  have key : ∀ i, X.e d j i * X.e a j (n - i) - (if i = 0 then (1 : ℂ_[l]) else 0) * X.e a j (n - i) =
      (X.e d j i - if i = 0 then 1 else 0) * X.e a j (n - i) := fun i => by ring
  obtain ⟨Nd, hNd0, hNd⟩ := tail h0 X d j
  obtain ⟨Na, hNa0, hNa⟩ := tail h0 X a j
  refine SmallPolarReductionRegular.sum_lt hsub (fun i => ?_) (fin_of Nd (n - Na) (fun i hi => ?_) (fun i hi => ?_))
  · rw [key, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hd i) (ha _)
  · rw [key, norm_mul]
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, if_false, sub_zero]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ha _)) (hNd i hi.le)
  · rw [key, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (le_of_lt (hd i))) (hNa _ (by omega))
end
end ClearPolesInDiscs
end PadicSections.G.LocalCurveModels
