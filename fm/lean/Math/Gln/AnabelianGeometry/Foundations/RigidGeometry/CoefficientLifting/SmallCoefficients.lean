import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {S S' : Type} [NormedCommRing S] [NormedCommRing S']

theorem norm_le_of_hasSum_ultrametric₃ [IsUltrametricDist S] {ι : Type} {f : ι → S} {a : S} {t : ℝ} (ht : 0 ≤ t)
    (hf : HasSum f a) (h : ∀ i, ‖f i‖ ≤ t) : ‖a‖ ≤ t := by
  rw [← hf.tsum_eq]; exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ht h

theorem ultrametric_norm_add_le₅ [IsUltrametricDist S] {a b : S} {t : ℝ} (ha : ‖a‖ ≤ t) (hb : ‖b‖ ≤ t) : ‖a + b‖ ≤ t :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem ultrametric_norm_sum_le₂ [IsUltrametricDist S] {ι : Type} (F : Finset ι) (f : ι → S) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ F, ‖f i‖ ≤ t) : ‖∑ i ∈ F, f i‖ ≤ t :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ht h

theorem norm_le_max_norm_sub [IsUltrametricDist S] (a b : S) : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rwa [sub_add_cancel] at this

variable {s : S → S'} {ρ : ℝ}

theorem approximateHom_norm_zero_le (h : IsApproximateHom s ρ) (hρ : 0 ≤ ρ) : ‖s 0‖ ≤ ρ := by
  have := (h.2 0 0 (by simp) (by simp)).1
  simpa [hρ] using this

theorem approximateHom_norm_le_one₂ (h : IsApproximateHom s ρ) (hρ : ρ ≤ 1) {x : S} (hx : ‖x‖ ≤ 1) : ‖s x‖ ≤ 1 :=
  (h.2 x x hx hx).1.trans (max_le hx hρ)

theorem approximateHom_norm_le (h : IsApproximateHom s ρ) {x : S} {t : ℝ} (hx : ‖x‖ ≤ t) (ht : t ≤ 1) (hρt : ρ ≤ t) : ‖s x‖ ≤ t :=
  (h.2 x x (hx.trans ht) (hx.trans ht)).1.trans (max_le hx hρt)

theorem approximateHom_norm_sum_sub_le [IsUltrametricDist S] [IsUltrametricDist S'] (h : IsApproximateHom s ρ) (hρ : 0 ≤ ρ) {ι : Type}
    (F : Finset ι) (t : ι → S) (ht : ∀ i ∈ F, ‖t i‖ ≤ 1) :
    ‖s (∑ i ∈ F, t i) - ∑ i ∈ F, s (t i)‖ ≤ ρ := by
  induction F using Finset.induction_on with
  | empty => simpa using approximateHom_norm_zero_le h hρ
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hF : ‖∑ i ∈ F, t i‖ ≤ 1 :=
      ultrametric_norm_sum_le₂ F t zero_le_one (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    have e1 := (h.2 (t a) (∑ i ∈ F, t i) (ht a (Finset.mem_insert_self a F)) hF).2.1
    have e2 := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    have : s (t a + ∑ i ∈ F, t i) - (s (t a) + ∑ i ∈ F, s (t i)) =
        (s (t a + ∑ i ∈ F, t i) - s (t a) - s (∑ i ∈ F, t i)) + (s (∑ i ∈ F, t i) - ∑ i ∈ F, s (t i)) := by ring
    rw [this]; exact ultrametric_norm_add_le₅ e1 e2

theorem approximateHom_norm_sub_le_of_near [IsUltrametricDist S'] (h : IsApproximateHom s ρ) (hρ1 : ρ ≤ 1) {x y : S} (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ ρ) : ‖s x - s y‖ ≤ ρ := by
  have e1 := (h.2 y (x - y) hy (hxy.trans hρ1)).2.1
  have e2 := (h.2 (x - y) (x - y) (hxy.trans hρ1) (hxy.trans hρ1)).1
  have hx : y + (x - y) = x := by abel
  rw [hx] at e1
  have : s x - s y = (s x - s y - s (x - y)) + s (x - y) := by ring
  rw [this]; exact ultrametric_norm_add_le₅ e1 (e2.trans (max_le hxy le_rfl))

theorem norm_mul_sub_approximateHom_mul_le [IsUltrametricDist S'] (h : IsApproximateHom s ρ) (hρ1 : ρ ≤ 1) {x y : S} {x' y' : S'}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (ex : ‖x' - s x‖ ≤ ρ) (ey : ‖y' - s y‖ ≤ ρ) :
    ‖x' * y' - s (x * y)‖ ≤ ρ := by
  have e1 := (h.2 x y hx hy).2.2
  have hsx := approximateHom_norm_le_one₂ h hρ1 hx
  have : x' * y' - s (x * y) = (x' - s x) * y' + s x * (y' - s y) - (s (x * y) - s x * s y) := by ring
  rw [this, sub_eq_add_neg]
  refine ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ ?_ ?_) (by rwa [norm_neg])
  · exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (x' - s x), norm_nonneg y'])
  · exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (s x), norm_nonneg (y' - s y)])
end

section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]

theorem boundedLaurent_norm_coeff_le (L : Lr r S K) (x : K) (j : Fin (r + 1)) (i : ℤ) : ‖L.co x j i‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

theorem boundedLaurent_norm_le_of_coeff (L : Lr r S K) {x : K} {t : ℝ} (ht : 0 ≤ t) (h : ∀ j i, ‖L.co x j i‖ ≤ t) : ‖x‖ ≤ t :=
  (L.nr x t ht).2 h

theorem boundedLaurent_tendsto_coeff_atBot (L : Lr r S K) (x : K) (j : Fin (r + 1)) : Tendsto (L.co x j) atBot (nhds 0) :=
  ((L.rg (L.co x)).1 ⟨x, rfl⟩).2 j

theorem boundedLaurent_coeff_one₂ (L : Lr r S K) (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  have := L.cs 1 j i; rwa [map_one] at this

theorem boundedLaurent_coeff_of₂ (L : Lr r S K) (f : LaurentCoefficientFamily r S) (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M)
    (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) : L.co (L.of f) = f :=
  epsilon_spec ((L.rg f).2 ⟨hb, ht⟩)

theorem exists_norm_coeff_le_of_index_le (L : Lr r S K) (x : K) (j : Fin (r + 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ℤ, ∀ i ≤ a, ‖L.co x j i‖ ≤ ρ := by
  have h := (boundedLaurent_tendsto_coeff_atBot L x j).eventually (Metric.closedBall_mem_nhds (0 : S) hρ)
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 h
  exact ⟨a, fun i hi => by simpa using ha i hi⟩
end
end PadicSections.G.LocalCurveModels
