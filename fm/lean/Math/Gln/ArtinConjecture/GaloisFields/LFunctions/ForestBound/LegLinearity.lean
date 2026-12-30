import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base}

def gL (a : B.P → ℂ) (σ : ℂ) (S : Finset B.P) : (B.P →₀ ℕ) →₀ ℂ :=
  ∑ p ∈ S, Finsupp.single (Finsupp.single (bar p) 1) (a p * ((nm p : ℕ) : ℂ) ^ (-σ))

theorem mono_single (x : B.P → ℂ) (q : B.P) : mono x (Finsupp.single q 1) = x q := by
  unfold mono; rw [Finsupp.prod_single_index (by simp)]; simp

theorem fact_single (q : B.P) : fact (Finsupp.single q 1) = 1 := by
  unfold fact; rw [Finsupp.prod_single_index (by simp)]; simp

theorem len_single (q : B.P) : len (Finsupp.single q 1) = nm q := by
  unfold len; rw [Finsupp.prod_single_index (by simp)]; simp

theorem ev_gL (a : B.P → ℂ) (σ : ℂ) (S : Finset B.P) (x : B.P → ℂ) :
    ArtinGalois.A6.ev (gL a σ S) x = ∑ p ∈ S, a p * ((nm p : ℕ) : ℂ) ^ (-σ) * x (bar p) := by
  unfold ArtinGalois.A6.ev gL
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.sum_single_index (by simp), mono_single, fact_single]
  simp

theorem chG_eq_hv_sub_hv (W : TowerWithFamilies B) (ζ : KindPoint B) : chG W ζ = hv W (hmL ζ) - hv W (kindPointMembers ζ) := by
  unfold chG TowerWithFamilies.J hv hmL
  rw [List.map_map]
  induction kindPointMembers ζ with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, Function.comp]
    abel

theorem leg_eq (W : TowerWithFamilies B) (hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p) (a : B.P → ℂ) (σ : ℂ)
    (S : Finset B.P) (hS : ∀ p, a p ≠ 0 → p ∈ S) (ζ : KindPoint B) :
    pr a (sh (chG W ζ) σ) = ArtinGalois.A6.ev (gL a σ S) (hv W (hmL ζ)) - ArtinGalois.A6.ev (gL a σ S) (hv W (kindPointMembers ζ)) := by
  rw [ev_gL, ev_gL, ← Finset.sum_sub_distrib]
  unfold pr
  rw [tsum_eq_sum (s := S) (fun p hp => by
    have : a p = 0 := by by_contra h; exact hp (hS p h)
    simp [this])]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [chG_eq_hv_sub_hv]
  simp only [sh, Pi.sub_apply, (hbar p).2]
  ring

theorem gL_apply (hbar : ∀ p : B.P, bar (bar p) = p) (a : B.P → ℂ) (σ : ℂ) (S : Finset B.P) (p : B.P) (hp : p ∈ S) :
    gL a σ S (Finsupp.single (bar p) 1) = a p * ((nm p : ℕ) : ℂ) ^ (-σ) := by
  unfold gL
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [Finsupp.single_apply, if_neg]
    intro h
    have := Finsupp.single_left_injective (one_ne_zero) h
    exact hq (by rw [← hbar q, this, hbar p])
  · intro h; exact absurd hp h

theorem gL_support (a : B.P → ℂ) (σ : ℂ) (S : Finset B.P) :
    (gL a σ S).support ⊆ S.image fun p => Finsupp.single (bar p) 1 := by
  unfold gL
  refine (Finsupp.support_finsetSum).trans ?_
  intro μ hμ
  simp only [Finset.mem_biUnion] at hμ
  obtain ⟨p, hp, hμ⟩ := hμ
  have := Finsupp.support_single_subset hμ
  simp only [Finset.mem_singleton] at this
  exact Finset.mem_image.2 ⟨p, hp, this.symm⟩

theorem gsq_gL_le_sum_norm_sq (hbar : ∀ p : B.P, bar (bar p) = p ∧ 1 ≤ nm p) (a : B.P → ℂ) (σ : ℂ) (hσ : 0 ≤ σ.re)
    (S : Finset B.P) : gsq (gL a σ S) ≤ ∑ p ∈ S, ‖a p‖ ^ 2 := by
  unfold gsq
  rw [Finsupp.sum_of_support_subset _ (gL_support a σ S) _ (fun _ _ => by simp)]
  rw [Finset.sum_image (fun p _ q _ h => by
    have := Finsupp.single_left_injective (one_ne_zero) h
    rw [← (hbar p).1, this, (hbar q).1])]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [gL_apply (fun p => (hbar p).1) a σ S p hp, norm_mul]
  have h1 : ‖((nm p : ℕ) : ℂ) ^ (-σ)‖ ≤ 1 := by
    have hpos : (0 : ℝ) < (nm p : ℕ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hbar p).2)
    rw [show ((nm p : ℕ) : ℂ) = (((nm p : ℕ) : ℝ) : ℂ) by simp, norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hbar p).2) (by linarith)
  have h0 : 0 ≤ ‖((nm p : ℕ) : ℂ) ^ (-σ)‖ := norm_nonneg _
  calc (‖a p‖ * ‖((nm p : ℕ) : ℂ) ^ (-σ)‖) ^ 2 ≤ (‖a p‖ * 1) ^ 2 := by gcongr
    _ = ‖a p‖ ^ 2 := by ring

theorem long_gL (hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p) (a : B.P → ℂ) (σ : ℂ) (S : Finset B.P)
    (lo hi : ℝ) (ha : ∀ p, a p ≠ 0 → lo ≤ nm p ∧ (nm p : ℝ) ≤ hi) :
    ∀ μ ∈ (gL a σ S).support, lo ≤ len μ ∧ (len μ : ℝ) ≤ hi := by
  intro μ hμ
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (gL_support a σ S hμ)
  rw [Finsupp.mem_support_iff, gL_apply (fun p => (hbar p).1) a σ S p hp] at hμ
  have hap : a p ≠ 0 := fun h => hμ (by simp [h])
  rw [len_single, (hbar p).2]
  exact ha p hap
end ArtinGaloisProofs.A6Rest
