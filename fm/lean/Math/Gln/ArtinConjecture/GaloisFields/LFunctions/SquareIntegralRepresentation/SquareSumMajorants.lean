import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.CutoffProductSeparated
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

theorem summable_mul_of_sq {α : Type} {f g : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a)
    (hf : Summable fun a => f a ^ 2) (hg : Summable fun a => g a ^ 2) : Summable fun a => f a * g a :=
  Summable.of_nonneg_of_le (fun a => mul_nonneg (hf0 a) (hg0 a))
    (fun a => by nlinarith [sq_nonneg (f a - g a)]) ((hf.add hg).div_const 2)

theorem summable_sq_add {α : Type} {f g : α → ℝ} (hf : Summable fun a => f a ^ 2) (hg : Summable fun a => g a ^ 2) :
    Summable fun a => (f a + g a) ^ 2 :=
  Summable.of_nonneg_of_le (fun a => sq_nonneg _) (fun a => by nlinarith [sq_nonneg (f a - g a)])
    ((hf.mul_left 2).add (hg.mul_left 2))

theorem summable_sq_sum {α ι : Type} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ k ∈ s, Summable fun a => f k a ^ 2) :
    Summable fun a => (∑ k ∈ s, f k a) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact summable_sq_add (hf k (Finset.mem_insert_self k s)) (ih fun k' h' => hf k' (Finset.mem_insert_of_mem h'))

theorem summable_bar {B : Base} {f : B.P → ℝ} (hf : Summable f) : Summable fun p => f (bar p) :=
  (Equiv.summable_iff (barEquiv₃ (P := B.toPlaces))).mpr hf

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)

def PlaceDataMajorant (p : B.P) : ℝ := ‖W.φ p‖ + ∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖

theorem majorant_nonneg₅ (p : B.P) : 0 ≤ PlaceDataMajorant W ψ p := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_Θ_le (hn : ∀ p : B.P, 2 ≤ nm p) (y' : ℝ) (u : ℂ) (t : LineParameters h) (p : B.P) (hy : 0 ≤ y')
    (hι : 0 ≤ W.ι i) : ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p‖ ≤ 2 * (PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-(y' + W.ι i))) := by
  rw [Θ_apply]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add (norm_Θφ W i hn y' u t p hy hι) (norm_Θψ W i ψ hn y' u t p hy hι)
  unfold PlaceDataMajorant; linarith

theorem l2_off (hW : W.Ax c) (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ a, ψ a ∈ Y) (x : ℝ) (hx : 0 < x)
    (hn : ∀ p : B.P, 2 ≤ nm p) (a : Fin h) : Summable fun p => ‖sh (off W.S (dt B (ψ a))) x p‖ ^ 2 := by
  rcases hY with rfl | rfl
  · obtain ⟨π, hπ, hR⟩ := hψ a
    rw [hπ]
    exact hW.a4.summ π hR x hx
  · have : ψ a = none := hψ a
    rw [this]
    exact ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW x hx hn

theorem summable_Fb_mul_rpow_sq (hW : W.Ax c) (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ a, ψ a ∈ Y) (x : ℝ) (hx : 0 < x)
    (hn : ∀ p : B.P, 2 ≤ nm p) : Summable fun p => (PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-x)) ^ 2 := by
  have e : ∀ p : B.P, PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-x) =
      ‖sh W.φ x p‖ + ∑ a, ‖sh (off W.S (dt B (ψ a))) x (bar p)‖ := by
    intro p
    unfold PlaceDataMajorant sh
    rw [add_mul, Finset.sum_mul, norm_mul, norm_nm_cpow_eq_rpow_re hn, neg_re, ofReal_re]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, norm_nm_cpow_eq_rpow_re hn, neg_re, ofReal_re, ArtinGaloisProofs.A6Flat.norm_bar₃]
  simp only [e]
  refine summable_sq_add (ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW x hx hn) ?_
  exact summable_sq_sum _ _ fun a _ => summable_bar (B := B) (f := fun p => ‖sh (off W.S (dt B (ψ a))) x p‖ ^ 2)
    (l2_off W c ψ hW Y hY hψ x hx hn a)

theorem exists_Fb_le_mul_rpow (hW : W.Ax c) (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ a, ψ a ∈ Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ) := by
  obtain ⟨K, hKd, hKφ⟩ := hW.a4.b41
  have hoff : ∀ (d : B.P → ℂ) p, ‖off W.S d p‖ ≤ ‖d p‖ := by
    intro d p; unfold off; split_ifs <;> simp
  have hd : ∀ a p, ‖off W.S (dt B (ψ a)) p‖ ≤ max K 0 * (nm p : ℝ) ^ (-c.ϑ) := by
    intro a p
    refine (hoff _ p).trans ?_
    have hpos : 0 ≤ (nm p : ℝ) ^ (-c.ϑ) := by positivity
    rcases hY with rfl | rfl
    · obtain ⟨π, hπ, hR⟩ := hψ a
      rw [hπ]
      exact (hKd π hR p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · have : ψ a = none := hψ a
      rw [this]
      exact (hKφ p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
  refine ⟨(1 + h) * max K 0, by positivity, fun p => ?_⟩
  unfold PlaceDataMajorant
  have h1 : ‖W.φ p‖ ≤ max K 0 * (nm p : ℝ) ^ (-c.ϑ) :=
    (hoff _ p).trans ((hKφ p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have h2 : ∑ a, ‖off W.S (dt B (ψ a)) (bar p)‖ ≤ ∑ _a : Fin h, max K 0 * (nm p : ℝ) ^ (-c.ϑ) :=
    Finset.sum_le_sum fun a _ => by rw [← ArtinGaloisProofs.A6Flat.norm_bar₃ p]; exact hd a (bar p)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  nlinarith

end world
end ArtinGaloisProofs.A6Flat
