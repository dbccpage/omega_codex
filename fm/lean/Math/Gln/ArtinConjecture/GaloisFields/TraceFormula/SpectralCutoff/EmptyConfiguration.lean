import Gln.ArtinConjecture.GaloisFields.Parts.Part07
set_option autoImplicit false
open Complex MeasureTheory Filter
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open ArtinGalois.AW ArtinGalois.AW.Places

theorem J_nil {B : Base} (W : TowerWithFamilies B) : W.J [] = 0 := by
  simp [TowerWithFamilies.J]

theorem mean_zero_eq_integral {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (f : W.K → ℂ) :
    W.placewiseMean i f 0 = ∫ g, f g ∂W.μK := by
  have h : (fun t : ℕ => W.meanTr i f t 0) = fun _ => ∫ g, f g ∂W.μK := by
    funext t
    unfold TowerWithFamilies.meanTr TowerWithFamilies.NormalizedExponentialFunction
    have hp : part 0 (t : ℝ) (0 : B.P → ℂ) = 0 := by funext p; simp [part]
    simp [hp, pr]
  unfold TowerWithFamilies.placewiseMean
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

def nuT {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (σ : ℝ) (Φ : List (TowerWithFamilies.Ptc B) → ℂ) (m : ℕ) : ℂ :=
  ((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹ *
    ∑ᶠ (π : Fin m → B.Form) (_ : (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R),
      ∫ t in Set.univ.pi fun _ : Fin m => Set.Icc (-3 * W.H c i) (3 * W.H c i),
        (∏ a, ∏ b, if a < b then W.pf 0 (π a, σ + t a * I) (π b, σ + t b * I) else 1) *
        (∏ a, W.ω i (π a) (σ + t a * I) * W.χ c i (σ + t a * I)) * Φ (List.ofFn fun a => (π a, σ + t a * I))

theorem nu_eq {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (σ : ℝ) (Φ : List (TowerWithFamilies.Ptc B) → ℂ) :
    W.nu c i σ Φ = ∑ m ∈ Finset.range (c.R + 1), nuT W c i σ Φ m := rfl

theorem nuT_zero_eq_apply_nil {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (σ : ℝ) (Φ : List (TowerWithFamilies.Ptc B) → ℂ) :
    nuT W c i σ Φ 0 = Φ [] := by
  unfold nuT
  simp only [finsum_unique]
  simp
  have hI : (Set.Icc (fun _ : Fin 0 => -(3 * W.H c i)) fun _ => 3 * W.H c i) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨fun a => a.elim0, fun a => a.elim0⟩
  rw [hI, MeasureTheory.volume_pi, Measure.pi_of_empty]
  simp

theorem nu_split {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (σ : ℝ) (f : W.K → ℂ) :
    W.nu c i σ (fun cf => W.placewiseMean i f (W.J cf)) = (∫ g, f g ∂W.μK) +
      ∑ m ∈ Finset.range c.R, nuT W c i σ (fun cf => W.placewiseMean i f (W.J cf)) (m + 1) := by
  rw [nu_eq, Finset.sum_range_succ', nuT_zero_eq_apply_nil, J_nil, mean_zero_eq_integral]
  ring
end ArtinGaloisProofs.a12_fin5z
