import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def byLen (Φ : List (Ptc B) → ℂ) (m : ℕ) : List (Ptc B) → ℂ := fun cf => if cf.length = m then Φ cf else 0

theorem nu_split (σ : ℝ) (Φ : List (Ptc B) → ℂ) :
    W.nu c i σ Φ = ∑ m ∈ Finset.range (c.R + 1), W.nu c i σ (byLen Φ m) := by
  unfold TowerWithFamilies.nu
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single m]
  · simp [byLen]
  · intro b _ hb
    simp [byLen, Ne.symm hb]
  · intro h; exact absurd hm h

theorem length_le_listRank₂ {B : Base} (hr : ∀ π : B.Form, 1 ≤ B.rank π) (cf : List (Ptc B)) : cf.length ≤ ArtinGalois.A6.rkL cf := by
  induction cf with
  | nil => simp [ArtinGalois.A6.rkL]
  | cons a l ih =>
    simp only [ArtinGalois.A6.rkL, List.map_cons, List.sum_cons, List.length_cons] at *
    have := hr a.1
    omega

theorem nu_le (hr : ∀ π : B.Form, 1 ≤ B.rank π) (σ K C' : ℝ)
    (hmass : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf, (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) → ‖Φ cf‖ ≤ b ∧
        (ArtinGalois.A6.rkL cf < r → Φ cf = 0)) →
      ‖W.nu c i σ Φ‖ ≤ K * W.T i ^ C' * W.X i ^ (-(r : ℝ) * σ) * b)
    (Φ : List (Ptc B) → ℂ) (bd : ℕ → ℝ) (hbd : ∀ m, 0 ≤ bd m)
    (hΦ : ∀ cf, cf.length ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
      ‖Φ cf‖ ≤ bd cf.length) :
    ‖W.nu c i σ Φ‖ ≤ ∑ m ∈ Finset.range (c.R + 1), K * W.T i ^ C' * W.X i ^ (-(m : ℝ) * σ) * bd m := by
  rw [nu_split]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => hmass _ _ m fun cf hcf => ⟨?_, ?_⟩)
  · simp only [byLen]
    split_ifs with h
    · have hR : cf.length ≤ c.R := by rw [h]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact h ▸ hΦ cf hR hcf
    · simpa using hbd m
  · intro hlt
    simp only [byLen]
    rw [if_neg]
    intro h
    have := length_le_listRank₂ hr cf
    omega

end ArtinGaloisProofs.NonemptyConfigurationTerms
