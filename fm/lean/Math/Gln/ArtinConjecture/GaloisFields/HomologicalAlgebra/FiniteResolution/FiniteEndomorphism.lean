import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FiniteResolution.BarBoundary
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CellResolutionFiniteness
open ArtinGalois.ArithmeticFiniteResolution

variable {G : Type} [Group G]

def FinEndo (G : Type) [Group G] (q : ℕ) : Prop :=
  ∃ (T : Finset (List G)) (f : List G → (List G →₀ ℂ)), f [] = Finsupp.single [] 1 ∧
    (∀ (γ : G) v, f (v.map (γ * ·)) = (f v).mapDomain (List.map (γ * ·))) ∧
    (∀ σ : List G, σ.length = q + 1 → ∀ u ∈ (f σ).support, ∃ γ : G, ∃ t ∈ T, u = t.map (γ * ·)) ∧
    ∀ σ : List G, σ.length ≤ q + 1 → Finsupp.linearCombination ℂ bdL (f σ) = Finsupp.linearCombination ℂ f (bdL σ)

def hs (f : List G → (List G →₀ ℂ)) : ℕ → List G → (List G →₀ ℂ)
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: s => tr x (cn 1 (Finsupp.single ((x :: s).map (x⁻¹ * ·)) 1 - f ((x :: s).map (x⁻¹ * ·)) -
      Finsupp.linearCombination ℂ (hs f n) (bdL ((x :: s).map (x⁻¹ * ·)))))

def hh (f : List G → (List G →₀ ℂ)) (τ : List G) : List G →₀ ℂ := hs f τ.length τ

lemma hh_nil_eq_zero (f : List G → (List G →₀ ℂ)) : hh f [] = 0 := rfl

lemma lc_congr_len (v w : List G → (List G →₀ ℂ)) (n : ℕ) (z : List G →₀ ℂ)
    (hz : ∀ u ∈ z.support, u.length = n) (hvw : ∀ u : List G, u.length = n → v u = w u) :
    Finsupp.linearCombination ℂ v z = Finsupp.linearCombination ℂ w z := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun u hu => by rw [hvw u (hz u hu)]

lemma norm_eq (x : G) (s : List G) : ((x :: s).map (x⁻¹ * ·)).map (x * ·) = x :: s := by
  simp [List.map_map, Function.comp_def, ← mul_assoc]

lemma hh_cons_eq (f : List G → (List G →₀ ℂ)) (x : G) (s : List G) :
    hh f (x :: s) = tr x (cn 1 (Finsupp.single ((x :: s).map (x⁻¹ * ·)) 1 - f ((x :: s).map (x⁻¹ * ·)) -
      Finsupp.linearCombination ℂ (hh f) (bdL ((x :: s).map (x⁻¹ * ·))))) := by
  show hs f (s.length + 1) (x :: s) = _
  rw [hs]
  rw [lc_congr_len (hs f s.length) (hh f) s.length _ ?_ ?_]
  · intro u hu
    have := length_of_mem_support_listBoundary _ u hu
    simp at this; omega
  · intro u hu; rw [hh, hu]

lemma hh_map_mul_left (f : List G → (List G →₀ ℂ)) (γ : G) (τ : List G) : hh f (τ.map (γ * ·)) = tr γ (hh f τ) := by
  cases τ with
  | nil => simp [hh_nil_eq_zero]
  | cons x s =>
    rw [List.map_cons, hh_cons_eq, hh_cons_eq, ← tr_mul]
    have e : ((γ * x) :: s.map (γ * ·)).map ((γ * x)⁻¹ * ·) = (x :: s).map (x⁻¹ * ·) := by
      simp [List.map_map, Function.comp_def, mul_assoc]
    rw [e]

end ArtinGaloisProofs.CellResolutionFiniteness
