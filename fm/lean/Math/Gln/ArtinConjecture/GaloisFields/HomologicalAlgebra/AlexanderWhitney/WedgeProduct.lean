import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WedgeAndStokes
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.GeneralForms
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.AlexanderWhitneyInduction
open ArtinGalois.Z ArtinGalois.StokesWedgeAlexanderWhitney

variable {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem simp_closed (n : ℕ) : IsClosed (Setup.simp n) := by
  have : Setup.simp n = (⋂ i, {t : Fin n → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
    ext t; simp [Setup.simp]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem simp_compact (n : ℕ) : IsCompact (Setup.simp n) := by
  refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
    (simp_closed n) ?_
  intro t ht i _
  refine ⟨ht.1 i, ?_⟩
  calc t i = ∑ j ∈ ({i} : Finset (Fin n)), t j := by simp
    _ ≤ ∑ j, t j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => ht.1 j)
    _ ≤ 1 := ht.2

theorem simp_meas (n : ℕ) : MeasurableSet (Setup.simp n) := (simp_closed n).measurableSet

theorem hull_sub {s : Set E} (hc : Convex ℝ s) {m : ℕ} {y : Fin m → E} (hy : ∀ i, y i ∈ s) :
    convexHull ℝ (range y) ⊆ s := (hc.convexHull_subset_iff).2 (range_subset_iff.2 hy)

theorem gpt_mem_of_convex {s : Set E} (hc : Convex ℝ s) {n : ℕ} {y : Fin (n + 1) → E} (hy : ∀ i, y i ∈ s)
    {t : Fin n → ℝ} (ht : t ∈ Setup.simp n) : associatedPoint y t ∈ s := hull_sub hc hy (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull ht)

theorem intg {n : ℕ} {s : Set E} (hc : Convex ℝ s) {om : E → E [⋀^Fin n]→L[ℝ] V} (ho : ContinuousOn om s)
    (y : Fin (n + 1) → E) (hy : ∀ i, y i ∈ s) (v : Fin n → E) :
    IntegrableOn (fun t => om (associatedPoint y t) v) (Setup.simp n) := by
  have hm : MapsTo (associatedPoint y) (Setup.simp n) s := fun t ht => gpt_mem_of_convex hc hy ht
  exact ((ContinuousAlternatingMap.apply ℝ E V v).continuous.comp_continuousOn
    (ho.comp (ArtinGaloisProofs.StokesNonClosed.continuous_simplexPoint y).continuousOn hm)).integrableOn_compact (simp_compact n)

variable (B : V →L[ℝ] W →L[ℝ] F)

theorem bilinearWedge_zero_left {p r : ℕ} (γ : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    gw B (0 : E [⋀^Fin p]→L[ℝ] V) γ w = 0 := by simp [gw]

theorem bilinearWedge_zero_right {p r : ℕ} (α : E [⋀^Fin p]→L[ℝ] V) (w : Fin (p + r) → E) :
    gw B α (0 : E [⋀^Fin r]→L[ℝ] W) w = 0 := by simp [gw]

theorem wedge_sub_right₃ {p r : ℕ} (α : E [⋀^Fin p]→L[ℝ] V) (γ₁ γ₂ : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    gw B α (γ₁ - γ₂) w = gw B α γ₁ w - gw B α γ₂ w := by
  simp only [gw, ContinuousAlternatingMap.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

theorem wedge_add_right₂ {p r : ℕ} (α : E [⋀^Fin p]→L[ℝ] V) (γ₁ γ₂ : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    gw B α (γ₁ + γ₂) w = gw B α γ₁ w + gw B α γ₂ w := by
  simp only [gw, ContinuousAlternatingMap.add_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem wedge_naturality {p r : ℕ} (A : E →L[ℝ] E) (Mv : V →L[ℝ] V) (Mw : W →L[ℝ] W) (hB : ∀ a b, B (Mv a) (Mw b) = B a b)
    (α α' : E [⋀^Fin p]→L[ℝ] V) (γ γ' : E [⋀^Fin r]→L[ℝ] W)
    (hα : ∀ v, α' (fun i => A (v i)) = Mv (α v)) (hγ : ∀ v, γ' (fun i => A (v i)) = Mw (γ v))
    (w : Fin (p + r) → E) : gw B α' γ' (fun i => A (w i)) = gw B α γ w := by
  unfold gw
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hα (fun i => w (finSumFinEquiv (τ (.inl i)))), hγ (fun i => w (finSumFinEquiv (τ (.inr i)))), hB]

theorem wedge_degree_zero_right {p : ℕ} (α : E [⋀^Fin p]→L[ℝ] V) (γ : E [⋀^Fin 0]→L[ℝ] W) (w : Fin (p + 0) → E) :
    gw B α γ w = B (α w) (γ 0) := by
  unfold gw
  have key : ∀ τ : Equiv.Perm (Fin p ⊕ Fin 0), ((Equiv.Perm.sign τ : ℤ) : ℝ) •
      B (α fun i => w (finSumFinEquiv (τ (.inl i)))) (γ fun i => w (finSumFinEquiv (τ (.inr i)))) =
      B (α w) (γ 0) := by
    intro τ
    set σ : Equiv.Perm (Fin p) := (Equiv.sumEmpty (Fin p) (Fin 0)).permCongr τ with hσ
    have h1 : ∀ i, τ (.inl i) = .inl (σ i) := by
      intro i
      rcases h : τ (.inl i) with j | j
      · simp [σ, Equiv.permCongr_apply, h]
      · exact j.elim0
    have h2 : (fun i => w (finSumFinEquiv (τ (.inl i)))) = (fun j => w j) ∘ σ := by
      funext i; rw [h1]; rfl
    have h3 : Equiv.Perm.sign τ = Equiv.Perm.sign σ := (Equiv.Perm.sign_permCongr _ _).symm
    have h4 : α ((fun j => w j) ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • α w := by
      have := α.toAlternatingMap.map_perm (fun j => w j) σ
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ] at this
      exact this
    have h5 : (γ fun i => w (finSumFinEquiv (τ (.inr i)))) = γ 0 := congrArg γ (Subsingleton.elim _ _)
    rw [h2, h4, h5, h3, map_smul, ContinuousLinearMap.smul_apply, smul_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp only [Nat.add_zero, Nat.factorial_zero, mul_one, Nat.cast_mul, Nat.cast_one]
  rw [inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos p).ne'), one_smul]

end ArtinGaloisProofs.AlexanderWhitneyInduction
