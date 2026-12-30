import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.ScalarMatrices
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.TwistedCuspForm
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem update_zero_mem_RrAA (V : P ka K) (x : K) : Function.update (0 : P ka K → K) V x ∈ PadicSections.K.RepartitionSpace ka K := by
  have h1 : Function.update (0 : P ka K → K) V 1 ∈ PadicSections.K.RrA (0 : B.HDiv ka K) := by
    show ∀ (W : P ka K) (t : K), B.IsUnif W t →
      W.1.valuation (Function.update (0 : P ka K → K) V 1 W) ≤ W.1.valuation t ^ (-((0 : B.HDiv ka K) W))
    intro W t _
    by_cases hW : W = V
    · subst hW; simp
    · simp [Function.update_of_ne hW]
  have h2 : Function.update (0 : P ka K → K) V x = x • Function.update (0 : P ka K → K) V 1 := by
    funext W
    by_cases hW : W = V
    · subst hW; simp
    · simp [Function.update_of_ne hW]
  rw [h2]
  exact Submodule.smul_mem _ x (Submodule.subset_span (Set.mem_iUnion.2 ⟨0, h1⟩))

theorem entry_mem_adeles_of_isAdelicFamily {a : Fam ka K k} (ha : IsAdelicFamily a) (i j : Fin k) :
    (fun V => (a V).val i j) ∈ PadicSections.K.RepartitionSpace ka K := by
  set f : P ka K → K := fun V => (a V).val i j with hf
  have hsplit : f = (fun V => if V ∈ ha.toFinset then 0 else f V) +
      ∑ V ∈ ha.toFinset, Function.update (0 : P ka K → K) V (f V) := by
    funext W
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hW : W ∈ ha.toFinset
    · rw [if_pos hW, zero_add, Finset.sum_eq_single W]
      · simp
      · intro b _ hb; simp [Function.update_of_ne (Ne.symm hb)]
      · intro h; exact absurd hW h
    · rw [if_neg hW, Finset.sum_eq_zero]
      · simp
      · intro b hb
        have : W ≠ b := fun h => hW (h ▸ hb)
        simp [Function.update_of_ne this]
  rw [hsplit]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun V _ => update_zero_mem_RrAA V _)
  apply Submodule.subset_span
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  show ∀ (W : P ka K) (t : K), B.IsUnif W t →
    W.1.valuation ((fun V => if V ∈ ha.toFinset then 0 else f V) W) ≤ W.1.valuation t ^ (-((0 : B.HDiv ka K) W))
  intro W t _
  by_cases hW : W ∈ ha.toFinset
  · simp [hW]
  · have hK : a W ∈ Kx k W := by
      by_contra h; exact hW (ha.mem_toFinset.2 h)
    simpa [hW, hf] using valuation_entry_le_one_of_mem_Kx hK i j

theorem rv_eq_mv_transpose (y : Fin k → K) (g : Fam ka K k) :
    rv y g = mv (fun V => (g V).val.transpose) (cV y) := by
  funext i V
  simp only [rv, mv, cV, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem adV_mv_cV {g : Fam ka K k} (hg : IsAdelicFamily g) (y : Fin k → K) :
    AdV (mv (fun V => (g V).val) (cV y) : PlaceIndexedVector ka K (Fin k)) := by
  intro i
  have : (mv (fun V => (g V).val) (cV y) : PlaceIndexedVector ka K (Fin k)) i = ∑ j, y j • (fun V => (g V).val i j) := by
    funext V; simp [mv, cV, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (entry_mem_adeles_of_isAdelicFamily hg i j)

theorem vecMul_generalLinearGroup_eq_zero_iff (γ : GL (Fin k) K) (y : Fin k → K) :
    Matrix.vecMul y γ.val = 0 ↔ y = 0 := by
  constructor
  · intro h
    have : Matrix.vecMul (Matrix.vecMul y γ.val) γ⁻¹.val = y := by
      rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
    rw [← this, h, Matrix.zero_vecMul]
  · rintro rfl; exact Matrix.zero_vecMul _

def VecMulEquiv (γ : GL (Fin k) K) : (Fin k → K) ≃ (Fin k → K) where
  toFun y := Matrix.vecMul y γ.val
  invFun y := Matrix.vecMul y γ⁻¹.val
  left_inv y := by
    simp only
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  right_inv y := by
    simp only
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]

theorem theta_const_mul_mul_congruence (Φ : PlaceIndexedVector ka K (Fin k) → Om) (N : B.HDiv ka K) (hAu : ∀ y, IsLeftRightInvariantOfLevel ⊥ N fun g => Φ (rv y g))
    (γ : GL (Fin k) K) (x h : Fam ka K k) (hcx : IsAdelicFamily (cst γ * x)) (hh : IsInPrincipalCongruenceLevel N h) :
    Θ Φ (cst γ * x * h) = Θ Φ x := by
  have h1 : ∀ y, Φ (rv y (cst γ * x * h)) = Φ (rv (Matrix.vecMul y γ.val) x) := by
    intro y
    have := (hAu y).2 (cst γ * x) hcx 1 (Subgroup.one_mem _) h hh
    have hc1 : (cst (1 : GL (Fin k) K) : Fam ka K k) = 1 := rfl
    simp only [hc1, one_mul] at this
    rw [this, rv_cst_mul]
  unfold Θ
  simp_rw [h1]
  refine Eq.trans ?_ (finsum_comp_equiv (VecMulEquiv γ) (f := fun y => ∑ᶠ (_ : y ≠ 0), Φ (rv y x)))
  refine finsum_congr fun y => ?_
  show (∑ᶠ (_ : y ≠ 0), Φ (rv (Matrix.vecMul y γ.val) x)) = ∑ᶠ (_ : Matrix.vecMul y γ.val ≠ 0), Φ (rv (Matrix.vecMul y γ.val) x)
  rw [finsum_eq_if, finsum_eq_if]
  by_cases hy : y = 0
  · subst hy; simp
  · have : Matrix.vecMul y γ.val ≠ 0 := fun h => hy ((vecMul_generalLinearGroup_eq_zero_iff γ y).1 h)
    rw [if_pos hy, if_pos this]

theorem cuspForm_central_translate (V₀ : P ka K) (t : Kˣ) (m : ℤ) {N : B.HDiv ka K} {φ : Fam ka K k → Om} (hφ : IsCuspFormWithoutCentralCharacter N φ) :
    IsCuspFormWithoutCentralCharacter N (fun x => φ (CentralElementAtPlace V₀ t m * x)) := by
  obtain ⟨h0, h1, h2, h3⟩ := hφ
  have hz := isAdelicFamily_centralElementAtPlace V₀ t m (k := k)
  refine ⟨h0, fun g hg γ => ?_, fun g h hg hh => ?_, fun j hj hjk g hg => ?_⟩
  · show φ (CentralElementAtPlace V₀ t m * (cst γ * g)) = φ (CentralElementAtPlace V₀ t m * g)
    rw [← mul_assoc, centralElementAtPlace_mul_comm, mul_assoc]
    exact h1 _ (adelic_mul hz hg) γ
  · show φ (CentralElementAtPlace V₀ t m * (g * h)) = φ (CentralElementAtPlace V₀ t m * g)
    rw [← mul_assoc]
    exact h2 _ h (adelic_mul hz hg) hh
  · obtain ⟨D₀, hD⟩ := h3 j hj hjk (CentralElementAtPlace V₀ t m * g) (adelic_mul hz hg)
    refine ⟨D₀, fun D hD' R hR nu hnu => ?_⟩
    rw [← hD D hD' R hR nu hnu]
    refine Finset.sum_congr rfl fun u _ => ?_
    show φ (CentralElementAtPlace V₀ t m * (nu u * g)) = φ (nu u * (CentralElementAtPlace V₀ t m * g))
    rw [← mul_assoc, centralElementAtPlace_mul_comm, mul_assoc]
end PadicSections.G.FunctionFieldLanglands.B2
