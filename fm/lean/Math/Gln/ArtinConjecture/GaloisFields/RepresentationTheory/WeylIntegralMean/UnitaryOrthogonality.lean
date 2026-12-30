import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.TorusMonomials
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AutomorphicAnalyticInputs

theorem perm_id {N : ℕ} (π : Equiv.Perm (Fin N)) (h : StrictMono π) : π = 1 := by
  have h' : StrictMono π.symm := by
    intro a b hab
    by_contra hc0
    have hc := not_lt.mp hc0
    rcases hc.lt_or_eq with hc | hc
    · have := h hc; simp at this; exact absurd hab (not_lt.mpr this.le)
    · have := congrArg π hc; simp at this; exact absurd hab (by rw [this]; exact lt_irrefl _)
  ext x
  have h1 : x ≤ π x := h.le_apply
  have h2 : π x ≤ π.symm (π x) := h'.le_apply
  simp only [Equiv.symm_apply_apply] at h2
  simp [le_antisymm h2 h1]

theorem perm_shift {N : ℕ} (e d : Fin N → ℤ) (he : StrictAnti e) (hd : StrictAnti d) (σ τ : Equiv.Perm (Fin N)) (c : ℤ)
    (h : ∀ j, e (σ j) = d (τ j) + c) : σ = τ ∧ ∀ i, e i = d i + c := by
  set π : Equiv.Perm (Fin N) := τ.symm.trans σ with hπ
  have hπe : ∀ i, e (π i) = d i + c := by
    intro i
    have := h (τ.symm i)
    simp only [Equiv.apply_symm_apply] at this
    simpa [hπ] using this
  have hm : StrictMono π := by
    intro a b hab
    have h1 : d b + c < d a + c := by linarith [hd hab]
    rw [← hπe a, ← hπe b] at h1
    exact he.lt_iff_gt.mp h1
  have h1 := perm_id π hm
  have hst : σ = τ := by
    ext x
    have := congrArg (fun f : Equiv.Perm (Fin N) => f (τ x)) h1
    simp [hπ] at this
    simp [this]
  refine ⟨hst, fun i => ?_⟩
  have := hπe i
  rwa [h1] at this

theorem conj_zpow_of_norm {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) : conj (z ^ k) = z ^ (-k) := by
  have h1 : conj z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  rw [map_zpow₀, h1, _root_.inv_zpow']

theorem norm_snocInvProd_torusExp {n : ℕ} (θ : Fin (2 * n) → ℝ) (j : Fin (2 * n + 1)) : ‖ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j‖ = 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_last, norm_inv, norm_prod, norm_torusExp, Finset.prod_const_one, inv_one]
  · simp only [ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_castSucc, norm_torusExp]

theorem monoSU_eq {n : ℕ} (a : Fin (2 * n + 1) → ℤ) (θ : Fin (2 * n) → ℝ) :
    ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ^ a j = ∏ i, ep θ i ^ (a (Fin.castSucc i) - a (Fin.last _)) := by
  rw [Fin.prod_univ_castSucc]
  simp only [ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_castSucc, Fin.snoc_last]
  rw [_root_.inv_zpow', ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_add₀ (torusExp_ne_zero θ i)]; congr 1

theorem monoSU_int {n : ℕ} (a : Fin (2 * n + 1) → ℤ) :
    Integrable (fun θ => ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ^ a j) (nu (2 * n)) := by
  simp only [monoSU_eq]
  refine integrable_nu _ ?_ 1 fun θ => ?_
  · refine continuous_finsetProd _ fun i _ => ?_
    exact Continuous.zpow₀ ((continuous_apply i).comp continuous_torusExp) _ fun θ => Or.inl (torusExp_ne_zero θ i)
  · rw [norm_prod]
    simp [norm_zpow, norm_torusExp]

theorem alternantA_eq_sum_perm {N : ℕ} (l : Fin N → ℤ) (t : Fin N → ℂ) :
    weylNumeratorGL l t = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, t j ^ (l (σ j) + N - 1 - (σ j).val) := by
  unfold weylNumeratorGL
  rw [det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem snocInvProd_torusExp_ne_zero {n : ℕ} (θ : Fin (2 * n) → ℝ) (j : Fin (2 * n + 1)) : ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ≠ 0 := by
  intro h; have := norm_snocInvProd_torusExp θ j; rw [h, norm_zero] at this; exact zero_ne_one this

theorem sign_sq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

theorem alternantA_mul_conj_eq_sum {n : ℕ} (l : Fin (2 * n + 1) → ℤ) (θ : Fin (2 * n) → ℝ) :
    weylNumeratorGL l (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * conj (weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))) =
      ∑ σ : Equiv.Perm (Fin (2 * n + 1)), ∑ τ : Equiv.Perm (Fin (2 * n + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ^ ((l (σ j) + ((2 * n + 1 : ℕ) : ℤ) - 1 - (σ j).val) -
            ((0 : ℤ) + ((2 * n + 1 : ℕ) : ℤ) - 1 - (τ j).val)) := by
  rw [alternantA_eq_sum_perm, alternantA_eq_sum_perm, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_intCast, map_prod]
  simp only [Pi.zero_apply, conj_zpow_of_norm (norm_snocInvProd_torusExp θ _)]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_add₀ (snocInvProd_torusExp_ne_zero θ j)]
  congr 1

theorem orthSU {n : ℕ} (l : Fin (2 * n + 1) → ℤ)
    (hl : StrictAnti fun i : Fin (2 * n + 1) => l i + ((2 * n + 1 : ℕ) : ℤ) - 1 - i.val) :
    ∫ θ, weylNumeratorGL l (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * conj (weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))) ∂nu (2 * n) =
      if ∃ c, ∀ i, l i = c then (((2 * n + 1).factorial : ℕ) : ℂ) else 0 := by
  set e : Fin (2 * n + 1) → ℤ := fun i => l i + ((2 * n + 1 : ℕ) : ℤ) - 1 - i.val with he
  set d : Fin (2 * n + 1) → ℤ := fun i => (0 : ℤ) + ((2 * n + 1 : ℕ) : ℤ) - 1 - i.val with hd
  have hdA : StrictAnti d := by
    intro a b hab; simp only [hd]; have : (a.val : ℤ) < b.val := by exact_mod_cast hab
    linarith
  simp only [alternantA_mul_conj_eq_sum]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => (monoSU_int _).const_mul _]
  rw [Finset.sum_congr rfl fun σ _ => integral_finsetSum _ fun τ _ => (monoSU_int _).const_mul _]
  simp only [integral_const_mul, int_monoSU]
  have key : ∀ σ τ : Equiv.Perm (Fin (2 * n + 1)),
      (∀ i : Fin (2 * n), e (σ (Fin.castSucc i)) - d (τ (Fin.castSucc i)) = e (σ (Fin.last _)) - d (τ (Fin.last _))) ↔
        (σ = τ ∧ ∃ c, ∀ i, l i = c) := by
    intro σ τ
    constructor
    · intro h
      have h' : ∀ j, e (σ j) = d (τ j) + (e (σ (Fin.last _)) - d (τ (Fin.last _))) := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · ring
        · have := h i; linarith
      obtain ⟨hst, hc⟩ := perm_shift e d hl hdA σ τ _ h'
      refine ⟨hst, e (σ (Fin.last _)) - d (τ (Fin.last _)), fun i => ?_⟩
      have := hc i; simp only [he, hd] at this; linarith
    · rintro ⟨rfl, c, hc⟩ i
      simp only [he, hd, hc]; ring
  simp only [he, hd] at key
  simp only [key]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases hP : ∃ c, ∀ i, l i = c
  · simp only [hP, and_true, if_true]
    rw [Finset.sum_congr rfl fun σ _ => Finset.sum_ite_eq Finset.univ σ _]
    simp [sign_sq, Fintype.card_perm]
  · simp [hP]

end ArtinGaloisProofs.MatchedMeanOne
