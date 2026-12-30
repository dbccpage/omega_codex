import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularFamily.WeightedGrading
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularFamily.Evaluation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightedGradedCompletion
open ArtinSoluble.CA IsLocalRing MvPowerSeries

section Kill
variable {κ Q O' : Type} [Fintype κ] [CommRing Q] [IsCNL Q] [CommRing O'] [IsCNL O'] [IsDomain O'] [Algebra Q O']
  [IsLocalHom (algebraMap Q O')]

theorem rescale_X' (a : κ → Q) (j : κ) : rescale a (X j : MvPowerSeries κ Q) = C (a j) * X j := by
  classical
  ext β
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_weightedHomogeneousComponent (w : κ → ℕ) (c : Q) (m : ℕ) (G : MvPowerSeries κ Q) :
    rescale (fun j => c ^ w j) (weightedHomogeneousComponent w m G) = C (c ^ m) * weightedHomogeneousComponent w m G := by
  classical
  ext β
  rw [coeff_rescale, coeff_C_mul, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · congr 1
    rw [← h, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  · simp

theorem weight_le (w : κ → ℕ) (W : ℕ) (hw : ∀ j, w j ≤ W) (β : κ →₀ ℕ) : Finsupp.weight w β ≤ W * Finsupp.degree β := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [smul_eq_mul, mul_one]
  rw [mul_comm W]
  exact Nat.mul_le_mul_left _ (hw j)

theorem ev_kill (w : κ → ℕ) (W : ℕ) (hw : ∀ j, w j ≤ W) (x : κ → Q)
    (evA : MvPowerSeries κ Q →ₐ[Q] Q) [IsLocalHom evA] (hevA : ∀ j, evA (X j) = x j)
    (EV : MvPowerSeries κ Q →ₐ[Q] O') (ζ : κ → O') (hζ : ∀ j, ζ j ∈ maximalIdeal O') (hEV : ∀ j, EV (X j) = ζ j)
    (c : Q) (hc : algebraMap Q O' c ≠ 0) (hxζ : ∀ j, algebraMap Q O' (c ^ w j) * ζ j = algebraMap Q O' (x j))
    (F : MvPowerSeries κ Q) (hF : ∀ m, evA (weightedHomogeneousComponent w m F) = 0) : EV F = 0 := by
  classical
  let Sc : MvPowerSeries κ Q →ₐ[Q] MvPowerSeries κ Q :=
    { rescale (fun j => c ^ w j) with
      commutes' := fun q => by
        ext β
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_rescale, coeff_C]
        split_ifs with h
        · subst h; simp
        · simp }
  have hSc (G) : Sc G = rescale (fun j => c ^ w j) G := rfl
  have e1 : (Algebra.ofId Q O').comp evA = EV.comp Sc := by
    have : IsLocalHom ((Algebra.ofId Q O').comp evA) :=
      ⟨fun y hy => IsLocalHom.map_nonunit (f := evA) _ (IsLocalHom.map_nonunit (f := algebraMap Q O') _ hy)⟩
    refine ev_ext _ _ fun j => ?_
    simp only [AlgHom.comp_apply, hSc, rescale_X', map_mul, hEV, hevA, Algebra.ofId_apply]
    rw [← hxζ j]
    congr 1
    simpa [MvPowerSeries.algebraMap_apply] using (EV.commutes (c ^ w j)).symm
  have e2 (m : ℕ) : EV (weightedHomogeneousComponent w m F) = 0 := by
    have h1 := congrArg (fun φ : MvPowerSeries κ Q →ₐ[Q] O' => φ (weightedHomogeneousComponent w m F)) e1
    simp only [AlgHom.comp_apply, hF, map_zero, hSc, rescale_weightedHomogeneousComponent, map_mul] at h1
    have h2 : EV (C (c ^ m)) = algebraMap Q O' c ^ m := by
      rw [← map_pow]; simpa [MvPowerSeries.algebraMap_apply] using EV.commutes (c ^ m)
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hc)
  have e3 (D : ℕ) : EV F ∈ maximalIdeal O' ^ D := by
    let G := F - ∑ m ∈ Finset.range ((W + 1) * D), weightedHomogeneousComponent w m F
    have hG : G ∈ Ideal.span (Set.range (X : κ → MvPowerSeries κ Q)) ^ D := by
      refine mem_span_X_pow D G fun β hβ => ?_
      have hwt : Finsupp.weight w β < (W + 1) * D := by
        have := weight_le w W hw β
        nlinarith
      simp only [G, map_sub, map_sum, coeff_weightedHomogeneousComponent]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hwt), sub_self]
    have hmap : Ideal.map EV (Ideal.span (Set.range (X : κ → MvPowerSeries κ Q)) ^ D) ≤ maximalIdeal O' ^ D := by
      rw [Ideal.map_pow]
      refine Ideal.pow_right_mono ?_ D
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [hEV]; exact hζ j
    have := hmap (Ideal.mem_map_of_mem EV hG)
    simpa [G, map_sub, map_sum, e2] using this
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O') (maximalIdeal.isMaximal O').ne_top
  have h4 : EV F ∈ ⨅ D, maximalIdeal O' ^ D := Submodule.mem_iInf _ |>.2 e3
  rw [this] at h4
  exact h4

end Kill
end ArtinAllFieldsProofs.WeightedGradedCompletion
